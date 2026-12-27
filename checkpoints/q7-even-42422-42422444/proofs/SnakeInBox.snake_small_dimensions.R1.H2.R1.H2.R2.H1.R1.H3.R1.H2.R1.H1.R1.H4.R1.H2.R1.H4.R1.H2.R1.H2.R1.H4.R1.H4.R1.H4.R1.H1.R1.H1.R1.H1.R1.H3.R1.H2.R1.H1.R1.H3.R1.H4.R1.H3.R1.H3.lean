import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s34845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112155286634507) (lf 57349) (lf 57349)) (node (lf 11611234467) (lf 12886311068) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632502292496) (lf 116561118183508) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 1103496271203270726) (lf 8121147495) (lf 8121147495))) (node (node (lf 9740061028098951421958) (lf 131954281152523) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1466531) (lf 1117018062383415396) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 1080976068272013388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 7969660049559096819724) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 1080987063388209163) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 123152416636968) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1117024657037197402) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 7674728322658879438870) (lf 3244369) (lf 3244369))) (node (node (lf 15101075613) (lf 14362869784) (lf 15101075613) (lf 15101075613)) (node (lf 99739700883462732043010058) (lf 1080987067414872160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 1103489670912180246) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359103))) (node (node (node (lf 1597573) (lf 136348502523944) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 1008906382558887990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206673) (lf 126456722931802) (lf 15101206673) (lf 15101206673)) (node (lf 25233924184) (lf 7453115184498247565320) (lf 25233924184) (lf 25233924184))) (node (node (lf 112711552835717) (lf 116557292978260) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669479) (lf 11543593000) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 8486511196778003169364) (lf 15101272279) (lf 15101272279)) (node (lf 3309863) (lf 936849886958714892) (lf 3309863) (lf 3309863))) (node (node (lf 117108525670547) (lf 10469310488) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369543875) (lf 1008906383632629814) (lf 15369543875) (lf 15369543875)) (node (lf 195719848542276) (lf 1080990361923174502) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277151) (lf 7969786163542802956324) (lf 3277151) (lf 3277151))) (node (node (lf 12013854883) (lf 117661971939352) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920055308) (lf 1008911881861857334) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7449960551) (lf 1103492970386636836) (lf 7449960551) (lf 7449960551)) (lf 100059182202891))) (node (node (node (lf 4630585349) (lf 125355869110283) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 1026932875696308300) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 136352327729258) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227907) (lf 7305649318299359805448) (lf 3227907) (lf 3227907))) (node (node (lf 1187979) (lf 123159664746592) (lf 1187979) (lf 1187979)) (node (lf 12819259563) (lf 131954281152552) (lf 12819259563) (lf 12819259563)) (node (lf 15101304989) (lf 14362165338) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 7453223277486374420500) (lf 3391797) (lf 3391797))) (node (node (lf 100065692762246) (lf 116553870016536) (lf 100065692762246) (lf 100065692762246)) (node (lf 12027736546106338197510) (lf 954875282731991116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012120989734) (lf 1103492968507588616) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424615) (lf 891813892429758502) (lf 3424615) (lf 3424615))) (node (node (lf 125355399856260) (lf 7114276888) (lf 125355399856260) (lf 125355399856260)) (node (lf 8117504253868195217548) (lf 8486457137089800208438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317723467824) (lf 1103478677137915946) (lf 202317723467824) (lf 202317723467824)) (lf 131948911722507))) (node (node (node (lf 7231862348606289805445) (lf 1116992772206690358) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132504104607919) (lf 14362574954) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834291348) (lf 1026932871938129996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 7674728314962298044424) (lf 3195149) (lf 3195149))) (node (node (lf 5436219409) (lf 9060565082) (lf 5436219409) (lf 5436219409)) (node (lf 12819292335) (lf 116555346772008) (lf 12819292335) (lf 12819292335)) (node (lf 123160269340878) (lf 136353804124266) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162439) (lf 7453367392674450538516) (lf 3162439) (lf 3162439))) (node (node (lf 14832345243) (lf 125355869110296) (lf 14832345243) (lf 14832345243)) (node (lf 1777863) (lf 14362706010) (lf 1777863) (lf 1777863)) (node (lf 16175128805) (lf 1103464382010146836) (lf 16175128805) (lf 16175128805)) (node (lf 3506545) (lf 999907981276201030) (lf 3506545) (lf 3506545))) (node (node (lf 819750800901554310) (lf 136347495776280) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448523) (lf 9150593966940080570422) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 134703463465030) (lf 2023669) (lf 2023669)) (lf 125354795655268)))) (node (node (node (node (lf 548869) (lf 14361624583) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 11544002650) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 116561118314580) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 1103496271471706186) (lf 7986798647) (lf 7986798647))) (node (node (lf 352267) (lf 954875276826345483) (lf 352267) (lf 352267)) (node (lf 303125) (lf 131951865233514) (lf 303125) (lf 303125)) (node (lf 9076798001593970114710) (lf 1008923978503028820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490073) (lf 7231799293808627335180) (lf 3490073) (lf 3490073))) (node (node (lf 12013723795) (lf 1035953265466703883) (lf 12013723795) (lf 12013723795)) (node (lf 15235375299) (lf 1080989262411497512) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 9150612004428334268512) (lf 6778806307) (lf 6778806307)) (node (lf 3391829) (lf 6493992588950267789338) (lf 3391829) (lf 3391829))) (node (node (lf 15033958556) (lf 126456722931736) (lf 15033958556) (lf 15033958556)) (node (lf 927853687049044106) (lf 1080989266438127716) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 1103500666028621846) (lf 16175177901) (lf 16175177901)) (lf 3473791))) (node (node (node (lf 1597575) (lf 116559775956999) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 1116992773615976502) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1026943873228505184) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 6493920521460625080328) (lf 2007277) (lf 2007277))) (node (node (lf 7527046280383705464964) (lf 1035944471588290644) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925158) (lf 918834384642424872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 8486529211176512684116) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522857) (lf 7674737324360576057356) (lf 3522857) (lf 3522857))) (node (node (lf 116558702747794) (lf 116558702215192) (lf 116558702747794) (lf 116558702747794)) (node (lf 15369609413) (lf 1080963977670688822) (lf 15369609413) (lf 15369609413)) (node (lf 195719848296484) (lf 1103458883646619656) (lf 195719848296484) (lf 195719848296484)) (node (lf 3440993) (lf 999900283352629284) (lf 3440993) (lf 3440993))) (node (node (lf 8338730055520019054755) (lf 116555346771992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 1080969475899916342) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 1103512761596231716) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 14362402840))) (node (node (node (lf 4630683653) (lf 136350985674872) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 117661972529236) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 8412670172889455689804) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326211) (lf 828753600028393480) (lf 3326211) (lf 3326211))) (node (node (lf 1433739) (lf 14362165259) (lf 1433739) (lf 1433739)) (node (lf 12752142506) (lf 112156226453544) (lf 12752142506) (lf 12752142506)) (node (lf 1008927826794610844) (lf 1035951073959657568) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3359031) (lf 6494001592850987663380) (lf 3359031) (lf 3359031))) (node (node (lf 13745439023113) (lf 125351036780568) (lf 13745439023113) (lf 13745439023113)) (node (lf 14430036163) (lf 1026932876770050124) (lf 14430036163) (lf 14430036163)) (node (lf 16577847527) (lf 1103512759717183496) (lf 16577847527) (lf 16577847527)) (node (lf 3441003) (lf 999900283486847014) (lf 3441003) (lf 3441003))) (node (node (lf 30239321546787) (lf 1035951066443415576) (lf 30239321546787) (lf 30239321546787)) (node (lf 8707854109071898083468) (lf 1026938374999277622) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177937) (lf 1103500667370799146) (lf 16175177937) (lf 16175177937)) (lf 10469310471))) (node (node (node (lf 319495) (lf 12885639175) (lf 319495) (lf 319495)) (node (lf 132504104607889) (lf 125354795368538) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653084887) (lf 8412724216084984234060) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326221) (lf 5534689831825006821388) (lf 3326221) (lf 3326221))) (node (node (lf 14026940557) (lf 136348502523994) (lf 14026940557) (lf 14026940557)) (node (lf 12953575601) (lf 123159664394280) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 123152416637018) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 7674755343157132083220) (lf 3293511) (lf 3293511))) (node (node (lf 14832345237) (lf 136350985551896) (lf 14832345237) (lf 14832345237)) (node (lf 14027366537) (lf 14362706026) (lf 14027366537) (lf 14027366537)) (node (lf 1974503) (lf 134702523645972) (lf 1974503) (lf 1974503)) (node (lf 3506547) (lf 972891881070067792) (lf 3506547) (lf 3506547))) (node (node (lf 8486322024707295297670) (lf 12886179880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 9150620988537844842550) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 134705074077790) (lf 2023651) (lf 2023651)) (lf 10469851147)))) (node (node (node (node (lf 286739) (lf 123154362794024) (lf 286739) (lf 286739)) (node (lf 130303739125901) (lf 11544002666) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353743) (lf 123159665180768) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781975) (lf 1103503968455868496) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400971) (lf 1026932871938015243) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578662) (lf 12886310952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865689) (lf 1080981572541087828) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 6272631652368769122316) (lf 3277083) (lf 3277083))) (node (node (lf 7748434236364146507923) (lf 1080990361923141643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55531042086981) (lf 131948912394280) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181459491) (lf 1080987063388291168) (lf 7181459491) (lf 7181459491)) (node (lf 3178841) (lf 828753601907441700) (lf 3178841) (lf 3178841))) (node (node (lf 2617548835) (lf 954875276826345496) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1117019162968784998) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 134702523695130) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 10469179403))) (node (node (node (lf 1335443) (lf 11543830618) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 12886179930) (lf 4228243499) (lf 4228243499)) (node (lf 12470404363979179180050) (lf 1035953271506518116) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 7449862207) (lf 6051207670890045292552) (lf 7449862207) (lf 7449862207))) (node (node (lf 647185) (lf 116555346771979) (lf 647185) (lf 647185)) (node (lf 9076653868811560468630) (lf 112163071557672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 1035944469642133588) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309867) (lf 6051207677487115059220) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 125354795368472) (lf 1237015) (lf 1237015)) (node (lf 15369543813) (lf 14362869932) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 1103472077786349576) (lf 15369543845) (lf 15369543845)) (node (lf 3375461) (lf 8191327236412815376420) (lf 3375461) (lf 3375461))) (node (node (lf 6778331173) (lf 123159664394264) (lf 6778331173) (lf 6778331173)) (node (lf 130305886871693) (lf 8412634131997808754742) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436039342) (lf 1103486373450989606) (lf 131957436039342) (lf 131957436039342)) (lf 125353386082328))) (node (node (node (lf 11074084997) (lf 918834384642424839) (lf 11074084997) (lf 11074084997)) (node (lf 62125695688745) (lf 1035944472997576788) (lf 62125695688745) (lf 62125695688745)) (node (lf 117112149942421) (lf 9150539935839179931724) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 7453250292487068925960) (lf 3383707) (lf 3383707))) (node (node (lf 1695919) (lf 136353804247160) (lf 1695919) (lf 1695919)) (node (lf 104465551409306) (lf 112157300195368) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510338079) (lf 1035953272982913124) (lf 6510338079) (lf 6510338079)) (node (lf 3277119) (lf 8781397857995132813332) (lf 3277119) (lf 3277119))) (node (node (lf 1261056275853246472) (lf 136347495235608) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8486466157489704943750) (lf 117661972660308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 1103473177566429196) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 7969903260431649685546) (lf 3285391) (lf 3285391))) (node (node (lf 56628540203047) (lf 1035953265466703896) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 1008906378532306998) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919390896) (lf 1103490772168654896) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 11544002571))) (node (node (node (lf 1368199) (lf 125357211574372) (lf 1368199) (lf 1368199)) (node (lf 1080969475564880016) (lf 136349911810138) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804250415255) (lf 9150593979034708475980) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260687) (lf 6272559594774731063308) (lf 3260687) (lf 3260687))) (node (node (lf 1712273) (lf 1026943867054456843) (lf 1712273) (lf 1712273)) (node (lf 4765294659) (lf 131955757547560) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 125351439925338) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244363) (lf 6493992586751244533782) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 100061598367768) (lf 2080595991) (lf 2080595991)) (node (lf 1777873) (lf 125355869110362) (lf 1777873) (lf 1777873)) (node (lf 2040037) (lf 1103500665894404116) (lf 2040037) (lf 2040037)) (node (lf 3424633) (lf 1071978769453793374) (lf 3424633) (lf 3424633))) (node (node (lf 26940786647049) (lf 10469720104) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 117661435953228) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 1103496270666399806) (lf 1859763) (lf 1859763)) (lf 11543052299)))) (node (node (node (node (lf 1106053) (lf 126453166161960) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 918834390011314230) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353741) (lf 131955758202992) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 1103512765488545886) (lf 2039929) (lf 2039929))) (node (node (lf 9887797105876965343236) (lf 117661971939335) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957911) (lf 11543461928) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956297240) (lf 116555346821204) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3162407) (lf 7453277316283856453644) (lf 3162407) (lf 3162407))) (node (node (lf 1677893637) (lf 131948912394247) (lf 1677893637) (lf 1677893637)) (node (lf 11953868503918561476612) (lf 918834391085056054) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504007363) (lf 9150621013826612281444) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 7453250307880231714852) (lf 3391835) (lf 3391835))) (node (node (lf 11476967587) (lf 1035940071326973976) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 918839889314283574) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 134702523777060) (lf 7584211047) (lf 7584211047)) (lf 11543830552))) (node (node (node (lf 1089541) (lf 123156846141536) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 12886179946) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 126456722964582) (lf 14430134467) (lf 14430134467)) (node (lf 210014103650366) (lf 6051225685288554807304) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 385055) (lf 14362402906) (lf 385055) (lf 385055)) (node (lf 136352328261814) (lf 123158187999272) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224209946) (lf 1117009263874359380) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244337) (lf 6125057704176870785044) (lf 3244337) (lf 3244337))) (node (node (lf 10256632912558071889926) (lf 136349911810072) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125908377182341) (lf 126456723505254) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 134702523547656) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 828759099599880230) (lf 3506533) (lf 3506533))) (node (node (lf 125905692565637) (lf 131955757547544) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323533) (lf 9150503894947532996662) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 1103496269055787046) (lf 62129856716849) (lf 62129856716849)) (lf 126450682494987))) (node (node (node (lf 13221601413) (lf 100064618561590) (lf 13221601413) (lf 13221601413)) (node (lf 1369155862660497424) (lf 14362574938) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834406084) (lf 1035945575730430028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260681) (lf 972878683709308936) (lf 3260681) (lf 3260681))) (node (node (lf 3288473613) (lf 125353386082394) (lf 3288473613) (lf 3288473613)) (node (lf 1432179319744348190) (lf 116554273030184) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025162959) (lf 126458199359590) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178821) (lf 891813891221798932) (lf 3178821) (lf 3178821))) (node (node (lf 10537361555) (lf 116559775957016) (lf 10537361555) (lf 10537361555)) (node (lf 13356277897) (lf 1035944474071318612) (lf 13356277897) (lf 13356277897)) (node (lf 135805726941383) (lf 1103490769752735756) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408241) (lf 909834889216999492) (lf 3408241) (lf 3408241))) (node (node (lf 88859811120685952419553286) (lf 126450951569432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 8412724203990356328502) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1103503966308384816) (lf 811091) (lf 811091)) (lf 116558702633044))) (node (node (node (lf 79790579942186610048679940) (lf 126456722931723) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 417811) (lf 1080987066341130336) (lf 417811) (lf 417811)) (node (lf 135804653068487) (lf 9150611993433217990732) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195157) (lf 7231790286609372577804) (lf 3195157) (lf 3195157))) (node (node (lf 1812111379) (lf 123152416636935) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 7114276904) (lf 13356277955) (lf 13356277955)) (node (lf 15101305049) (lf 1080990361923141722) (lf 15101305049) (lf 15101305049)) (node (lf 3457357) (lf 936849887629803542) (lf 3457357) (lf 3457357))) (node (node (lf 6375596055) (lf 100062672109592) (lf 6375596055) (lf 6375596055)) (node (lf 972891882010476680) (lf 136350985551962) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 61030076604459) (lf 1103473178237517846) (lf 61030076604459) (lf 61030076604459)) (lf 3539321)) (node (node (lf 1342097980609806346) (lf 10469851176) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 62127843434573) (lf 112163071803468) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007269) (lf 1103496271069052996) (lf 2007269) (lf 2007269)) (lf 12886007848))))) (node (node (node (node (node (lf 90117) (lf 116553870016519) (lf 90117) (lf 90117)) (node (lf 11745452195) (lf 112161730035788) (lf 11745452195) (lf 11745452195)) (node (lf 12396716465226540220432) (lf 1008922877649223764) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 1103500669249847366) (lf 8121147447) (lf 8121147447))) (node (node (lf 79174032212100) (lf 136352327852152) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466515) (lf 126454307045478) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 1117004865827848268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 8191020978444014092300) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 1117015861950873696) (lf 12013707411) (lf 12013707411)) (node (lf 14161600707) (lf 1080987063388209192) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 8486529217773582450784) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 7674755344256643710998) (lf 3342673) (lf 3342673))) (node (node (lf 15101075601) (lf 12885639192) (lf 15101075601) (lf 15101075601)) (node (lf 99740291179273090748661770) (lf 1117015864433901664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 1103490770423824406) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3383707))) (node (node (node (lf 1138823) (lf 12886310919) (lf 1138823) (lf 1138823)) (node (lf 1062946280693858444) (lf 1035927980323160118) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948497) (lf 12885770330) (lf 16174948497) (lf 16174948497)) (node (lf 16712130745) (lf 7674476113383164837896) (lf 16712130745) (lf 16712130745))) (node (node (lf 112711552966797) (lf 1008922871206674439) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642841239) (lf 131952938975272) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930391) (lf 1008922871877861460) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326247) (lf 972878683977744396) (lf 3326247) (lf 3326247))) (node (node (lf 117108525670533) (lf 11544002584) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289283) (lf 1026920782142144566) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542244) (lf 1117019159479009382) (lf 195719848542244) (lf 195719848542244)) (node (lf 3318163) (lf 891813892295540772) (lf 3318163) (lf 3318163))) (node (node (lf 15235080355) (lf 1008922871206674456) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 1026926280371372086) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960527) (lf 1103496268921569316) (lf 7449960527) (lf 7449960527)) (lf 12885098503))) (node (node (node (lf 1409392645) (lf 11543592967) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 1035940074951065676) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 1117024661869101168) (lf 48933972369429) (lf 48933972369429)) (node (lf 3252619) (lf 7453223270889304653832) (lf 3252619) (lf 3252619))) (node (node (lf 1187975) (lf 125358687969380) (lf 1187975) (lf 1187975)) (node (lf 12819259547) (lf 136352327729192) (lf 12819259547) (lf 12819259547)) (node (lf 14832804045) (lf 131955757547610) (lf 14832804045) (lf 14832804045)) (node (lf 3473717) (lf 7674584206371291693076) (lf 3473717) (lf 3473717))) (node (node (lf 117657878806662) (lf 14361624600) (lf 117657878806662) (lf 117657878806662)) (node (lf 1468229558381068294) (lf 117661435789388) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16040911075) (lf 1103496267042521096) (lf 16040911075) (lf 16040911075)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383))) (node (node (lf 1026915284114751620) (lf 131948912263192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 954863183674900534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194349) (lf 134702523826218) (lf 16175194349) (lf 16175194349)) (lf 136348502523928))) (node (node (node (lf 1105927) (lf 116561118134279) (lf 1105927) (lf 1105927)) (node (lf 106114751766673) (lf 131955757908080) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748167) (lf 1035940071327088716) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244301) (lf 7674755336560062316552) (lf 3244301) (lf 3244301))) (node (node (lf 9731940489) (lf 7114276875) (lf 9731940489) (lf 9731940489)) (node (lf 105565935550638) (lf 1080980466318344232) (lf 105565935550638) (lf 105565935550638)) (node (lf 14967029966) (lf 1117024663345496176) (lf 14967029966) (lf 14967029966)) (node (lf 3211591) (lf 7674728321559367811092) (lf 3211591) (lf 3211591))) (node (node (lf 86322065875085) (lf 126455380754456) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564253833) (lf 123159665016928) (lf 14564253833) (lf 14564253833)) (node (lf 16711999717) (lf 1103472078591655956) (lf 16711999717) (lf 16711999717)) (node (lf 3359091) (lf 936859785516154954) (lf 3359091) (lf 3359091))) (node (node (lf 1035923583015338118) (lf 1117024657037197336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 1026920777712959542) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 134703731900490) (lf 2007267) (lf 2007267)) (lf 125354795368459)))) (node (node (node (node (lf 155659) (lf 14362402856) (lf 155659) (lf 155659)) (node (lf 130304007577771) (lf 123156846313568) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178595533) (lf 1080980471687282772) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130791) (lf 1103500669518282826) (lf 16712130791) (lf 16712130791))) (node (node (lf 614411) (lf 112159246467148) (lf 614411) (lf 614411)) (node (lf 169328146415636) (lf 136349911810154) (lf 169328146415636) (lf 169328146415636)) (node (lf 1777753) (lf 1026938377012543572) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 7453160222693544607756) (lf 3162395) (lf 3162395))) (node (node (lf 14161207443) (lf 125351439925259) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 126450951569448) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1035951066711900256) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 828753601236353050) (lf 3424597) (lf 3424597))) (node (node (lf 123158188490896) (lf 12885770264) (lf 123158188490896) (lf 123158188490896)) (node (lf 113263389532298) (lf 1117018063457157220) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676941) (lf 1103503964563554326) (lf 15906676941) (lf 15906676941)) (lf 3506559))) (node (node (node (lf 1204363) (lf 116559775957003) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 112163072213068) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1035951072483262560) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 828743704423596040) (lf 2007261) (lf 2007261))) (node (node (lf 7527046286980976582794) (lf 1035944469373550603) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653869361651925142) (lf 117659958427688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 1026937270387376212) (lf 16711885013) (lf 16711885013)) (node (lf 3162411) (lf 7969903243938975268876) (lf 3162411) (lf 3162411))) (node (node (lf 116558232961156) (lf 14362574872) (lf 116558232961156) (lf 116558232961156)) (node (lf 13758931077) (lf 1116992774689718326) (lf 13758931077) (lf 13758931077)) (node (lf 15369789605) (lf 1103463281693196296) (lf 15369789605) (lf 15369789605)) (node (lf 3473761) (lf 1071957877390688292) (lf 3473761) (lf 3473761))) (node (node (lf 1351717) (lf 1080980466318344216) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 1116998272918945846) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957436235982) (lf 1103475378334548006) (lf 131957436235982) (lf 131957436235982)) (lf 9060433944))) (node (node (node (lf 4630814725) (lf 136350985551883) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 116558702264404) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 8486457149184428113996) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3350935) (lf 7969741112153366380552) (lf 3350935) (lf 3350935))) (node (node (lf 1695883) (lf 131955757547527) (lf 1695883) (lf 1695883)) (node (lf 12752142490) (lf 1008918473160097832) (lf 12752142490) (lf 12752142490)) (node (lf 1826911) (lf 123159664476256) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 828753600833699860) (lf 3408183) (lf 3408183))) (node (node (lf 48929945346069) (lf 126450682626072) (lf 48929945346069) (lf 48929945346069)) (node (lf 14430101703) (lf 112161729626188) (lf 14430101703) (lf 14430101703)) (node (lf 16040911047) (lf 1103463281961631756) (lf 16040911047) (lf 16040911047)) (node (lf 3457387) (lf 1071957877524906022) (lf 3457387) (lf 3457387))) (node (node (lf 56627600613411) (lf 123152416636952) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 1035945574254034998) (lf 1695823) (lf 1695823)) (node (lf 16175177905) (lf 134702523875376) (lf 16175177905) (lf 16175177905)) (lf 10470088744))) (node (node (node (lf 581639) (lf 12885639179) (lf 581639) (lf 581639)) (node (lf 864788446912544912) (lf 126454307012698) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110881943) (lf 8486511192379956658252) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 5682263784414951669772) (lf 3162383) (lf 3162383))) (node (node (lf 1187977) (lf 136347495645195) (lf 1187977) (lf 1187977)) (node (lf 12953526449) (lf 125358687682600) (lf 12953526449) (lf 12953526449)) (node (lf 193520556818520) (lf 1080987063388209242) (lf 193520556818520) (lf 193520556818520)) (node (lf 3342663) (lf 8781587009179482718228) (lf 3342663) (lf 3342663))) (node (node (lf 14832345229) (lf 105565330522136) (lf 14832345229) (lf 14832345229)) (node (lf 1777861) (lf 131955758039152) (lf 1777861) (lf 1777861)) (node (lf 2040039) (lf 1103489670777962516) (lf 2040039) (lf 2040039)) (node (lf 3252619) (lf 999913478834339920) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663461) (lf 112160655638568) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 1080963973644107830) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 134706147819630) (lf 2023635) (lf 2023635)) (lf 136349911933048)))) (node (node (node (node (lf 548883) (lf 123151745089547) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 131952939335792) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206733) (lf 125358688436324) (lf 15101206733) (lf 15101206733)) (node (lf 16577781943) (lf 1103512764549021776) (lf 16577781943) (lf 16577781943))) (node (node (lf 1663115) (lf 112157300195335) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578646) (lf 112161729380392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 1117010369560117332) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293467) (lf 7453223273088327909388) (lf 3293467) (lf 3293467))) (node (node (lf 1220629) (lf 1117019160485757030) (lf 1220629) (lf 1220629)) (node (lf 46734412128261) (lf 136347495776296) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504023779) (lf 1117015860944126048) (lf 15504023779) (lf 15504023779)) (node (lf 3277145) (lf 7969741127546529169444) (lf 3277145) (lf 3277145))) (node (node (lf 2885984291) (lf 112156226453528) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 131952938975338) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1103473179177041956) (lf 1957999) (lf 1957999)) (lf 10470121496))) (node (node (node (lf 1597587) (lf 11543461899) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 123158188490848) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 125357211336804) (lf 14430150867) (lf 14430150867)) (node (lf 210014640652382) (lf 6124994647185017716744) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 385035) (lf 1080980466318344203) (lf 385035) (lf 385035)) (node (lf 136902151184567) (lf 116561118134312) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 8855473099850629562452) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 6124994653782087483412) (lf 3326251) (lf 3326251))) (node (node (lf 30238650343447) (lf 126454307012632) (lf 30238650343447) (lf 30238650343447)) (node (lf 125908377247941) (lf 12886311002) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 1103473177297993736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391845) (lf 8781623046772594769956) (lf 3391845) (lf 3391845))) (node (node (lf 6778298373) (lf 125358687682584) (lf 6778298373) (lf 6778298373)) (node (lf 130306155323589) (lf 8486421108292781178934) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317645164718) (lf 1103489671985922086) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 125351036649483))) (node (node (node (lf 13221568645) (lf 954863185621057590) (lf 13221568645) (lf 13221568645)) (node (lf 62125695639569) (lf 116558702395476) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510599237781) (lf 117661435117644) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178761) (lf 828759097586614280) (lf 3178761) (lf 3178761))) (node (node (lf 927837190414745734) (lf 136353804124171) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1564735) (lf 1080976068271767592) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 125358687731812) (lf 6376087631) (lf 6376087631)) (node (lf 3309887) (lf 828759098391920660) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 100067101294616) (lf 1269787) (lf 1269787)) (node (lf 14027382981) (lf 116559776006228) (lf 14027382981) (lf 14027382981)) (node (lf 15503777959) (lf 1103478675124649996) (lf 15503777959) (lf 15503777959)) (node (lf 3309935) (lf 8191264189316566958122) (lf 3309935) (lf 3309935))) (node (node (lf 88858040197222780681601030) (lf 125351439925272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 1026920777310224438) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 1103492971191943216) (lf 974947) (lf 974947)) (lf 100066028216374))) (node (node (node (lf 1630343) (lf 125357211287563) (lf 1630343) (lf 1630343)) (node (lf 1080969475564863632) (lf 1026943870812586080) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609976631495) (lf 8486529206778466173004) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 6493920523659648335884) (lf 3293455) (lf 3293455))) (node (node (lf 14027202705) (lf 1035951066443415559) (lf 14027202705) (lf 14027202705)) (node (lf 5033730115) (lf 136353804124200) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 1080989262411497562) (lf 15101321437) (lf 15101321437)) (node (lf 3342667) (lf 828752501456273430) (lf 3342667) (lf 3342667))) (node (node (lf 4228112411) (lf 1008906378532012056) (lf 4228112411) (lf 4228112411)) (node (lf 14564335753) (lf 126455380754522) (lf 14564335753) (lf 14564335753)) (node (lf 2040049) (lf 1103503964429336596) (lf 2040049) (lf 2040049)) (node (lf 3449251) (lf 8781650092559614853200) (lf 3449251) (lf 3449251))) (node (node (lf 1333091880732508196) (lf 123155772080168) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040845519) (lf 112163071672396) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 1103500668712976446) (lf 1728691) (lf 1728691)) (lf 100064618266664)))) (node (node (node (node (lf 1138821) (lf 9060565032) (lf 1138821) (lf 1138821)) (node (lf 792728653582860428) (lf 954863187030343734) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556881) (lf 136353804714104) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161176) (lf 5460866824533992112136) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112711552868493) (lf 117661972357204) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015777091751) (lf 123156845821992) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509781) (lf 1080980466318393428) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211559) (lf 7674638245168773726220) (lf 3211559) (lf 3211559))) (node (node (lf 5704458261) (lf 131948912394251) (lf 5704458261) (lf 5704458261)) (node (lf 11953940561512599404548) (lf 954863188104085558) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007331) (lf 1080989262411546724) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 828759099465662500) (lf 3440987) (lf 3440987))) (node (node (lf 12013838499) (lf 112157300195352) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 954868686333313078) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856897071) (lf 1103486373316771876) (lf 62129856897071) (lf 62129856897071)) (lf 11543863320))) (node (node (node (lf 872488965) (lf 123156845821963) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 131954281513072) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 1080990367291932774) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 6125057697579801018376) (lf 3162371) (lf 3162371))) (node (node (lf 647199) (lf 14362034187) (lf 647199) (lf 647199)) (node (lf 16644513974) (lf 125357211287592) (lf 16644513974) (lf 16644513974)) (node (lf 1558295504352788506) (lf 9150666041026793046100) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 6493992585651732906004) (lf 3309873) (lf 3309873))) (node (node (lf 10256632915856673923078) (lf 11543052312) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8412670172895966150788) (lf 12886311018) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219142) (lf 1103486371437723656) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539301) (lf 7969786164642314584102) (lf 3539301) (lf 3539301))) (node (node (lf 94569074278532) (lf 136353804124184) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793800333) (lf 963886880704331830) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317723713616) (lf 1103500667102363686) (lf 202317723713616) (lf 202317723713616)) (lf 9060565016))) (node (node (node (lf 11074183301) (lf 1008906381149601846) (lf 11074183301) (lf 11074183301)) (node (lf 11216124826914795094032) (lf 123159664885856) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834406036) (lf 117661435248716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293449) (lf 999900281473581064) (lf 3293449) (lf 3293449))) (node (node (lf 5435957261) (lf 125351037190155) (lf 5435957261) (lf 5435957261)) (node (lf 12953575607) (lf 1008922871206674472) (lf 12953575607) (lf 12953575607)) (node (lf 123160269340878) (lf 1080990368768327782) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195205) (lf 936849887495585812) (lf 3195205) (lf 3195205))) (node (node (lf 85772310036618) (lf 14362705944) (lf 85772310036618) (lf 85772310036618)) (node (lf 14564335815) (lf 116559776137300) (lf 14564335815) (lf 14564335815)) (node (lf 131407143297191) (lf 1103492968776024076) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441009) (lf 936856486981271620) (lf 3441009) (lf 3441009))) (node (node (lf 88859811120685952352403462) (lf 1080990361923141656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 8486511180285328752694) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 1103512762401538096) (lf 811059) (lf 811059)) (lf 116558702665812))) (node (node (node (lf 9739988966106397196292) (lf 12886007914) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499315) (lf 1117015863360159840) (lf 1499315) (lf 1499315)) (node (lf 122609976533143) (lf 1035940071595622476) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 7305577262904345001996) (lf 3227925) (lf 3227925))) (node (node (lf 1812127763) (lf 123154362876000) (lf 1812127763) (lf 1812127763)) (node (lf 13624713411) (lf 131948912263208) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 1117019159478976602) (lf 15101305041) (lf 15101305041)) (node (lf 3490125) (lf 972878684648833046) (lf 3490125) (lf 3490125))) (node (node (lf 6375858207) (lf 1080963973643681816) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1026943871886327904) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 1103478675795738646) (lf 58830516477995) (lf 58830516477995)) (lf 3187075)) (node (node (lf 10994736874783047434250) (lf 131951865233448) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192781) (lf 1080976073640771660) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007253) (lf 1103500669115629636) (lf 2007253) (lf 2007253)) (lf 12885229579))))) (node (node (node (node (node (lf 155653) (lf 116557292929064) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 116559776546900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396716473473078771728) (lf 1026937276158738516) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974951) (lf 1103503967784779846) (lf 974951) (lf 974951))) (node (node (lf 106507) (lf 136352327729163) (lf 106507) (lf 106507)) (node (lf 417829) (lf 1080990364876013670) (lf 417829) (lf 417829)) (node (lf 9076770979996205891734) (lf 9150666036628746534988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 8781316788803793485836) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 1117015860944044043) (lf 14161191059) (lf 14161191059)) (node (lf 15235342531) (lf 1117015860944044072) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 1026943867457142880) (lf 7181475939) (lf 7181475939)) (node (lf 3227987) (lf 8191327228716233981974) (lf 3227987) (lf 3227987))) (node (node (lf 12886179984) (lf 123158187999256) (lf 12886179984) (lf 12886179984)) (node (lf 113813212455107) (lf 1035953270164340836) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177957) (lf 1103492969447112726) (lf 16175177957) (lf 16175177957)) (lf 3408255))) (node (node (node (lf 1204359) (lf 12886310923) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 100066027978806) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 131954281152602) (lf 132506252353681) (lf 132506252353681)) (node (lf 16711884985) (lf 6051198663690790535176) (lf 16711884985) (lf 16711884985))) (node (node (lf 6346382602072256233604) (lf 1008922871206674443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015642742935) (lf 136350985551912) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 8855446078252865290324) (lf 16711885015) (lf 16711885015)) (node (lf 3408169) (lf 999900281742016524) (lf 3408169) (lf 3408169))) (node (node (lf 85771907383428) (lf 100066027552792) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311491) (lf 1035927981396901942) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 9150666050922397696102) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375457) (lf 936849888569327652) (lf 3375457) (lf 3375457))) (node (node (lf 12013887651) (lf 1026937269984591896) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 1035933479626129462) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449960495) (lf 1103500666968145956) (lf 7449960495) (lf 7449960495)) (lf 112155286503435))) (node (node (node (lf 2483134469) (lf 11543592971) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 112160655884364) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 954875277229064268) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 7674584199774221926408) (lf 3260675) (lf 3260675))) (node (node (lf 1433745) (lf 126458199597158) (lf 1433745) (lf 1433745)) (node (lf 12819194011) (lf 954875276826345512) (lf 12819194011) (lf 12819194011)) (node (lf 14832803997) (lf 136353804124250) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 7969732111551181389844) (lf 3506485) (lf 3506485))) (node (node (lf 963870385950048390) (lf 6040125464) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1468229558850871302) (lf 112161729495116) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15504007367) (lf 1103500665089097736) (lf 15504007367) (lf 15504007367)) (node (lf 3359083) (lf 936849888703545382) (lf 3359083) (lf 3359083))) (node (node (lf 125355869642884) (lf 136347495645208) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854109071898132620) (lf 8855392018564662329398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194321) (lf 1103489672254357546) (lf 16175194321) (lf 16175194321)) (lf 136347495104523))) (node (node (node (lf 73735) (lf 116561118134283) (lf 73735) (lf 73735)) (node (lf 132504104607917) (lf 136353804419192) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 112157300310092) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260685) (lf 8191327221019652587528) (lf 3260685) (lf 3260685))) (node (node (lf 1187981) (lf 131950455947354) (lf 1187981) (lf 1187981)) (node (lf 106115691389105) (lf 1117009263874179112) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 1026943867054456922) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 8781532965983954173972) (lf 3227975) (lf 3227975))) (node (node (lf 121506572230805) (lf 11543592984) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630345) (lf 125358688272484) (lf 1630345) (lf 1630345)) (node (lf 1892581) (lf 1103473178103300116) (lf 1892581) (lf 1892581)) (node (lf 3391859) (lf 972888582535184458) (lf 3391859) (lf 3391859))) (node (node (lf 1035927981061849222) (lf 11544002600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 8855464076158700388406) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 134704134553680) (lf 2007251) (lf 2007251)) (lf 126454307012619)))) (node (node (node (node (lf 286731) (lf 14361624587) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 125355869569124) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 1117009268706312276) (lf 15101206735) (lf 15101206735)) (node (lf 16712130775) (lf 1103512764146368586) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155211) (lf 112156226453515) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 1117024659453182064) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 1035945576267300948) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 7674521151578461880332) (lf 3195163) (lf 3195163))) (node (node (lf 12013756563) (lf 1080989262411497483) (lf 12013756563) (lf 12013756563)) (node (lf 55530505150531) (lf 1080990361923141672) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913024067) (lf 8855473106447699329120) (lf 6913024067) (lf 6913024067)) (node (lf 3473749) (lf 882806692369694746) (lf 3473749) (lf 3473749))) (node (node (lf 15033958544) (lf 131954281152536) (lf 15033958544) (lf 15033958544)) (node (lf 112163810721930) (lf 126455380787302) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906676909) (lf 1103512760656707606) (lf 15906676909) (lf 15906676909)) (lf 9060024331))) (node (node (node (lf 1335435) (lf 14362706055) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 116561118724180) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 123158188081248) (lf 5704933443) (lf 5704933443)) (node (lf 1941725) (lf 7969660047360073564168) (lf 1941725) (lf 1941725))) (node (node (lf 139275) (lf 116555346771975) (lf 139275) (lf 139275)) (node (lf 9076626847213796245654) (lf 1008906378532012072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 8855464092651374805076) (lf 16711950553) (lf 16711950553)) (node (lf 3195179) (lf 8191264172823892541452) (lf 3195179) (lf 3195179))) (node (node (lf 954848892909928580) (lf 10469720088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15369674949) (lf 112163072344140) (lf 15369674949) (lf 15369674949)) (node (lf 15906676933) (lf 1103464381204840456) (lf 15906676933) (lf 15906676933)) (node (lf 3490145) (lf 8191264186018032074788) (lf 3490145) (lf 3490145))) (node (node (lf 2751766563) (lf 1117009263874179096) (lf 2751766563) (lf 2751766563)) (node (lf 112713566560397) (lf 963882482657755190) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235950) (lf 1103478676869480486) (lf 131957436235950) (lf 131957436235950)) (lf 9328869400))) (node (node (node (lf 9463472261) (lf 136350985707640) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 1008922875233304660) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 954875278302806092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3482023) (lf 8191102041038283653128) (lf 3482023) (lf 3482023))) (node (node (lf 1433735) (lf 131955757736048) (lf 1433735) (lf 1433735)) (node (lf 12752076954) (lf 1026932871938015272) (lf 12752076954) (lf 12752076954)) (node (lf 6510338139) (lf 1080987070233444448) (lf 6510338139) (lf 6510338139)) (node (lf 3424567) (lf 7969741118750436147220) (lf 3424567) (lf 3424567))) (node (node (lf 48929945346057) (lf 7113867288) (lf 48929945346057) (lf 48929945346057)) (node (lf 15503909063) (lf 1080976072298594380) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 1103464381473275916) (lf 16040911015) (lf 16040911015)) (node (lf 3506539) (lf 8191327237512327004198) (lf 3506539) (lf 3506539))) (node (node (lf 30239724216359) (lf 1080987063388209176) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465227) (lf 1080981570527821878) (lf 5436465227) (lf 5436465227)) (node (lf 132507057660081) (lf 1103486374122078256) (lf 132507057660081) (lf 132507057660081)) (lf 10469310475))) (node (node (node (lf 1122439) (lf 123158187999243) (lf 1122439) (lf 1122439)) (node (lf 1080969475564880044) (lf 10469851226) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804250415303) (lf 1008918473831350348) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 6051198665889813790732) (lf 3211535) (lf 3211535))) (node (node (lf 11879456905) (lf 1026943867054456839) (lf 11879456905) (lf 11879456905)) (node (lf 106115624272048) (lf 126458199326760) (lf 106115624272048) (lf 106115624272048)) (node (lf 193520556818512) (lf 1117015860944044122) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162443) (lf 8781623037976501747732) (lf 3162443) (lf 3162443))) (node (node (lf 121506572181645) (lf 918834384642424856) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564237449) (lf 136353804550264) (lf 14564237449) (lf 14564237449)) (node (lf 16712081637) (lf 1103490770289606676) (lf 16712081637) (lf 16712081637)) (node (lf 3375481) (lf 999917876880851032) (lf 3375481) (lf 3375481))) (node (node (lf 22542605918217) (lf 116558702215208) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 1116992771199942710) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1103489673596534846) (lf 2023603) (lf 2023603)) (lf 136349911810059)))) (node (node (node (node (lf 548899) (lf 125353386082344) (lf 548899) (lf 548899)) (node (lf 130304007577765) (lf 136350985846904) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948557) (lf 126458200064102) (lf 16174948557) (lf 16174948557)) (node (lf 16577650871) (lf 1103503968992739416) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 112157300195339) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 116559775957032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549291054346960920) (lf 1026937269984641108) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3326235) (lf 828753600296828940) (lf 3326235) (lf 3326235))) (node (node (lf 1677893651) (lf 1117019159478976523) (lf 1677893651) (lf 1677893651)) (node (lf 55530505150469) (lf 1117024657037197352) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789635) (lf 9150666047623862812768) (lf 15369789635) (lf 15369789635)) (node (lf 3342681) (lf 6494019616045590200356) (lf 3342681) (lf 3342681))) (node (node (lf 2886000675) (lf 1008918473160097816) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 136350985551978) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 1103475378200330276) (lf 62129856929895) (lf 62129856929895)) (lf 9060024344))) (node (node (node (lf 1597603) (lf 11543863386) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 125357211746404) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1080989267780304996) (lf 14295916739) (lf 14295916739)) (node (lf 210014640652350) (lf 828744803935240200) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 647179) (lf 1117009264881107028) (lf 647179) (lf 647179)) (node (lf 12886417590) (lf 14362869800) (lf 12886417590) (lf 12886417590)) (node (lf 1558297154224275530) (lf 9150621005030519259220) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 828744804740546580) (lf 3178801) (lf 3178801))) (node (node (lf 84022336846697872777953286) (lf 10469851160) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747289221) (lf 123158188621920) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1103475376321282056) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 8781650068370359042084) (lf 3424613) (lf 3424613))) (node (node (lf 10773348921001831055364) (lf 126458199326744) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724033677) (lf 918834386655871030) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 1103490771497566246) (lf 131407076245678) (lf 131407076245678)) (lf 125353654517784))) (node (node (node (lf 10000375941) (lf 117659959091254) (lf 10000375941) (lf 10000375941)) (node (lf 1369121227842846736) (lf 1080980469271363668) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311307415701) (lf 1008923977966157900) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 7969786148149640167432) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 136353804279928) (lf 1187857) (lf 1187857)) (node (lf 4228309039) (lf 1117004865827602472) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 1080989269256700004) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 7969786154746709934100) (lf 3350935) (lf 3350935))) (node (node (lf 1270031589404983306) (lf 12886310936) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14564253893) (lf 1008922876307046484) (lf 14564253893) (lf 14564253893)) (node (lf 131407143526599) (lf 134702523580428) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342703) (lf 972878686393663536) (lf 3342703) (lf 3342703))) (node (node (lf 88859811084653856798556166) (lf 1080989262411497496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1080963973643976758) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 1103496269726875696) (lf 974931) (lf 974931)) (lf 100066027552779))) (node (node (node (lf 22541129293829) (lf 125357211607140) (lf 22541129293829) (lf 22541129293829)) (node (lf 1466419) (lf 1035951070067343456) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 1026932872340865100) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326223) (lf 828743704692031500) (lf 3326223) (lf 3326223))) (node (node (lf 1204243) (lf 1035951068658057312) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 123151745499176) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 1117018059967332442) (lf 15101321433) (lf 15101321433)) (node (lf 3375437) (lf 828753600967917590) (lf 3375437) (lf 3375437))) (node (node (lf 6375596059) (lf 1026920777309929496) (lf 6375596059) (lf 6375596059)) (node (lf 1712265) (lf 11543593050) (lf 1712265) (lf 1712265)) (node (lf 136355549855972) (lf 1103512760522489876) (lf 136355549855972) (lf 136355549855972)) (lf 3473785)) (node (node (lf 1333088032240467976) (lf 125354795368488) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8781650092566125297862) (lf 1026932878112227404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1108019663920054450) (lf 1103490773510832196) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 100059182333963)))) (node (node (node (node (lf 1204357) (lf 9329000488) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907620) (lf 117659959263286) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178579089) (lf 123158187999322) (lf 132505178579089) (lf 132505178579089)) (node (lf 25233924214) (lf 6051162634893771505672) (lf 25233924214) (lf 25233924214))) (node (node (lf 95118293049477) (lf 117661971939339) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091735) (lf 125355869110312) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384981) (lf 1117009263874228308) (lf 14564384981) (lf 14564384981)) (node (lf 3227943) (lf 882806691430170636) (lf 3227943) (lf 3227943))) (node (node (lf 5704425477) (lf 136348502524010) (lf 5704425477) (lf 5704425477)) (node (lf 11953940565910645915652) (lf 117659959394358) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1035953273856082082) (lf 1117018059967381604) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473755) (lf 7010555471708161441828) (lf 3473755) (lf 3473755))) (node (node (lf 15235063971) (lf 1080976068271767576) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104460) (lf 117660630564918) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584211023) (lf 1103489671851704356) (lf 7584211023) (lf 7584211023)) (lf 100059182202887))) (node (node (node (lf 1409359877) (lf 123156846174304) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 136352328024184) (lf 11879702695) (lf 11879702695)) (node (lf 963886882651390098) (lf 1117019164310962278) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3187075) (lf 828752500516749320) (lf 3187075) (lf 3187075))) (node (node (lf 647215) (lf 123159664713824) (lf 647215) (lf 647215)) (node (lf 136352328261814) (lf 126456722931752) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 125358687682650) (lf 15101305045) (lf 15101305045)) (node (lf 3326257) (lf 7231862348601457147924) (lf 3326257) (lf 3326257))) (node (node (lf 10256632915856606773254) (lf 12885229592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1630279) (lf 131954281644144) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 1103489669972656136) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359079) (lf 855785095410728998) (lf 3359079) (lf 3359079))) (node (node (lf 125355869642914) (lf 125351037190168) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886822541) (lf 8265096208204882935862) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317723713584) (lf 1103503965637296166) (lf 202317723713584) (lf 202317723713584)) (lf 9329000472))) (node (node (node (lf 13221666949) (lf 1026920779659116598) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783085) (lf 125358688141412) (lf 106114751783085) (lf 106114751783085)) (node (lf 9002984002601856041108) (lf 1117010369023246412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326217) (lf 7969849198544423469064) (lf 3326217) (lf 3326217))) (node (node (lf 3288473609) (lf 126452897726554) (lf 3288473609) (lf 3288473609)) (node (lf 12953575599) (lf 1026937269984591912) (lf 12953575599) (lf 12953575599)) (node (lf 15034212566) (lf 1117019165787357286) (lf 15034212566) (lf 15034212566)) (node (lf 3227973) (lf 972878684514615316) (lf 3227973) (lf 3227973))) (node (node (lf 10537361557) (lf 11543461912) (lf 10537361557) (lf 10537361557)) (node (lf 1712327) (lf 1080980470345105492) (lf 1712327) (lf 1712327)) (node (lf 135805189808295) (lf 1103496267310956556) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457393) (lf 999906881764573252) (lf 3457393) (lf 3457393))) (node (node (lf 127005875298467) (lf 1117019159478976536) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 1008906379203444790) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 134702926594110) (lf 679987) (lf 679987)) (lf 14362574983))) (node (node (node (lf 9740061023700435124228) (lf 12885770251) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12282388643) (lf 125354795417700) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 8855473095452583051340) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162391) (lf 7453151215494289850380) (lf 3162391) (lf 3162391))) (node (node (lf 5570224147) (lf 123152416636939) (lf 5570224147) (lf 5570224147)) (node (lf 14161584323) (lf 136347495645224) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 131948912394330) (lf 15101272273) (lf 15101272273)) (node (lf 3178833) (lf 999900282413105174) (lf 3178833) (lf 3178833))) (node (node (lf 12953297041) (lf 112163071557656) (lf 12953297041) (lf 12953297041)) (node (lf 58829979623499) (lf 1035951071141085280) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 134702523662358) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3219847)) (node (node (lf 10994736874783047434250) (lf 136349911810088) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843418129) (lf 1117004870659801164) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 1103503967650562116) (lf 2023543) (lf 2023543)) (lf 112155286634503))))) (node (node (node (node (node (lf 286725) (lf 116553870016523) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 14362706076) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448525) (lf 1035944475413495892) (lf 14027448525) (lf 14027448525)) (node (lf 974903) (lf 1103512763877933126) (lf 974903) (lf 974903))) (node (node (lf 221195) (lf 954875276826345479) (lf 221195) (lf 221195)) (node (lf 417813) (lf 1117019161895043174) (lf 417813) (lf 417813)) (node (lf 9076798002144061472918) (lf 117661971988564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 6051207673089068548108) (lf 3326231) (lf 3326231))) (node (node (lf 10403111059) (lf 1035953267681312868) (lf 10403111059) (lf 10403111059)) (node (lf 14161633475) (lf 1035953265466703912) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 8855464099248444571744) (lf 6778806339) (lf 6778806339)) (node (lf 3375445) (lf 6125057707475405668378) (lf 3375445) (lf 3375445))) (node (node (lf 15033663632) (lf 125357211287576) (lf 15033663632) (lf 15033663632)) (node (lf 927853687049044106) (lf 125355869159524) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177933) (lf 1103496267982045206) (lf 16175177933) (lf 16175177933)) (lf 3441023))) (node (node (node (lf 1335431) (lf 112161729380363) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 1080963976596946998) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906966672) (lf 136352327729242) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1121531563521802424) (lf 6124985639985762959368) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7526974222789667537028) (lf 1026937269984591883) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010591510958326464662) (lf 105565330522152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 9150593983432754987092) (lf 15101272277) (lf 15101272277)) (node (lf 3457321) (lf 7453340366678639755276) (lf 3457321) (lf 3457321))) (node (node (lf 954848892909928580) (lf 12886179864) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14295867589) (lf 100067101720630) (lf 14295867589) (lf 14295867589)) (node (lf 1603336999258325028) (lf 1117024657037197418) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408225) (lf 972878685588357156) (lf 3408225) (lf 3408225))) (node (node (lf 15235113123) (lf 1035944469373550616) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323595) (lf 105565330948150) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449927759) (lf 1103503965503078436) (lf 7449927759) (lf 7449927759)) (lf 116557292929048))) (node (node (node (lf 4630618117) (lf 131952938975243) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 1117004868243882060) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 8265096220299510841420) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 7969732104954111623176) (lf 3318163) (lf 3318163))) (node (node (lf 1695889) (lf 14362402922) (lf 1695889) (lf 1695889)) (node (lf 12013887643) (lf 117661435002920) (lf 12013887643) (lf 12013887643)) (node (lf 14832738461) (lf 1026943874704900192) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 8191093040436098662420) (lf 3522869) (lf 3522869))) (node (node (lf 117659959222406) (lf 123151745089560) (lf 117659959222406) (lf 117659959222406)) (node (lf 12027736546106338197510) (lf 1008918478260535372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007335) (lf 1103503963624030216) (lf 15504007335) (lf 15504007335)) (node (lf 3391851) (lf 972878685722574886) (lf 3391851) (lf 3391851))) (node (node (lf 1368103) (lf 1026943867054456856) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 117659958722614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 1103490771766001706) (lf 16175194289) (lf 16175194289)) (lf 136348770959384))) (node (node (node (lf 188423) (lf 14362869895) (lf 188423) (lf 188423)) (node (lf 132503030833297) (lf 123155772080218) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 1117004865827717196) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293453) (lf 8781623031379431981064) (lf 3293453) (lf 3293453))) (node (node (lf 11879456909) (lf 131948912263179) (lf 11879456909) (lf 11879456909)) (node (lf 12953575609) (lf 14362034216) (lf 12953575609) (lf 12953575609)) (node (lf 53332690018385) (lf 1035951066443415642) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260743) (lf 8191246162823429537812) (lf 3260743) (lf 3260743))) (node (node (lf 10537312397) (lf 131952938975256) (lf 10537312397) (lf 10537312397)) (node (lf 1712325) (lf 126458199900262) (lf 1712325) (lf 1712325)) (node (lf 16712081639) (lf 1103478675661520916) (lf 16712081639) (lf 16712081639)) (node (lf 3424627) (lf 999910180299456586) (lf 3424627) (lf 3424627))) (node (node (lf 1035927981531652230) (lf 100066027552808) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730831) (lf 8855473083357955145782) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 134704671424600) (lf 2007219) (lf 2007219)) (lf 10470088810)))) (node (node (node (node (lf 548875) (lf 123151745089543) (lf 548875) (lf 548875)) (node (lf 130303739125925) (lf 126455381196902) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948559) (lf 14362869850) (lf 16174948559) (lf 16174948559)) (node (lf 16712130743) (lf 1103500669920936016) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269899) (lf 1008918473160097803) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 100067101294632) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 117661972119636) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244315) (lf 7453178237092054122508) (lf 3244315) (lf 3244315))) (node (node (lf 14161240211) (lf 126450951569419) (lf 14161240211) (lf 14161240211)) (node (lf 55531042021443) (lf 1117019159478976552) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024035) (lf 9150621011627589025888) (lf 6913024035) (lf 6913024035)) (node (lf 3490133) (lf 972878684917268506) (lf 3490133) (lf 3490133))) (node (node (lf 1335331) (lf 136352327729176) (lf 1335331) (lf 1335331)) (node (lf 113263322349706) (lf 1080990365949755494) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906480301) (lf 1103472078994309146) (lf 15906480301) (lf 15906480301)) (lf 10470088728))) (node (node (node (lf 1597579) (lf 11543461895) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 14362869916) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 1117015865776078944) (lf 5704933395) (lf 5704933395)) (node (lf 16376496348) (lf 8781316786604770230280) (lf 16376496348) (lf 16376496348))) (node (node (lf 253969) (lf 116557293109332) (lf 253969) (lf 253969)) (node (lf 9076653869361651826838) (lf 1080963973643681832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570708) (lf 9150611997831264501844) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244331) (lf 8781559983183671934988) (lf 3244331) (lf 3244331))) (node (node (lf 116558702747780) (lf 123155772080152) (lf 116558702747780) (lf 116558702747780)) (node (lf 14295801989) (lf 116561118855252) (lf 14295801989) (lf 14295801989)) (node (lf 15906676901) (lf 1103466580228128776) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 7969930278730879074340) (lf 3514795) (lf 3514795))) (node (node (lf 6778298403) (lf 14362034200) (lf 6778298403) (lf 6778298403)) (node (lf 121509793849485) (lf 8265060179407863906358) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080995317645164718) (lf 134702523793446) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 123151744958475))) (node (node (node (lf 10000343173) (lf 105565331185718) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 1026937273742819412) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 8855392030659290234956) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3514795) (lf 8781397851398063046664) (lf 3514795) (lf 3514795))) (node (node (lf 1695879) (lf 131955757547531) (lf 1695879) (lf 1695879)) (node (lf 11946770586) (lf 1035940071326973992) (lf 11946770586) (lf 11946770586)) (node (lf 6510338127) (lf 1117015867252473952) (lf 6510338127) (lf 6510338127)) (node (lf 3473719) (lf 8191102047635353419796) (lf 3473719) (lf 3473719))) (node (node (lf 48929945329673) (lf 131948911853592) (lf 48929945329673) (lf 48929945329673)) (node (lf 127008023044291) (lf 1117004869317623884) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577781959) (lf 1103472078054785036) (lf 16577781959) (lf 16577781959)) (node (lf 3244399) (lf 7453277332776530870314) (lf 3244399) (lf 3244399))) (node (node (lf 56628540153895) (lf 1117015860944044056) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 1117010367546851382) (lf 5436465223) (lf 5436465223)) (node (lf 16174948529) (lf 1103489672657010736) (lf 16174948529) (lf 16174948529)) (lf 11544002695))) (node (node (node (lf 1237127) (lf 125357211287559) (lf 1237127) (lf 1237127)) (node (lf 1080961229026328720) (lf 131951865233498) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 8855446073854818779212) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 6124985642184786214924) (lf 3244303) (lf 3244303))) (node (node (lf 1450129) (lf 1026943869403299936) (lf 1450129) (lf 1450129)) (node (lf 1597507) (lf 14362165288) (lf 1597507) (lf 1597507)) (node (lf 193520556769360) (lf 1035953265466703962) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195211) (lf 6125057705276382412822) (lf 3195211) (lf 3195211))) (node (node (lf 990878240020267148) (lf 117659958427672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613961) (lf 123156845822042) (lf 1613961) (lf 1613961)) (node (lf 1974501) (lf 1103496267847827476) (lf 1974501) (lf 1974501)) (node (lf 3408249) (lf 1071975470918910040) (lf 3408249) (lf 3408249))) (node (node (lf 26940786663433) (lf 14362574888) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 9150666024534118629430) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 1103490773108179006) (lf 1859795) (lf 1859795)) (lf 11543830568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 105565331357750) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432081) (lf 14362869866) (lf 14027432081) (lf 14027432081)) (node (lf 1117028512710705334) (lf 1103512765085892696) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1206973497100812292) (lf 1080976068271767563) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107957927) (lf 14362705960) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486494232) (lf 1035944469373599828) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3195173) (lf 7453250294686092181516) (lf 3195173) (lf 3195173))) (node (node (lf 5704425491) (lf 1117019160754192486) (lf 5704425491) (lf 5704425491)) (node (lf 55531042021381) (lf 105565331488822) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789603) (lf 8855473108646722584676) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 7010528450110397169700) (lf 3359067) (lf 3359067))) (node (node (lf 11208532131) (lf 1026932871938015256) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 1117024660526923888) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 1103478676735262756) (lf 7584211051) (lf 7584211051)) (lf 9328459800))) (node (node (node (lf 7158066364012550996100) (lf 123156845821959) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 126456723374182) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1117018064799334500) (lf 14295916691) (lf 14295916691)) (node (lf 210014640521278) (lf 7969669054559328321544) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 385031) (lf 1117009263874179083) (lf 385031) (lf 385031)) (node (lf 136352328261814) (lf 12885639208) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224275482) (lf 1080980466318524500) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 6051225691885624573972) (lf 3211569) (lf 3211569))) (node (node (lf 10256524826167014998022) (lf 131951865233432) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907840311429) (lf 125357211877476) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 1103478674856214536) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457381) (lf 828755801064947750) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 14362165272) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301325) (lf 8855355989767643299894) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974385) (lf 1103492970520854566) (lf 1974385) (lf 1974385)) (lf 126452897726488))) (node (node (node (lf 11074117765) (lf 100061598367751) (lf 11074117765) (lf 11074117765)) (node (lf 11216124826914795094032) (lf 1117009266290393172) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330671253) (lf 1026938376475672652) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 936849886690279432) (lf 3227913) (lf 3227913))) (node (node (lf 1140957193) (lf 123151745499147) (lf 1140957193) (lf 1140957193)) (node (lf 4228309023) (lf 117661971939368) (lf 4228309023) (lf 4228309023)) (node (lf 12913153249393756454942) (lf 1117018066275729508) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3547567) (lf 882806691967041556) (lf 3547567) (lf 3547567))) (node (node (lf 10404368998033136959498) (lf 112161729380376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1630405) (lf 1026937274816561236) (lf 1630405) (lf 1630405)) (node (lf 127008828350631) (lf 1103486371706159116) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375473) (lf 8781541988576371720240) (lf 3375473) (lf 3375473))) (node (node (lf 88859811120682653817520134) (lf 1117018059967332376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989323) (lf 1116992771199811638) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 1103500667773452336) (lf 974899) (lf 974899)) (lf 12886179851))) (node (node (node (lf 22541666230281) (lf 126456723202150) (lf 22541666230281) (lf 22541666230281)) (node (lf 450611) (lf 123155772162144) (lf 450611) (lf 450611)) (node (lf 118211661586583) (lf 8855464088253328293964) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178773) (lf 7010429357724455305228) (lf 3178773) (lf 3178773))) (node (node (lf 1543675923) (lf 1035951066443415563) (lf 1543675923) (lf 1543675923)) (node (lf 5570650179) (lf 125351037190184) (lf 5570650179) (lf 5570650179)) (node (lf 15101321425) (lf 126450951569498) (lf 15101321425) (lf 15101321425)) (node (lf 3391821) (lf 8191102048734865047574) (lf 3391821) (lf 3391821))) (node (node (lf 4228112407) (lf 1035927976698888216) (lf 4228112407) (lf 4228112407)) (node (lf 1777801) (lf 131952938975322) (lf 1777801) (lf 1777801)) (node (lf 61030076801099) (lf 1103472078725873686) (lf 61030076801099) (lf 61030076801099)) (lf 3506553)) (node (node (lf 1400875) (lf 126454307012648) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1035940077366984780) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 1103492972534120516) (lf 2040053) (lf 2040053)) (lf 12885229575)))) (node (node (node (node (lf 1335429) (lf 131950455947304) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907596) (lf 100066027847734) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16175079633) (lf 125357211287642) (lf 16175079633) (lf 16175079633)) (node (lf 206716307161176) (lf 7231754255613330292744) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112710479093893) (lf 117661972389972) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 126455380754472) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043093) (lf 8412724220483030745172) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260711) (lf 909828289194442764) (lf 3260711) (lf 3260711))) (node (node (lf 10182981044251920580612) (lf 136348770959466) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14295802051) (lf 100067101589558) (lf 14295802051) (lf 14295802051)) (node (lf 1876069) (lf 9150666049822886068324) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 7674638258362913259556) (lf 3490139) (lf 3490139))) (node (node (lf 11476983971) (lf 1117004865827602456) (lf 11476983971) (lf 11476983971)) (node (lf 1495237412451287052) (lf 105565330817078) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584210991) (lf 1103490771363348516) (lf 7584210991) (lf 7584210991)) (lf 100064618266648))) (node (node (node (lf 2483101701) (lf 125355869397092) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 954875281658249292) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 131954281152618) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 7010501413119470108680) (lf 3195139) (lf 3195139))) (node (node (lf 81605370723245044590002182) (lf 123159664394251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16644571321) (lf 12885770280) (lf 16644571321) (lf 16644571321)) (node (lf 15101305037) (lf 126458199326810) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 7305649324896429572116) (lf 3375413) (lf 3375413))) (node (node (lf 118209782145171) (lf 112155286634520) (lf 118209782145171) (lf 118209782145171)) (node (lf 1468216364241534982) (lf 136352328155256) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 13208400238163494748198) (lf 1103490769484300296) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408231) (lf 882806693175001126) (lf 3408231) (lf 3408231))) (node (node (lf 1026915284114751620) (lf 126450683035672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 8412670160794827784246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792661942320) (lf 1103512761730449446) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 131950455947288))) (node (node (node (lf 13221798021) (lf 1080963975187660854) (lf 13221798021) (lf 13221798021)) (node (lf 132503030849709) (lf 126458199769190) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002017000365523092) (lf 1008918473160212556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 7453367386077380771848) (lf 3178765) (lf 3178765))) (node (node (lf 5435957257) (lf 126450683035659) (lf 5435957257) (lf 5435957257)) (node (lf 106115691372719) (lf 1035944469373550632) (lf 106115691372719) (lf 106115691372719)) (node (lf 15034212558) (lf 131955757547626) (lf 15034212558) (lf 15034212558)) (node (lf 3342661) (lf 1071957876316946452) (lf 3342661) (lf 3342661))) (node (node (lf 10537361549) (lf 123156845821976) (lf 10537361549) (lf 10537361549)) (node (lf 14027382921) (lf 1117009267364134996) (lf 14027382921) (lf 14027382921)) (node (lf 9076870067985174806694) (lf 1103512759985618956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 972886383511928902) (lf 3482023) (lf 3482023))) (node (node (lf 127005875364007) (lf 131948912394264) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 8855446061760190873654) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 134703329247300) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125354795368455))) (node (node (node (lf 9740061028098481635332) (lf 131954281341040) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12282388627) (lf 1080989265364385892) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 9150621000632472748108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 7674512144379207122956) (lf 3211543) (lf 3211543))) (node (node (lf 10134659219) (lf 1080987064931844192) (lf 10134659219) (lf 10134659219)) (node (lf 15235326147) (lf 1026943867054456872) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764496) (lf 136347495776346) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211601) (lf 7453367393773962166294) (lf 3211601) (lf 3211601))) (node (node (lf 15100780689) (lf 116561118134296) (lf 15100780689) (lf 15100780689)) (node (lf 58829979639883) (lf 123156845903968) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 1103486372377247766) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3416479)) (node (node (lf 11745468587) (lf 100067102130230) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192721) (lf 117661972824148) (lf 62128917192721) (lf 62128917192721)) (node (lf 991351) (lf 1103512763743715396) (lf 991351) (lf 991351)) (lf 112159246352424))))))
set_option maxRecDepth 524288 in
private def p34845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bba872c0910476034a1c5c093071519ae03280bf0cd61dec329807d000e0712871c26701a543860778186a0a302fc8288136871f024c1c74fa59f4a101286fcb0d0b422c4286ec071047a034a82bc24b20ad436e2db8404a1a305cc04390d08e8f1d1c3bf87850c6543662728404a1af03bc06950d587ca138a869c28f0d41434607d828f20d1433e20b80d2a19b031c13850c5a18a0e3a865c1ef04b63f2481550c9879a019482e434180ca0d02863c0bf0cd61dec37e8402a18b00a406950c38ad216d2860c41d01a542fe07280d2a0e70f9c123907280f70194004807a8ceb19d405f50bd8cae1c02321c0650c8542ee1ed90b98c8e0d1285bc66b017d42d605f866b0ef6194c03e41c5838a0752859c62505711d963bf87650bbd42c62e782708103019404050af80ca07b401f8078a15b195c35c5027a04e0202855c06500f5415e2ad85b4a07b0194020807a8d43019482b87230d42074c00880072079415e032865b0d0a415a368c7510da142a62e7826ea14f1a04347503f802e02fc81f863e8d631c8c35850a5848216d2851c06f08d6050a36ec76b0db942860cc821ea13f171c7d4509d81fe40b2375c6d50dd5426e2e38270a133059c7e6509780ae08340cc81ba8cdb19b405f5041817e41040aa509585d60afa823c197208d424e30c82baa12303fc847c06f0281423603280d7012e01ec845c6570cc51d76038875ca11310ac22441f9811207e2843d01d03e61a9c3ba508580da013c810508385d60aaa840c2eb055141fe38186d50cd141f635887230ccd1a6e04680e704261a6a83dc0511f6541e649a811b14a541de11e81e08d4f1d7c353464f88561244327475d847a1d727eecfdd09d51c663bf8718a0eb13ac7ee861e8ee31dcc3b846738ce602fa384c77f0e1140960729024a0e717142d847818f061e0480946798cf21df432a507187ce034a372c0e30dc940b6037902ca0df007481046ab8ef61aaa836c03b013141ae0ca853903b51a763b5869c8caf1dac32b506980ce02fc828813ca0cf03c427e818c8cc31df433046b58d6a095a82fcf7b0e61416629190378bbe40dc398469b80ae02920fdc08900d2065482f81fb0d361ab63be86aca09301a482f50358b2e4162372c08d009a029234cc04d009e05ba325c3e12069191e37580bf0c9619d231ec6990d4218f432386530dd24122337c66f017d190e05f866b0cde18f432186530dca4126824807ca0cb02fc1a0866f20c71dac37250618d421c8c374505f832a075281ac08d2069417617a8346a0b7060426f5059971e16845c949df93b616844ef505780f2001409a504da09a02fa35bc09704aa19843be86b6a0ab013c041505381260f84069504fa09e02fa340c76b0d014146340876b0cdd413e3388fc302694136339904b84b21aee32386baa09300241a05025811a059c812467d8ef619f2813c0bf204e194a823c24900e20a6c0f046918ea21a4281dd03b0d3141163bd86988d1b1df434646e18ef61b82821c0bf20831a3481fc77d0cd91a7e07180828d071a0c3a8869ea07b04d403c867d20771dec32950398efa19e281bc7830ec540d61d4838a9f7f024c7df50338c8e1a82818c785205f1dfc3a3502d853a05020e2c6a1017e191c33941bd837a007c0e2502b832a074a814c2550d6b02fc35a90278ef619aa812c05501491d760cb81e08c9b19343ae50238bfe403c31a502181d6020a80fc3ef09c53dfe2ff8f7e8ca31e04328876d203b17fc30e501b8f0219443b6861ca03317ec19384c308b1405e2fd849f0c4d40560d081a30be9193e225870f0c3e193c3bb500fa01e1e02809c5ff0c6d40463b786c18efe1b02807c6510eda187a806c60f0bee0acc313500b8bfe187a804c19d006d401e385844aa00b066402b81bea007181c31b46c98f061b22800c4e91fff1c243bf87269ffb123430f4ffb8856112a7fcc277039e0a423b3c7670bbd1c2e3b9870a8d13193c3444ff78e0e1c5e3c187169feb1c5c3c1876c9fe703bc1354ff185960b34140820484d309a413080d29fdf00c4019851c9fdb069c12382049fd7178c7c84fe9848608127f3c4c30b160ccc1df4fe58632005c36c877b0c753f8e31985bb0f021e0c3ab4fe18c363f7e2748fdd8ee21dcc3944fdb833606641674fd985960b3c0488199048a08127ebc47b08e604427eac06d01da020a7e9c4bd030d3f460818124870f0c041c34fcf81260fa4180838e9f9b03fc0924fcb824a00c40e04fc98d321dec35a4fc7818e061a000c009000a00041e7833f026e3f163738fc38ea21a0a2a7c5450a9e17d27e0c0cb019e00da0cec19b033a17d27dfc3eb071d3ef61f980d29f7712fc1e24fb987ca136a7dbc4cd09d93ed607581869f6703ac7d8c06d01053ebe07f81269f5b12fc1e44fab8b1e18ba7d4c0ef05d609c27d3c4011f4b1b843bd86fc890f09042d9438781260fa41c34481890e17ac2404fa389f618ba7d0c18709e618ba7cfc35309013e6604982fb1f313e7627b8f9b87ca137a7ccc3a307c20e1a7cbc6031f2b124c30f4f938b1e17947c8c4c70c5d3e3e1be85809f1b18742918f8b8ede1cce3bf87329f1317947c3c58f1f0b12fc3174f8386fa12ea210c40d0842034a7c0c5ff0abe164c7bfc61d0c6a3df63b68f7b8f061e027bcc10f02b53dde21a8437006d3dd60cf824303d1) (ReplayFast.packedGroup 6 0x237c8dd871d0e8a467c8f4c8790ae224523dcc8df091621e448a91e911ee12a43dc88ab23d7046c8dc51e98916021c04584cd23761c6439384eaa3cf091417151e58a42478e3978748a3c31be41cf51df899a13aa8eec76f2039476e38487330a42176422451d98e1211228ebc5f90c5d475630a8488a3a7185415551bfa37e470a8e8c32d239f10cc22e51cd865a11828e5c70b089147263a28582a38f10cc22d51bd866614ca43cc7e5237a23dc0c08878a38b122c27f51c38b2e16028e0c48d201546fe39e86f4a37b46f424987b8a37b17fc043808b0c361dbc38c91bd0972237a8dec4cd11bd46ee26684b8a34f021c0458429234d46e6043808b231a401e21590070e3546de3b7861ea36b0c2c29051b38246117a8d8c5170a2a00da8d7c3f709d146b6246844906160f241fb84eea357022c0448580a1c7097c87151a98bc218ba8d3c4bb11bd46960bf80d2a347129c27f51a184ca17428cfc90f233624228cec08b010a46528cdc08b0112463a8ccc61b232f1dc43a4519587f60e728c9c71b23231dc430f518f8a0a160a8c6c42b0975462e03486e920c640cc337800d03a942fe04690bea1d343a429e518980b2029a8c3c38b071e0bec7d6518580b607028c1c6610dc53a6e06f80d701ba3a6a8c0c34722ff43b403e517d87de11cc7bc817f09b543d607890f4a2f7019c3b38fc5027945e62fc81c0a2ef19cc8bac6d305b145ce06c8397008e02628b8c041068e43b4855516f897e056c00e80a6a2db0134053516b820e423a8b4c58f078d459e06380c50b61459606d80472241458e174818ca2c313e43174559807e01f22aac5550ab217d28afc51d0be94576077902502ce015410b80a7025e456e26191598bf618ba8abc08d02dd4556262862ea2a7131c0544303860a0c0c2fa51518dd60cfa820c089046241028a7d03b03a9423610b908ca29b1d0438d84b4a2973f6c0e05149832242bc8a3d03b03a542c607990b0a28b00ec1cc9143a15645068458098a27f197489ec703080944ee02d8fcca27301bc0695137846619ba89ac5870c5d44ce0b98154a2630b8c897c27b059d44b62c48220a25708fc87b5129893a10cc80c512785e20cfa892c015068d448e1f985b29f7b09347de51218732026288fc4c308b544762a58350a23704dc7e186448b931724317416d81d205b41db80a6a2331bb433a86530dd601f488bc009067d44562fb862e8b6709342d95113888e047a888c2f906a1443e01381ba8433086431741c3833a070a87cc65700f943ce0288fb0a1a30a3415a50cb85e20d1a85bc2e7056942361dc80a8a0db0934171506b8e2e12d2830c16b0c5d417617f82fd0be9415602b8219077a02a27e9c04f1f611ade06c80450d6d3f2e0a187838c2a0aa2157c03302850a9e15385ed055d1dfe83083468d6f021435b41c580d207123bec0e121e5191e1ea86468ef708a4865463d80d618f23b9c0df08011dae11a90d08ed301ac835476787ae41723b1c08521191d7e2628fd28eab016c7e5418b81de062a3a9c07321f10d061e783408ea3021483641fb845e07ea03ec06500f901e6032807880ff019403f4155810e05520e9c06903a5055e0438156868701ac1a14097810a025a1c1c08b07050cfe035833e868f01ac1a3434580d60d120ebc06903ad076e03481da83ab01a40ea41d980d2076209ec067027904de03381368273019c09c413b80ce04ea09ac06702690e0604583808133021404c439b87f60e6a0fec08903f91d2e03790548e831dcc3b347358ee61d02366c7730d991cbe3b987348def1dfc37b44318ed610c2320c76b0c8119ee3b5867a8ddb1dec85b463b8ef618ea36bc77b0dd91b1e36b86c68d531b5c354472d8e5e1cb238fc72f0e3d1c3e397870e8df71cbc37d47458ebe1d2a3a1c75f0e851be63af86f88e6f1d7c39b46498f06192239ec7830e891c8e3c1873c8dab1b543aa47158daa1c52381c6d50e051b7e36a86de8e431c8c3a947138ea21c82382c7510e2518fe3be863e8db71df436d46978efa1a5a2efc7690bbd19263b185de88631c1421840178c92005a322c645002d190632080168c7f18fc00b463b8c76005a815c069205541de0389076a02f183480b4fed81223fb27f4c0911fd13f4602d8fd08153023405441e180e207821c4c09307110e36049838c83d301c40f441e580e207920f1c07103c5079e03881e6840b0244102445b8bf6116a0a3c06f028d029e04680a6814b023405240ab811a02aa0a2c06f0289050e03781428a6717e429944618bf6118222ec5fb08b911662fd845888bf17ec22f46278bee189a7bcc08f1ef1056e047815a9eeb01c47ba506f80de41ba34fc04d00de1a7a886c58f077d0d460398350a217114c09746d38e461b4a379c6d50de51a2e32f877b0d1544262b48270a20f040401b50f183623e320a0c071053e0502041c07101d6020c00f824b21e144160cb824b220701c4878502180e201448105101832e070287fc34d0909415e1f89056a1fb091c2da467187de157a05fc671017d43ee026806d0d3d3f560288fd4a1f303cc1f180d2a1ef03cc87ac3e501a541be8378140a137090484d50f38b72100a878c54d03c543be0449068a1db1b84329464780ca022c32390c8a1d71a3437150cb80ca432a874c7650e7d40ae117902aa1cf03cc87246ef8efa)) (q (ReplayFast.packedGroup 6 0x216c0388019004e3bf40e08e2d1e260bac0f88f3a9c5b07b40f782eb1e41230e42d8e4d07ee01cc03688110f2a0de42b985710ad60c2c40f8815102e0fec28187ff0a420c9c39c88050e1e046c227485d90b6030c0368e651eda4bbc0c6806d004a006442e880b0f2a4bc40958805023638b242ed00d00e201b4725806f1c6e006401385710382391c0f58e5505ca397414781b110b90746857865303a21bb242dd2e1201a216c306860b0c46230c77e8ef690b74034759885b0ad64bfc973517185e245c2980c1b110e14bfe30692f0a5fb21740e78906a5f707ac0f68e54a5f342b412b52f78f2a01c400c802703821ec40d88f129d6701cc03780250032230c24292f1085204ac719856b0ae24bda719c07100de01b497c8e33029e3aca97cc07100da05340a58e26a5ef1e543cf87b10f6e4bd613b81b10a06243c3049036918715c400c8027038201c4037806d0f52202c46181b11c76053477752f180e601bc219848490b715ac77b92f110b6123c979c8a9039e214a42dc85b039e23d2978c811091e2012977c0cf0c1a1382726ce4d25db033c26f52e98db60c62970c0c303194b7e42d88f5039e204277bc79525be1e7a726d2e125d23934037807309023bdc15988c5901621540e7856b11893bde03792e100e612044334e4d80de01cc240807100da3d347268ef7029a1ea2975c57103814ba69708f6d00de01cc24080711e92189c305860f25cf231442a81cf10153db606792e89dfb033c03792e71eda05349748efc9edb033c7b692e9a49a1382973c0cf00da4934972c4e11cb54b8e0ed868302794b8606784a509c218941b88f6a9ee716647b952df839e1eda96ec20704d54b6e3ec878e907f06c441f52d980e201b47248f3903e23c4278dc1ef03da3c6a96bc019004e070296acfb1003e078203dc6590dce01ec19f52058452071231ec63d03a9448613d82ca8d17036c0ba84b322421a2c90252d383224b4611b81d4a59f04ac09292cd898a116205ec347017a0752965c40121f343e438052c98aa648fa963c0c703194b1606380c50b694b0e1d692c185f60e22902c0f902ad1a4e3498155000a004490246938d261a44358866503f2001c04b52bf814a3e4405452bd8966055a902c22724094aee0b880fb02794ae603381790ce54ade17382c8a56b03940af80a4a56710e4958c3090be94abe00f8124a55b08bc0ed52ab82ee04f2954c4a109fe484c21052a78e8a1c72952c14305614a8e498811b149d1f6608d87d8a54301c40f1802d01a54a7e3b787330a414a76300861aa53710cc30a85f4a53312ac80c52978bb60a2a808c5050a41175e2eb87370a46174c2ed861d20220a2a2ebc6c30eea0a2c2eb861ca527133494985d90baa4a563a3857ca52713348d39288a52306c414586c30d8a1cdc38785230bb2112a947c5d9088a149a946c61508fd4a2e2cb91e58a0a47942be5289899a12d2943c5050e621cf42be52858b2a142c2be52838b1e028c10f528185da49fe12785bca4fb3cdc7a185791e9549ee2ca8f4aa4f31cbc3ad514f82260a2a780d14f00f93a36252924c9d133c0474683931d113c061ca83971e01472e18591caa4ef00b40f0527589464932939c70f089149c6046802b0036023c095816ea4df1c3c2ef526d898e0f12935c08d0036024401681c1044149a60468091043e086c2c69250a4cf129c22c52658e6e1b0a931c08d0122099492952618c5a087a87fc61121fd497e25e849b238d49762828522a4b70df42be525986fa12d23edc48f1ff51e4e3c9811b0fb5495e1be85828a87150c2fa5255a2f20882929c589043d494600d802d0381493e26684b6a28700ec8a1524d8c1a189a925c7410f0d4926121819f03c5491e11e923ea48b016405441a5834a069c2fa52438bea069c16752418112089c339523f832e078a91ec0ef05d609aa91dc3d924730bd429c8346a46f14e41a25235846a05ec3374f1f81ba037c78f5233829a04ea918c0e7041202a2917c6050c6948b62e782eb04d91e063c0876ca45714147c65229885612da913cf8b0c39484e0379212a44b14142935223872a0e4c73c5217a42e0af2910d1970afd487e2de921d8c9a1dd290bc60d242d486e740814d1cd1485e90b818ca433183490bc4a3242b0ad4313521380e61202908c0f101ca39fa907c3cf22fe0d12868c2e721a1483601d920b872a026236ac4b307011ace36a86b2a14f03e40a490a6a413016c09552078cbe025a902c09720fa07e2901c17101f60552900c23f04d547fe8458096a227012488951fd8122091406946798492078208fc447215619e408f43b9877202a42c48426a3f718fc32a505180ce4142853c17102aa429c09b51f980be14c40e051f780be00da8fac51923e7184c2fa51f184c6163c04d821ea3df041c0a251ed8afe47a616981f70591469e38f878b0e3a1d142cb857d0ba618ca139c21701ce02a2136c273018a09b28cfc1690c5d416616d891584f60b222d1c4d30b4618ca243c3f3090d24461c984e8921f140c29149098a7a23de391873091bf140c82c47e5897a18ba097c4bd08b104a6097801d02511ee63dc87e49157165c31a4879864e11823dcd1e91212467c47b84c10f72237c43c8915010e022c04485731222243c8e185050e921d34397871f0a42463418588ab234e11628cfc08b010e) (q (ReplayFast.packedGroup 6 0xf4c3be464781be191a3bdc0dd0ef5458e2f882caa28b03bc8b150a9808a026284fc0692619423611e92d49ea7165c9494f1982ea4af2755c5fb25350ee607483b89d330f7491b4e93847e435a748c4c122dd399607990a891e3036c8a248b3846207e23b4c2330ed11d9e03587668ec700ec3b14865897a499a423c1a126b5210602f933e904f0f3499c4813898e39923f8c241213d1fa6074908c8ea3035c3a847d18a8e4ca235ec49f25fd05b602a816c816b0ec410880b4873b16242c3839d018e22ca1cec587071502d64788f19015102b63e8808b010a21943f4884110263ab43f88847010a02240458e97104e02b400180b501661634107820b121a3a4c74c919b0362095c3a686b90d7a1bec32b8703073a01f42028e2109ce0ddc75547f19082204c042808b0b1216143f881bd1d251fc62c285890fe1204e3e8886510263a444234f5185f6117a748c5850fa221944098841104e0e4404280891d223d3e1c580d1040a00d41c64e91837a1fc47484f19803e008410280d107113946285858291cf14e431e48418fa2219447380e510812406043808b01121c5c39e919b0b06236c2ec84ba90831fa44808847104e0e440548055248a18b4043808b0b0a21048cd88330e9a1c7c25d918d0852117c4154901904e18b431480ad000602d4059808b010a02242c685890432085c108890d1ea63c647a7919b03621d3412b86fb0d721af41ce86570e0601f42028e5109ce0ddc7a848e78fa22194413839111ce031c1c548e7904e0e4440988b3a6c602a23f8c7f103622102409c7e9104e022c042858d0b1224348cd874d0df60e7c1ce831107ee22cc8ce890110261334473536380420e328cec62d234523c606280c7040a00d41c448658fa2132c409483b87e6091c06948138fd2021c0458813108e1614420919b0e9a1c7c25c88329027021c045858d0b1224348cd874d0e3e12e447347e99236162442247d587f613a23e8c7d50fa221f23eac7d10faa23f43e88827233a1bd438b87e3810e022c8dd88e28fab1f440c087e88fa3209c3168087011602143e8858d26c61d243a687710df61c7c8ce839f073a0c2c1fb87d50fc60c44409883b114a219422c84290976235a432c48b26e6402c482483b8c5a13fc0c0848b095a402c3f648138c5a21b48d188648fab4d8c3a6871f010e022c26587d5097221aa3eac4cb104e1f442c68087011602143a4874d0e8a1cbc37d871f0f1246741cf84b90b2e1f54478850526de204a3eac4cb0c663acc30388eb26e640340c087d48fa3022c04487d1104a470c3a686fb233a060441d53778ee218723f1c7e310e606044785375832e07829b9c4ad11e20c4425588a4904f4dcc2c6858b104d4dce9b988910b1e21029b9d3730b1e22548cd85050e921cbc9b78800a6e721148cd85050e921cbc9b787f0a6e309ec154536f8362148a9b6c4a90c4d0d4e1a98f9f251a42429b5c49d08b14da6045808926cf470c3a493658ee240729b1c08b0112470a9b0c23d03cd4d7e0fa890f0e661a929aec031003a07029adc29703c94d660cb81e4a43b170490e8620a6af037431e53558be60ab290bc2e7242d4d4e175932ea6a30bc41a1534f87da091c2d7463d918a18f2956c19525594d3602d812ca6970c449125349897a116a9a3c9d5133a0c444d55345921e148c2828c7aa2db0b3c1038fd8a03f11cc80f40e381c645b29a1c04f1f5d4d065018a0d0622281299fc2070a6206640df533d8bea417499dc51b006d403e2ff900ea6730bcc1c983809fd3067c7f4533787d6137a99ac10720594cce4f281b114194cc60b0815aa65f03bc0c2818d04d609c4996c4c125ed16b601082fb259d16ae2d580d10b594cae2cc86350f0e1b3439a82910bb614f2484c503121e166448453298bd2178c2f79015264f08f40f153258732011c06d83cf05e2449c37190630db61c0418c848f08014c8e04380fb02e240fa990c2f1079e4594331931fa0c60cfa94fc6010a064a7c30e527ba4f61872968c53925a1454e061801922a6029298ec5e50bc2122298dc15f014d476621591d8a01f403c31952058322481298cd03303a94c5e0dd8532a48307e43589240a62b17cc1585313875618ba988c179026d4c3e0c092daa21f0064887530d8112065431f468b80921a2a00bc703002d4c2e90e85ba9def0eec77b53098322074a983c5990a754c160ca81c4a09308bc824514983da45227becf7d20054c0e3c0901ca5ef1624317520583d64812979c0cd018609c2977c025003217ec09552e79cc60e5c71152e58c3649ee324876ca3071b9c8318fc30cde002c09b51818d861a9c0fa50af8bde17a42424fdd846a434a7b6c61125e13bf626191c69def0ef43174eb38bfe18ca732c58f01460f2272acfdd0c41216e42d92e0918b0054003918090b7216c31288c49c6f140c29048c59c6e231442d80cf019a01c425285730ae215ac3df87b71caa1eec2d7927a9cab23143ca80cf0032009c0f684e103823ca271bc85b094a033c03692e4918b2314037885b0c4a01c416d82a6918b216c2558e371caa231272ed2f310093956252885a9c6f216c3128e3700e201bc01280191dea05240958eca9c9b194c370833e9c6f01c40368e489c5b460c04c48c3838221762c6862e90b74b84806885b0ae215ac42e8ef725ed217646192e110ba) (ReplayFast.packedGroup 6 0x131c1bd9115030232ec64e8f53194d46b69f391ad138207dc1bd930d27de470c8c78c34a61b309460f850523861d24397936f156d46b64e084c703ee0dec88a8181235a4c349f791c327ba3452986cd012386165c817875906524f5440951ad898e44541bd91ad27de160c28291c31a3d46b6263911506f633d4680850523861d24397936f15f9430613b828a938343044e091ad181148761948812a35b43044e091ad0bfe193c4c551ada182308c4e0c1811382326465185ff099a26a424990749383028c0c089c1261a10aca0249c1814633f467485ff091a18743b791ad0d821c242ee89c102360a2c9c681ab0616088c409824f07ee4872986c9cb0bfe193a8dac02927d1430626390c1236a445465c51b5898e46d488a8c40a36b10ac263837b222a0604a0050c1898e445467f48af831607fc7e781f706f64f9c45783a321824c349ff8c050146131c0fb85050b061d243a687450e5e1c7c3c49409180610648da8812a813133494491bb1d66404c214815317fe1684169816f180e501e8908611212212229ffc5ff01460dec9f793e5231e4fc632784c727c6122c4e393eb883213fa9f1c42b27d5193e08d864ea61b0e8c2639115181a0dec9f7918f098e44541bd930d27c63422986c4cd27561c6439384eb091e275a860c1ff074643049f393ff180217fc26381f706f64fc420c881309fe0c2c245930ca7e307dc1bd8c1d183e123428293f08747430413283a3272600a41c753ff898e445447483a3184d22be0c581ff21824ffca0388af07463022a03c4c727c610ac26380a306f6500c2ff93e527d612444e55405891a46b431054038856131c88a837b2803344c26692890e321c9c275848f13c14ffe0ff90c111c20e8c61153fd857e3662983c76f235a40bc98353fba3864fe69fa93f78e7a1d5a9f7c42b0146131c1bd87490e9a1c2c38f918d02a605bc089844d0616204c1f093eea7eb165c94585bb06160fdc40953f3861640429e6c505091a4f329f8d1990b05430604983ed071e00a417d90c110254fbe1c7816f27db00cc010812aa7d7187c3b787090e32112c8c6811302a605ba9f4c0cf071d46b6263876f0eee1c2439691aca7cf131c8eb53e58856131c9d5871b0e321c2c39391aca7c710649cbc81306d613fa1d1c0a3098e024c13291a127260e8c9cb53d587ee16ea9dac4bf222949ee285860124f54eb6306847ea57b11348e0c70f0e71299e95384ba831707dc1bd92bd03164eb42fc8a671f0a4ed45294a678bf24f8c9ea93e51f0a470c3a4877114ce3d4c9bc856514e9299e8e08a66a7cb29b49cc8f8514ed4f5654593d51f0a29ea9f1ca8914de4de49f0c56515094f7e32893c0a77317bc2f4847ea6f318142d08e5127721d141699378a77310ac28586051ca21d243a687410e3e09d49dc918ca7bb4eac38e87451ca2159469253d78b32408a9e9c10702b54f2e2ee844aa75b062c95e8fcf06f607dc9d684bf1f1218bc2f093d727ba4f7c9e584bf27a54f7e2f08a65094211fa9eeca8d14aa07dc51d8a7f14de17fc282842b0b061d243a687410e3e09dc8c68a2702a64f6e16d9120a7b30fb42d853d794a63e245458a6d08564f5c805876f0e1241e422553d7891611fc53053d38916104c27f53ada7a64eb49dad3b514994eb69d68a7b26ce29e29d6d3ad27aa12349e5d3cb23854f567a98a70a75b4eb453f53d394a64f3e9e78a76a7a31dbc30e53cf94da4e6454553cd8b064f2e3a4877120154ace959838ea7930b4c9dcc1530595401e80393aa8317062c06393b88e8f4ebc6598c9b0c0a39442668746a78f054c169874104ea0b2a9e2d02f27871d642dd53c18c0a166431953bf8a0a4dba9dec1b1121d4eb628285830e9a4eb453753bb921e16f40f5853ca77317dc31784bf030d4ece9dc8cb6831717dc31784bf075e4ecc0c553b98b3232c20c5c38f004208042b881c10316088a9d9c38f00524ecc13190e4a76f3ec41bc53b3a766088a9daca4b1ea629529d9c38f0042080497553b18b2e168468653af8b2e168465953a7899a321a95ed3a725794d9628285830e924d9451e4ff58c3610ac7fa53ad8e3e4eae2159288a73310ac94485ff27314ea601b8283087617d29d3c0c7272a0612986c5ff26193fde215918d1fee11229c4c505271214829d2c5a11efd4bfe02f81c0a57b024c1c7802921c60e3c17d8309257a17e4299820d274a0e9497f53a58b920f2295ec201071e00840e0822307524af27facff525114e8e07090c6a7431334981539f8a0a43c29cec02103814e6e20c9186a7333fd430e51c9a3921c729cac1ff012609949c9838f0052008417d939504464e5c1d2826504024bfc0e05397a1820f229cac2652726024c04d80d2a727102c9c8c3ed0ba14e3e12291a4a71b1234227538b882a204a9c4d1e30b051e063c0861ea70f165c8075385833214ca9c1c413270312b427f537f865214ca9bec59720454dee3a293798f1218d29b9c33726c706e4299535b8b3248ba99fd3770e914ce62ff8f8ca65308ec138530da36e1c248178449260f17642c152ff8ba2091c2b085b4a5ab0cac1e452cb848e16c295ec5d12187091c861529b8e5a1d32949c0df25951a4e1158692a08305cc820526787da0e3a92ac62924a948de302930680f7037c03d523580d248d2907c0df241d45ee0bc917aa2df)))) (q (q (ReplayFast.packedGroup 6 0x5bc0a98ff706222d2a3a3ccf11a3a17fc32789d28bbf02943168589073a161c0c5838b07c213fc24580d1071a00d4102802100660dec2ef85050e8e06042b4942906224044a0387310e7a505a3a3d3f9025605bc0a98b331fee0c4459645df814a16242c28b8b16e217fc3278960831715cc052858906f61d1c1bd80a50b1216142c3838b07da0e3401a80d1040a18a40c58e5120b2177c2ff936508564fc42828b4716420c4413b8649251e1c1c226536596de12342ff8b45163e0c4413b861f251e1dbc384938c9ca300d41028309060e3f3c7288ac3a7ea0b8c16485ed083307842af418ba83a2e2a052c5730832062c56180a4a56b046c22540a5814a060450840a5941250440524ac38832062c56192b51516060462052b594120dec2ff864f256a12fc9b380a309fe122c9f152b594120e2c1f691a113152b0e53681811845062e20c818b1585471628b938495870dec3a3cb7516fe4e645ca418b88322b0c0c582650e8d2b0e1c583e107da4684561474786f610649e780a318461d1ca014ac386f6308c6169399188110662b98ac3083217e4480940f1f0a0e32480c5f9141218bc26084bf07160e3406883ed272200cc18482fb23424fe4103853288332b0c5048419120128261f094369203240405280d1018e4e448e29393140124067e7837b07160e3406880c707da4e4401a803305de0c241028901167e060450a49019412240482c90770302056c16782cd0bda0b4c2af93a49203240424584ff09824fe2504c26b030228228e2c18104d502968da8093071e461c01080e5257e4ad405285e7059e4e3c1654419958610641bd838b071a03441f083ed00660bbc8d09365184e10ac61b8bfd147a4f9426091c4a6cb4e5c480848b09fe13049fc81f726c9240621585ff201646443b7876d0e361c2448084b5231a112c26a811d022e0a1c0aa87650d221444282886f0c894e5ea04848b09fe13045184419897e10649cb93669ca30dec7288c27287630ba728c37b287e30742ff8b7d23ba142c2158719205e1d948c6942f1ca150fe9cc8b32a8774eac266871f0f1630f4915c5a10c0a18ca561c56f06f62b0c915943b1716177e5bc842b2866141438e871f0e8a463c0fb9059165609dc30385dea8770dec2ff941d28764fc4a1f52e584ee4b92a1fc505287b43c454d543b96de0dec24685ff0c3e1dbc81794130ad22dcaa1cc31123b550765b8939916f54fc621585050bfe4eac266871b0e3a1c7c3a087450f1609d48c791e920254f96188870da83a1c34224522b95860dec5998b3527322cfa7fad1311fe12b0e56182652722062c1c543a3a50607fc1d1418ba6ce062c9414ac395863fd4617837b26ce062c0518221035630dc613943927553fd67fa85ff06f64d9c0c580a3044206ac91585ff27e233927fac5ff06f64d9c0c580a304424f940d5922b183d2b0e1bd8ff5185e30dc61393ab0e361cbc5fe8ac326953fd62ff8ff5183a193c4c24ff58bfe12347fa9409983e1414a048bf2a8731c6c397922506164e2a4e0cb69094a2702a1bc419071550be0fb942ea86b503ca08838ea737054c1665393812612fc9cd862f01a24e4c2f382e91fe20b240ad8031040950ce5bc93ab170550c607280a4a7370e3c010939b030602929f5c4bf27d550be0a98275059d4fe60ad93f905994236076908ca85b423c2445405a80a1ce2947c3110a0a0a24947934b088640daa15c27b20b20b6c30782b31fd20aa2a14c5870b12280aa13c60f05660aa29c0c62d27015096391876ca847140c3008f8ca84309dc3048648a83f18441a6847ea83b1cdc808541b8c021872a0cc3f70b2617429d2d3a5141d4ac618392b0a82f504c5c85381883e4e02a0ac48d198d503e01a8021281d504606880c72821504e28585a10af950461359390a35346a42af540f86120bec98b540d80ae029a561c1b11585502e127821ca8130c44a03c5211f173e2c80554058e1e113a9c8c3e127214a3e30f876f0e661c249478448a8030f841c453ff83622b829fdc1b113d14fd613d91f4a6cb4d9451a53678ade062c9f39367075e087c110825f26ba4fd49fcc15b22614fd616482cd05024c1c0e0536783164f9c31785e7059e4d9c0c253ef82a612e29f4c42b24f54f9e132821d043e4e4c1d78219071e179c019815b059d4f761d7862e8f7315943dc53d58c22157a9e6c0931eee116422d82fb024200da9bcc38f07c20f227a8c093006e04947a851078126116422d82fb220d4d9e0ad80c7261b00cc1c75307803a056a8d9c4c3066a46ca8d6c7490e5e40427fec101024927063068fcf201a22be23f84810876423a3a3d3e51859062e0c581f706f622bc4e091ad0e8e3ff49b38c0a9ffb1d1c8d689c103ee4f9c1bd8ffd27de470c1bd918f0bfe193c4ea4ffd984a4fec60f4747a35a27047e781f706f606047fe930726ce32942b28746a60f028c26381f7260e4c347a991c327f2327a986c1f7195a32948c785ff0e8e13343a687450e3e1e2494491bb0c6e10a40a98c9105a6501c0b7530799364fec64a4ffd83020dec7fe930727de470c05193e526f21594686530786f64d9c051837b19d617fc24693070c3d3ff6051837b1ffa4fbc8c791c327ca341a7fed30d0bfe470c3a4902f0ee21d649fa8ffd19c94c3667993cd19d546b64e084c7235a4c3488a8c0ca61b) (ReplayFast.packedGroup 6 0x2e0459a8597236a2d1c1be8597106e17fc94c851116414a669ed905902a607dc7c787490e9a1dc438f861f1f06122c8ebc42908b146d62ff8fe707ee441e2dd93770eb53fc690f901c9ee710cc24f84588b4b16642dd45a3898a16162c291d686134cdc18480a506f63f3c2d185a5185e158c5b08f4f899a3d4c7288b8e8b4b168c18480a50b4a2de41bd901d0ede40bca09856516e516968da8fcf098a0dec2668f53172e17fc5ac85a5165239445c785131e9e0e3401a803300420c1c9e6848b0c3e423c3b8841d0bda12245b54f4f84ee162c1998533035640743b787710d82107414585f3271d2d667a98b3c8b473f3c18480a5166a16945908b810b462e0c6178b628b472dbc41b837b0a23165c303901d1efe1dbc3ba876d05aa0b5c817864d1ef6470c2be85bd0b76168c28880e12481169682c8f4f0666162c8da84c527b641640ac8b5901a2080c1c78021060e441c1b885a49383054c25d430986122dfc59d837b1ee627045ca4f7d8bf2162c7c84f7396b64e645ba4309814a0c247b98f7d0b222e5488a84c514213df61848f7d25322e527bec43316d13dce7b9833305f60e327b9cb7f1efa0e2c1f083ed16ea2e4c5a58b950ac60fec2668f73171930be2198c2e9efb130c7be845909562e527bec4c30b1617ec2f784350a660e3c06383e10792015c95f4309814a0c242fd8f7d0b2245545084f7da2522da2184cb7f014a2cec07e838b071a034401a8021060e0c2417d820520b24c5c316845909162d2c5ba8b93164e0fec30181af8c3e1ddc39684cd09d103f62c5915a814b024c05285fb236a06bc9f1838b07da0f8407e80a51efa16244808ff1274a4e1488a53a587160fb41f0890118813fc69f1838b07da0f847be890101fa3fc46165385898a28e27f8c0fd07160fb41f0890118460e2c1f683e112020e341838021006600d48da8fcf01fa02941bd85ff147213149e6848b0c3e1dc420e8c170bda09eca164f7d81fa3df42b98b949efb4f8c07e80a5270a2dfc508838d006a0e2c068820520b20bec1838093098a117c7f882d316ea259459384cd1efa3e5a9c2c0fd16754e062c39114a6cf13345b04ff5899a32f207ec57301f93d460d88a9a985f127c9d640fd814a17ec04991b501fa06be25e93cf07160e3406880350066008418382fb035e3fd47a840fd81fa4f8c1c583ed07c20dec9c0890126ce15a461753679202309a617cc2f26ce30f29c0d3e301fa02949c0838d060e0bec262845f07160344049837b1fe20b4c2b491c517213fc60ae8ff0a70303f450a52738c26146c2fa51b383622a92592c4cd199d2b0e26690748bbf3fa4164433589860cd220cc1b30bda157c20c8fe904920b3219ac09f066a0f222d2c4c3012646cc01b82fb0792058c22f41b3859e0b2c122820481fb46d40528ac3279e0e3401a803300420c1c07e81af897a06047a840fda79e0e3401a838b01a20f841f68901040a416417d8309060e0bbc01085df236a3f3c2fd837b270213149e6845f0c5e122c08980ad12024e1428289010bfe49cc30f90f10ede1db43b886c1205e1b248c7857d0b4a2c9413b8765051606bc0d981f90d5e1a74824829500ce03f43204b25964a2c7c59084190bda10729c2c5ff0c3e1dbc3b88b7116f640bc20e94130bda10645c25381a79e0e2c1f083ed12020e3401a80d1040a0c240198fcf0126056c7f893db059e0b4c2f6841907c20fb448093a4953f06c454f4ac3a7c60e3417d8307006a0e2c06880a50bf6024c56184bd27263fd622f815d0c5e16241028ff495874f8c1c68309060e008401a838b07da03448da8fcf014a0dec9c09385098a4f3424585ff24e646dc01a85fb205e463c0fb8ac3093a30529c0d3e3071a02942fd93e5098a4bdc9c08b36a7cb0dec5198a35146215842668e51146d4e162829384a7c702949e7c58722b54f2613d8eaaa72f43c4547519d883e46729cac6110be94e4e0638184a71f044c22f53858bfe43c44f451a18e921cd429e441d899a1c6c3c391bb07474f2480940a5814a10745ad80a5083a46841d18c08a7031614a0751a1814a10745ad80a5083a0e2c1f683e10b124684604441d8ae610728e2c5a1282640c4917441d8ade10725acd1c50409177e2c2838b071a0f841f691a1281d10762ef80a527020e8c5af85870746029420e83ed071e00d40198b5905ba091c16482cd0bce3e440ad4b59840a41649c7441d8b0e0e8c05291b51f9e024c1bd938507c210741d2838f0c5e0c242f385e101a60b741648fe916b14e162c383a3014a17441309385271f2c6c301861d0ede1ccc5ab93bf15294e167e7837b20b24f6c1028fe90062069c0ad8f910bc22d662af8b588747161c1d1939527cd0e8e132858707454e062ef80a51f9e0e2c1c680d107c20fb401a8309120208149c0890116bd4e061f083ed12024164068837b270210643088b50a70324045acd27316b124062c491a08bbf029448085df1802300c266837b0ac239446035367899a3942480c0a5120230342ff850521e22aca9b2c1b11b3149ce2ff933f2825489e1858ff7a44e4042480c0a51809177e2c289010bbd3946a09903124551d1e93987388bbf1614a1a439d83622a420c5c3111fed0296052818b270202942c3838b07c218b40c58589071a00842c28033073a0dec2ef8a1109fe122c3a38b750256)) (q (ReplayFast.packedGroup 6 0x502617b8b3ea703161c1e452e58b2e2d04818857ea4830bdc1848b8aa3db41fc20050c588562d2a835c30b07811b5e36b865ea06b46b4a1b4b61844e49025a5c60325c92d0e2c9857e965b0bdc5af4b1f892226c254dc5871f211f6ea0892248e2707dc2c146f1a0d61cc217bc30905ee2dec17b86f116fd135e05f871309ad1bc658f850505ee1f6ca1586f116de2c845aa860704ee10ac32487311535177e13d85df26e12c7e17b8b6295374dbc54d4a8f806247b24b2c09321891f6e17b8b348de317dc18484c50c5e44a4218c5730b210e060d88a9885ef2cb4a15830916860bdc5b88b87070215cc5c4438192c22c8c2668b4d16822d243c28709062644a45ab42f786122cb45a182f70ae650ac2fb85910c5e13140de8431099a0e045ad8b4b154225940d8848f281110c658f895d153210c45a942f7898e4e041c88309165a2d0ca1581bd05ee44a41c08b5b15422c9c4b2843184ee046c5b0438187021414252856b0b5640d4218896312ce24ec30281b1288110c62478f33023606c41428a99151e10ac3ed860724dd0e0654a8b5d163606c4a2142f7899a133c5ba8b77163e257454c85050b2e181c13b81b126de1cc439d873d0c921b1c2be82f705160e0408d811508621bc2796c49f238d2d86247929096870c245b28b2d061213745b0944516d251240529447099a2d0c1be81bd1e5947be8f7814500620a0c0d9544596d22d845969447098e4e04a225449a88a511e0d88a96a88b1334a158b6b163a510e30394418b2e18cc82f925c96e750dc8188638965b2cb42b98b3c965b2dcc596543f8baa12da8ccc4c51ee52cb65998b2d169a2cea5b9c309166e131c9c08b7316793f7e26685050b2e18e47ef863296e7131c598895516662cec2829129165e046ca1f87db162e1c1c13d871723322dcaa1fc42b087e13343038b410f0a1c643b2924f04ea054c5b94cc3899a330aa1dc4cd135d4dee9bd94378a0a15faa1ac39d24b9490e92181b2a85f142c3048595285b073c29e4b7396e606ca867c3eb09b5101e20390cea8534634a0ed2a70af9470622691c12021505e15a8e8ca81f06cc1678031281d504638b8730a81f00d421e81a4a8130c448449407a38214a2a01c483090a0fbc26f51e1a3c21c729fac05502554cfe300933f25094fc6078818ca74b0fac1c55399887217d28f3c3e1071547662cb8ff0a333054c9275039a0721b8a8c9d02f1ef6168a8c8c71b0e16422280dc05902dd3fb614d82c8971f0b3c8f382ca96e7007c0188fec861315c41844b418b2e181c31949118bfe406c5c9483387d60e22357c7750e8614f2189c11b0fb50c267be830916f22e0c1898b4e8aef123c4b44313972a15bc5c7430986123df42bb8b6f16a62dd48c88b1f04ee180c246861f0eda3dec3b7902f0e121b044178833168a2d042ec842d085e24449c6828b06261abc2d0859716e615845bb46af8afe18d411881930c821abc0fc519186122d4c2468b3316ea09ec82c81f70bfe464421485d923e62dcc2d091990afd46462ff848d0c3e1dbc5a0c7090896244608d895c8aef3df45a0857727e11ca632789548c7718ec36c831a8aef4e948c98577091a17fc8c8861f0e521dbc48891d8a3274f6c0a9919292231234266891127314fc62ff864f12bd2d065a093f106122d6c1be8f530ade2d725a0c30916814fc61848b54a7cf03e432245778856123458c8b4b04ee180c9cc84cd2322187c3c3876f0c6615dc3b2464582aa1a4432253e586fa4eaa9f1c16f01ca02a28c9c48d23254f362158f82a75b0fec88351938bfe464a8f9c5f90a2647ca9d2cb3516762cb4599939b86fa4e628c9d193249f10ac9274325864a14ca910d2210c390cde263858b0042027c19b8fe6a71f0a041645385899a3f8a995c60726554de613b860305213e7e8488f9e9fdb04ac7f64023811e008c95f4203804e06a410180d2a6ef023c01681b2a6d7142c2ca857ea62f0fec277530b8476039c13752bf85960b3404891b4a54b023c04882cca3db05640d951b585020a0c01b5157811e455a849c0d1018e09ba7f6c16f01ca06327f3d379078d3d3e1648fed0be92e4e2cb8eb286130cb41844b8f86fa3d4c5cb4309861213745acc433098a4daa5a6c37d1ea50c2619683088e574c2c80545a38a1616848f6922e86132d64262830916f23dcc5b0430996b246d418484c5099a168c5c9872b169a3d4c1be8b4f1ee62d0a5a6cb4d172e0df42b58f4e8e5713142c58fe7171e0fdc395864d2126441e2cb85baa12744545cb4b9396762e4c5ca942b222a2c9c2c5860716960fec2b592be9fbf1754169857f096e3f660fb939a971f13142c58fe7078e0fdc274848b08b211842f785f302c63f648de4b59861246d42d184c5171e2d645b08f9588664daa5acc5ff099a3f7c5ac90930b2e3d4c759837d0f0e1dc47ca8956a12713345a6837d1e9e144c95290931ecd2d66596837d16b13f7e2668b3b17262d2c1fd9107171a144c9528b2712ca124c7ef8f96a54b4f6c82c8613279205647f49298a20f17fc9524b8f861246d42d18fe707ee2e3c5ba8b770bfe165c8834b8f8bfe133498b861d0eda3dec9158eb30b2e15945c75317899a17fc5c98565257f2e34952c5991fc546d68da8b6ea5330b6c13d92a4a36b0cb45bf91b5098a2e0c7b98b62a36b0cb42d18309098a) (q (ReplayFast.packedGroup 6 0x19463288eb2951f0b74069495b898218ba48fcbff0922260248ecc87092226ba424c019005201b4039833b06f1069e17b8181034d1ef63de88aa834f2cec0d385050bfe50ca421d0f115c5069e0d38b3f04f61414548936f0e6215ac7bd873d105f168c59c4645991e12444db43859f76461c1c28fbe834f005c24582f710f2069c00b8591965e12444aa43a796a212444ad41a7834e2cfa15cc3a70c5d069e4178b30802f1eec0d38591002e0bdc26085f31086116422d861904f60ae41408123064e0a0c18f8fc107123d9432285b7083e3da40ae816721220f347878ea31df6480c06d83950d2a1c0c20146458bf613043224835a11e121200bc843034e17ec17b891d098218bc2c880171586467420f84e307de18843b78733154a212423040179086069c17b891d0b22247c17b85fb1536130431785b7151e18642728835057247bc5c7934908c23b748ce841f1df6057c21a901f065e03dc2718f6900ce3a8c1c68fc11ebe0f2c04280db00863d940c782f5002e1012561c5fb05ee497c219861524852a969f98b3a923f20d492f491d834e17ec17b84c10c8a210c0d382f710f3130419384132032118421a84c109fe059c7df83c09087069c25382f6907307dc4214591967e15cc2c88b3e906b05745c74591906a16442f6827b2429164641a81a710720bdc26091150b22183c2fd9409064e4e0c2098461203e2126842837890730bdc0d384c1222a20d42c88839171d1f6e3ed8f8290870dec2c1483d818a0b8a41cc15d10f120de282857c906b0bdc0d384a9167d1ca61be8c5c834f0bdc0c081a7165e2ccc2ff8728906308fc17147bda3d250da218c597243e402a0d3c1a70f7a0bdc0c082f704f617b42569214834f069c21846458b2218ba0d3c645034e1ef2101c7332785069e17b8181165e20bc59d82f724ea06f430684a30bee104c17b84c109fe05fc26c92b3034e057c1e0830b20221ce438790891665069e9bb82cb03660b3c14d81a7040520be90c82f68c8b1914218c4310f7b2cfc3ddc18105ed10c621882f68c8b0bdc3228181167d1e6e3038bce8e1b1bbc37f464585ee06045b482f70c8a2d44386860f08561304209938309962e3c271815302be0fac25b83c123961c6a386c2f70c8a2d4421585f7281e1304209938309c6057c1f5906b0e19191617b81811665144606384e2886313042189114883710ac6494409883610240694381898a116a184d2a71f050bde1c082f706122dea17bc30905ee0e04288830907020bdc9478b708a23124c4b04419892626ca17bc30907020bdc5c543818c8a2dfc322838105060a042f9879b098a1064245845b08b2048c41c883d23ad10663dd879b098a1414322838104f617cc41b883916422dbc41e86030c3e1dbc5b1902f0a222e049e78b4706fa504c2be8b7d0b26127420c845a8a2314145a59387096214423ddc2f70c8a2e0a3cdc79b165a1914552479b965a19141c0827b0a0a2d5459090c516dd19161c08283050217cc17b879b0c8a1314417848b08b61164091883109260c7c3dd87bd236920c648f891d23ad20be3cd882f0bfe2b0c5ba482f8f360bdc5ca46458f362cb4322848d16b519161c0827b165a1e6c2ff8b75108a210c5ad8b27085613345a5861f0a0e14243b7876d0e121c647bd90890896493c8098317022e05cc322479b87020a0c14085ed0be62124595882f098a20c4245849325e2116c22c81230f36475a418c5ff0c3e25742628831106a4cf2417c8490a0a20bc24685ff21e22a52417c849070209ec2f38275272e14142ff90f1169620bc54a842b16a62ddc79a8a9b168920be2ff861f0ede40bc8cd876d1ef61dd432687190b2e4e1c7ef937d1fe216ec26784d1105e0b547a7533d893a4cf29cbc5050bfe4e5aa19d0f115214cf622d84590246475e18f80369657212428285ff21e22a5a426c57d254e12e2424d433165a1314282838104f60bdc595884916f22134266860722522d3c1be8e51252a2e442c99241083309ec14182810be2048c01b834f02ba10621c0c38116fe4cf428291d6a67b0e0417b8b82a67718442fa85198a324cea8ebc3810bfe50f2552cb550922257a4b1c30b23ad1e66191845e87032a941c0848d0926122ca208a8f26ee1e644ac85fb098a10cc8e3845902460c2c94f89630c224cf2a20c49312b5504621583a38ede1db438c8f7b074612daa04c45b24870574921438187022a94947c5ff158525763bb872d23bd1e062ff878087032a941c0849312b90e065ba8aa50a0a0e047c5cf8b0a4547261158f4f81c240a279ac61f0ede1c24188928f089d2e5e5ba85ff0a0a43c454c4aa585ee0c2459685fb282250cc219940923920b6c82c8615037a06947a7820501a2137c2668b95154a06c479a85a10b2e2e442b48b96a39317ec21984cd2882054c2668b951656141430391c903ee0b2416986370f0a1c648dd837d22522d3a8e4c4cd25ca2e5c9e78b4f06fa47248dd544185960b3c92182d303ee17f430886370f0a40bc5ca8b910b4250daa19c2f716d9504617b8b78a48312748e34b2da4820bdc5c182f7165a50245ca85052822179c13d8b2b16f210aca15871b0e921e1ca198fdf06fa2e5c54d8b4ea8230bdc5bc842b099a50440a9924f0e361c2c1898968a85709dc3038740a8234f6c1658b2b05a609dc303924b2005) (ReplayFast.packedGroup 6 0xac2426c84d06fa3e3c2ec8a66909b0df44265477869a4f52a16c609285948862858595244151d60fb940aa8e7093c47a51558bf64552a38c307071d2b0e5618036a8df17ec1568f351d56050a8edd1db236d51b610082ce8667130c19984589dbb0fcc76e4f57879e0f4c7ab5447a88e07c4a254eb3899a3acaa35c4c102b54e1e26293868de310ac28283110a420df43785469a4be12f424d946780ba1162a32c5970afd518e301861ca8a70fcca2954618d3a1ae412a545f898a117aa2ec5990c0a3f8a77dc091048e3bea5b7c5eb16dd239e1ee88e6a8b7035c03e543f899a3dec38b943f0c6551662618460a8af0f740c882f125655156178819507ba4aca93bd27701a5511e01f9446a8a709342d854518062049207dc0fb026d46160ce9184a89f12f48ac544d833e440aa25d0ad04a951262a385f4a88f07c403c544585ea0f541a35443807642aa754c3d307ba3aa2814c089044e40a2a1ec6df0cd150ee0cf824303c150ce11e8270a81f041c0a14fcd809e3f32a04c04f02554fce075818ca7af0fa41808350a78b003c00a81c4a7871f449238532a7770bec41953ab80ce01a414a53a78b1208722cec59d099e18ca9ccc0ff0289492e12581e69707037497c807c96bf0f3420149578236255a4afd24b0c6d25669cc895f091a25622bbcb5f0aee2e0a9ccc49309222d52940c5970406497282fc599121e417c39982d30eb24a0293cc5bb24f2148247fcf7f11fe3fc29cbc5971fee20dc1c985ba91ff0b4c47f538d89860f229c3cf7708b147261e8817b23914e0e3a18788a6af05ec16a92dea5e3164c48052e18876121282fd35b20be243a727c5970bfe142c80e8f7f0ca21dbc3ba817b205e1d0c326853b00d6393a96fc0e107a240a247ac5050e6e1d1447a85228b0f10542c390e32506204c051832b0446066401b50b5a78a15f283ac05f2189403e11493569e9b1ccc384852905121132782d0f507c611fa773c1ff05ed3b3e0b1815a92bb019485a4913a02a0792472c179203d23861ed912691bb0f3c89348d18122090c06948cd87aa231e17a833e823f00f408f48b982f204f242ac2f1088e0c62416c0dd00f91e0626584ea89d321543c0848b10ce2044805876d0eee3dec396882d1172403c274859307ee24044668b93118d215646888b910b51e0606784e100c6204445c885b11a21e0446e885511c2239246ec07100de1e04169827b05611e06470878091b30f740c892b280c7018c46e881111b217f483a406380c62364470881091cb01c40378f4d051e3c12470c4930f51237603188b99172204246cc0631022236442d88b9899a22e246cc06311a122a614682ba80c7018c234c0cf093a11a229bc48d20e9018e067806308d3137c90940638c22185430685fd08d2018c489886104ee204445a807300e2009400c87c3025623a408d84cd062610ac7678ee70a6e1c1a445c4cd2821018e2fe848b1022187c30888a900c623744ae85fd0916187c3b787090bc2228447287ab02364e342b78a9b11b20c4444548dd8186061a454c8a90f6e193c46e4063902217f4245861f0eda3dec3ba864d0e861dbc817806327ae4f040bd84cd1c9e23828fdc49d25e1240e038806f0be217a415648bda3f601f2408c8bd102123be2529212917b22f4477857312054a16399902f121e23d6942943691df22f42b788f511dd4a160d581f7043923d694288f50a06180487852858ad222f645e80cf019a16c247fc24f05d922f697088ff117a240c942857111dd4a162b588f50c0a166447d935b05a64a1496f937783622422942c07100de0acc15348fb8a061e143c387890e661cd432693ba917b23fc45e88f50c0218743b68f7b0eea19343a1876f205e4f049ad817b00c623ec727c5990c024a14285857f0b4a3fc41eb853d032a4dda45ec8ff00e601c472793d511794dde0708b609c9f17fc038856511de01b42808f8d11f6165c7f881f103d6393a8c3c6130abd28261c585871412461a9b9c55b191d4cf625f938292131814484407b879e01ea552c0a315494bb62c79372a37b162c8de50a981b242a28c1c0ff028516b618385ac83a301a40e8504f80ce413a1e1c06723050f061e1862d07814ace29c877f25a14a9e131825d01a54a3e39985289df703c48384edd8482435a72ccedd1cb2052477d5003899a400a946c08d01260f1a921c5eb0bda0442011c08f0122032489880228d27036434952198856113290ac10502dd33165928cc4a40700dc0ac92bea3df18549cc5191a3224eaa623c493188d475e0478091059d431604990c484d70304064826aa3970344063826a8e5333143948ce0a33b1c5c8dd50c585f600da835cadb039e328280fc0f7026d404e13282229fbf4f6c15d4fcb8af207f27e0c30707113da60a182ac9ecb4bb49094f5f849a16d27a7cfcb054d3c6e3098e530be938f601e90aa965b2cb471e8f1b1e213cd61568f0f821617d2729c27d1ca53a8e14c85f496ff11942fa4b2d96fe2cb2729c27f006d323e12581e297ff4e9c6444b81974e16845d24b7f83e207ac724491f923e306a5bec4c51eee00dc090845a96ef028c9364b75a51a18545b7c5f305512da6a1d89b096a313345734b2d9e723c6c7294b2b80ba04aa593c4c122292b0e08181050be91e6e2ff879a954b131c8b44a91857e0aa229bc5370c91))))) (q (q (q (ReplayFast.packedGroup 6 0x528a833c0df0bee17ec8a187510cd20afc9049066a963037c2fc85f70bf6017c19d839122861d4433482bf1656419ea5787030292100c6be83cb2271378e4038b5f040e49540da85f90bf609948338de300be0cec1c884151aba52ae06b91429bc7201c6f185cf1ab9378e13281b516be419c06b8de32285419e2fb85fb057e4824a578de5029e419c6f34de3900e09946f1948f8bee0afc6aa4de38722201c5af820724aa17dc132948f1bc60e5ca51c2bf1bbd378e2fb82bf1bc5523e2fb9401057e37929fec0550259363602c85f90bf6363289ec3930cce15e470cc6ff0dde0e0a6c6c2fb291d2d7e1328696900f099410986978bee4ff2333c39316bd06d62fb8265057e06d4a51801d004a00ac13390e30cce037c06b8de51aaa102c0b380a68ccf009401590e3036a528c2fc935d1b3200fc1338265079616dc8ae818d1aaa139420880971bca44f433441b5804a00ac133825f01a6199c34b94a304ca17dc15f85f926ba3664a558de70b9e379406f81b48ccf041c012802b21c60f2c13285f7057e3644a5185cf1bca037c03280f50c56099c12f86668d2f528c13285f7057e52bc2e78de501be019407a802b0c56099c12f81491afa041c89c8d910796199e0c2816f0412370c898830da08237720dad4a3007e0f2c07a8033003a00c42fc85fb04be093c2db83612156194c32a865d0cfa4114381840307220cec2e3856903c606d46c68d831af214e433341b5836a36cc98883931b7a0fac6db41b58d2e00fc03285fb03da06440da8e191bea0c4418688070c7d386698892d11bfe38641c983eb1c1952be2fb82bf1ad152aea51826704be09942c485cf091603d4019801d004a00ac315818d09fe435c1f594aaa95b037c20290bd215552ae2fc85f70bf60afc0c28de51ad22ddc06f814f023e0cec6ef54a3803a099c13294a2a953380ca53c17d1ad952962fb82b71a71528e7d8949ca94341fc201549fa492491c110549d8bee0afc69c43a987520e1a92ac03500424952a4dd0510786520e009833ea8fb24cc08d8a50a83b0eac9dd526b81fe04aa460c58924d5227e44f848d11814fbe1968f94a39b12f425391cca25b0234048912ca7a3129c9a444b586fa507425a528b8be6475a929c58f1f2144be046809124a543ae048808f225d1d9e3b390eb1e3146068c0828aa22b162488a43c587920f14185837b25154d8e2c6833926c54d9611080e7014d4ade2fc885c888717e422151579b9e0d5c6e84fdf86224042333c6671b06360406f91709ea3179c8eb4a4985ce41b244dc0df01ba3752333cd870b9e35ea0ebc19103da075a2c3cf5116f5110e10981bc82fb122c221817d0922226c249814f22ae18a42c390fb20f603ac33389a71fbe2924954818501a24adc9538222a56f17e49994fdfa1f617dc0c092b7057e35541ba83651fb337949928de0934f17e42fd8c9f03622b6a333c0eb28fa3f622c3c48b088605f42488493029e17842fb85fb0bca34e415f85870cce060464489a706f23e7423f49a78bf617e464f8adb03620d34a118ca08ccf110c0a7814b1a5a199c69c45878bee110c0a78d39057e0bac0a58d2d02fa124424985870ccf17dc15f93d31fbd161e2fc85fb0302327c56d81b1290505f60a785f90bee17ec9e893650236269c5728caf036204649f7817d0cce161c1758fd91a7a520e69881bd00be070401a819925060cea7eccfb120f6014c6ce4667861617ec2fb85f9195e2b940d8947d1a7234c417382eb1a76199c0af90971a5e3f6469a46679a6e08ac2fc85fb0bee32bc57281b11a6206f431586291a52087c06c8199012e070433380210d7632e47f38c9d04b22d34628547da1f641ec6a7837506ca368c9928d9ea7df17dc15f93f31a714d962fc85f70bf6060495b82bf088e34e45728caf20f64d929e8c11b29054ade2fb8181057e161a4d3c5f70bf6046c65345879bbe0dbc69c44438bee110c4dd85f70bf626b449c844722ae122c089947d0b0e278c4d385769dcf0fec1d049a78bee17e44eb89cf12a206c429487390e5a1cc438b87c30c56178431485e5134e11fc26584ed07ee0fec4cf80a316ee05bc1bd93ef1389161e2fb848b22ae17ec4d68447127251f42fc89d712a206c43e185e10bca269c23f8ee7057e4b1c2c34ee79dce0f941f9890105ed3b9e0be85e70b0e034c77392b6934f179c2fb834b29120afc95b817d1dce034a2c3c5f90bf6377c6cc81bd26ba017c0e080350b0e0cea221c48b0bc217ec2f2949b088625044d081b127a226aca1189a7069a11fc26585fb122226a29e8c5fb128206c42b49423134d110e223844327a2526e24585f90bce17ec4d989a5088612344e3901d2936132c1d189bca93718ac2f085e508fe0d7427f53d18bfe3d349e85485a1da2332a3ec5f70302263a44dc5fb28fa226a81bd0370a414aa631592a901a529262fd892b290a124452453198dd206441149318a93308dc1148ddaa92f0644a4ac22903a9524e04d8222a9231b8436c4fa7879e3e9c466548f875a0ceaa46c3b5231138b606d88cd072a38b2a45c177203d52261ab8ddea90f037c81e54858bee2992954c4d92551520e2fb85fb14ad520608d8a56a2af044c31585fb22ad51fe2468491139951f62f085e500de01cc242547b892226caa3cc11b13b9455e8ab879290ab012442a4a678c26) (ReplayFast.packedGroup 6 0x39c42bc836106ca0d5c7408e1b1cf2488c27382f31c321dcaa8cc3ef1d060f2c1b0836506ae3a0470d8e792446139c17980410ee64a4c37f81ed0dde39b41c181992a2f15e4738475387a60f741ec8e7f1cf639f40498752aa2b0f4c11c866eaa2701a473880890ca61bb473a94839cee05dc734876905320b22732c23b1cc951560f7882ca6a709042e394c8a45b528c20050b9aa120fdc73e8f1d079a1002838c2e505c53ea6120907083f73ea473781fb297639ca7d4c04105e20f7429a83470dd61974831806b09163ea473980dd03e242ac736921b208e0a7c73b943b0ed253647384fa99a9608f49a941fb8106386c0798d4b1cde07ec0f68e751cda48b41758215842a3e8c0c641fb8b9e39bc29a8e751f5208ec73881fb28aa15e47d9ce791f3239f23bfc77f02f639dc7d9823f1a964cba3bfd50907ba01ac1198089017e1bb433a8fc30ca61baca8990b90a7239bc92393611cda0a3401f807d0efe39a4a4188b8a173022411983dd00d6542485c551380d6542433a86eb0a6a0d127e5c2331f95121e29a84871cde08f49b0827104de527c2c68575056639d2243c5350a72121c7425511a49239ba1e1c3c3067d543e81992acaa1b40f473c550ba07a541aa84c0df29fd541e1ab8e78aa0b010473c550386ba39ea732c2071cc9540606e94ff8106386aa7ed4bd1ced53ee2a981e2a9f30f444ae54f787b60d12a7ac6311d0953ce1ee8e84a9e33f1409d54efa6a239e2a76c35b1cfd16be2a685aea9d750ec0448e70a9d3081c13754e7851a0782a69c0df12b941be1f883508fe303bc739477f847a491c0f394d31cd9152617a834681070d9473d877f1d0a1fc404183cf296d020e1b78e79010639bc3bf8e85289a449c2a486e91cd240cc837828d29ce06440e981eb0fe339d43f88e72a9cf41ec73654e58a6a090c738806729b2418c2a983451cf5538e1258e8501a218c4a60c4e31d0500460bb8067051e4b8c33790690d3a00440ed52e3801600349714fc98b7203841128249048a39bc73894b5297639b48248fc929814aee112823d047e39bc73b8195051e076c34192baa74716e49d154e19cd20a9473b4f0f82123c3a81dd03b00f9436686c84e0a9bf423c7345447844e511aa66c17902ea5332a6ec47b1d05536e1ae8e7ea9b30224118866ea9af40ec0ec50e7845208bc73990e71ce153561e783cd07a639ec73e8e850a964f5aa69c1ed1cea0a7c73751f7a0ba47daa68c1771cea0a7c734544d844a089c114822d1ce239bca268e84a99f07ac0c8822901c20fcc1f68e831cfa022c1e7806b119a1ba483190330cde074c0bc8175051a5336734916b1cd5532e73981f101c208b42dc8256a64700fca614fb385ca39d22a4c0831cde08a4035836f1cf20bc483d8fb31cda00e41ba819103d639fc1e780e111ba4c8c37186e91cd61ab481981d3051e39dc2a494c5858a39c2041c77f01063a12754c01f1f651dfe2c9877f1cd253147548e72a98b0dbc73c83dd224e1ba481980eb1faa3ec4736801f298a08f40f1856929933ea473a54c59a9639bc11b85390322076c73a828f05d639dc11f932e9d5303ac7d8836f1cf20f7401083771d020dd48938e7f20c616e40708701080610141c88f1d09ce3aa23bfd4b71d0a03ac6a594c51ce63ecc00d877f01a24cbca63c2eb1ce91dfe03690dd21ca39bc3bf8e70a98b3a141ee836f1cf20bc419f90630e020fdc1bb85b901c21df474084051e3a139427393371d05530e06f807ca98307ac12b54bf853e39d2359c3dd068907f611981fd0d6616a2a38c3eb28e152f614d8e74a60b022498254bb83d607bc7368e1b297352d4a5bc3751cfd52d6a58907b1c3552ce29c83dd20c61a74968c347002a4b42a58c0e1046e07bc4735335a66a39d2780c003001a3c02a57d0d11ce9528e1c88386a1a739a490d90d2a6e7352c31752178ed239d284fc1f11cd93aa64198e828ed3423c08381471cd605cc73b82e7107a485a03ac3dd0a720654044823700d24acc1a381ef0dc61ba48318e7320661da414680751d5219ba03ac075213e03d48474ea9a2d639ac0b981471cee03bc90b477f86de39e41b283751cf63aa429c82f10efe1da4146906ea4ab14e417883dd068d15260c981f88a8715242a1492f925224bc2468938a26312442498c9e88db50fc383446388da118c2fa501588e611e480a50f98ab6492a2bbc9590aed3b8e9118ee29e3b3c7477483971cfd3c761cc83931cf93c5e689848f19713c5678e8f1504563c5a78ec22704623c72186c0df21f2199a0dac265061a52742fb8265057e06d41bb8de6836b06d4880c17d1ad1201e6d2817d1ac506d60da8806a14f34f46c68d4096bf0fc45af4dc38bf244025afd3730ab600d41a848078bf65022186c5f704ca0afc5af8209011a201c0da85fb04ce097c13293f5295e0c346be8dc30312057c8538d909b8716dc6e1841f09ca052401f8de5295a435c1e780731bc1370e2728149007e16dc1e58411295a3792186cdc3011a019489c83cb258e0614208815f1bca364489880df01f20c325afcb5f01be1624403803f0bee099415f948f012e198c32b807d03da36bc833c569293d2d7e2fb8265057e173c6f24807900e09945af948e9bc7017c19d4b5f9bc6201c5af820724aa17e492881b504ce097c13285b72962419c1cc91438bee)) (q (ReplayFast.packedGroup 6 0x42c73d8069004a00ac01883cb07ba0f6c7428e83049607a4069827f0cdb044421d85108a9300c42a48249297a07822a4c06902a6490c01885492a12540473f8e7320ee08f4858827f2105152629a8e770a9a3a142a4810b1cf60f740348e69010e05c4059806722ed19ae0348e69010e05c407a80b300ce19b434691328a93042c73d8e8507ba01a47348171010e019c059803300620a341688e732a02078433a80d10dd60e3c2a48e7c82730f8c73f410b86ca386c09c8535021601a473480b3004a00ac8218e6f051e39dc33580af02f205c40998e831cd60fbc1628e931ce239cc0ca81ef03aa411432980808cd701a4734810b208639bc73a828f1cee0d9470d8fd7027214d414680b321a219ac8388e728cd70d9470d8fd7027214d4059950103de3c0433550d1847e09147398e712a0207bc98250438aa604e27ebc13906ba39fc78cc3d30d2b152c742468380d239a4012802b225603cc73b90dd051e39ba2abc5b70b72448c7424555808254241868403294639f209cc10b051a01a47348e75027239bc14790d11ced04e601881e4821701a473480b301ea042c1e583ef07d20f8c7418e7d1cfe05e4045950920d1042e03481391f8619641b28e1b0aaa39bc0858e730aae150ea80950a821700c4085823d0a8515561b28e1b02723f0c32c8685206602cc2a785551ce602c4085455580d20d841ab921b2a1907660ec807c8a9f07bca2a81d9800e074a09cc0691cd21a5473b8683015e02ec0bc817102163a0c7358e73010604340878e1b0a9e39bc0f7813903b2536a09cc0691cd203d4233921b027107660858e73016600cc6a583510a6a15540ec8e850d4616e438190d88a9f09242a7468380d239a407a86828d2b01a473480f502ee1a0e09a80831c36155e1b0921a821701a47348067016603d42ab823f047639dc73881770112042c34a866e8abb1a0c9564557804a00ac86b454f8056009406980691cd200c46a5817902e23a0c735917d021a155c0f145438ea63a142ad81e285a308f401894e682171a0409e40b7a0d20a340f24069816603d401981071cd6021c05b854f05a23a14120824b1ce639bca8080690216150c73d90e71d06499c73e8f1907ae410a2a1c01d016e03141688e85049639bc1208e7301663ec470d80692a02153c0838e6b010e150c32a866d07aa0f3c73e8e7f28aa3e64a824543816e0b44742824d048e39dc738824b1cde065435688b282170b44742810b0212352c2a142d1816e15747398107047e08ec08482d08d2b5424a6d455d8aba39bc01881090216352c73a829f03ca1544a24455d8aba07bca5d8fd71c351576a80854f020e39ac043855d1d060f7c34a8e1b0ed23f5e1b28e7a8ed3540429c9205297239b234ac54f00d2041c7358087016619bc831867320661a5473d853925a11a562a781071cd6021c059895d0082541a2aec55d2a0253fc2a78069020e39ac04380b30cde02dc06880330d2a52cc73d469588f60d4429a866a8a9f02dc06880c5020e39ac0858109016600cc012802b015e05d40b98e831cee3ef40418e9304923a1470d8e731cde07bc2a788e71cf5153e6a5847b0a9e0d4205bc0b71cfa1da498643d98106239c70d40b7a2da3a141ec802b004a1da406980d5016e39bc03481071cd6021c08480b301ea1a5473d94b71fae4c4c74154b7a2da3a141ec802b004a1da406980d5016e39bc0838e6b016603d4a5b94c08d2b45b474280b71cde14e434a802b004a1da406980d5016e39bc05983d5010618f470d54b780d2021c9894695805600943b480d30d2a39dc05b8e6f296e39ec1b28e1b03de39d4739829d05ca20f2a5bc02b004a1da434a8e77016e39bc8b68e8529763a4c739516d8ed2042c0848d4b0a8616d23b4c107021245b43b482cea62705d405f86911e3148e61f58e7ca2db1a5473b95091cfe45b470d80dd1ce610348a2516daa1252da3b4c6951cee45b473a829d0ed145b61e580b71cde01a40838e6b010e02cc6a580bf0cde1a44831916d1d0a48e41f48e7b0a7254641788e79006600c4102838d0b1e4c4aa8cc3cb068d48e60838e6b010e02cc1e580b71cde01a405f869122da3a14337906301ea39f478c8e8307de48e473d516d81ea0fcc1f6916d1d0553f61ea838f1cf945b678c8e7ca207499c73e50e788f641ba871c3d107b6536c73d46f3804a00ac06a950901a60f9c73f4695820e0b4c08482ca8abb0f741ec8e7b1f9e39f205bd4bf016d155e2ab855d0be91a3e01881e2816f00c40f040b38166089401881e1016602dc742823929f902de05982250062440a059c225004a00ac0188e6f046e08a41178e851ce639c4059820521c616c2059ce6f046e3a141f68e7d07e239ec17a83f31d0600948738e7f045e39c41148e73046a39dc05b80b301ea00cc00e802b236a0b1473584b31e321a3c34a86f3104e39e48b68e6d0322190401f836f1c35439e11b8e8507ce439a99ac17b0ed20a7473b522d89ce0f44a848703245942e670d84e707a254241ab8e79207a197438194a30ee5118e0bc817502f639a473593351ced068e03284e707a2542437686fd0ee6528c85c41a1aa32352c80a8e830342068c2318e8109ce3a140cf8e7106ae39e47e78e1987a60fdc73e8f1d217215e41798e18aa3300d41a893d720de0f2c1f78e7d1d0a3a0ca8c8e6f033e) (q (ReplayFast.packedGroup 6 0x1a0ea6e8e68860300dc17c83011cf2199c73e466b8022050a2d9c3cf2195076673d8e6f03b239b4a678e85296253fa0ecc22900d654241e594b51d0a0fb41f98e7d1d06022c17a81d9263e19ba0ecc01102f239a40418e1b119a1ba437590330cba0eac0ec455d9d0a0fcc741818f00d654241e5819f1ce22d842a1d4cd02f205eca70435186a20fc40d0c1a129f504ee1f7813b047a0d4607792a082770d841f78d4b1ce615741a8847b202a39a490d85430ca619f409d45afaa120924121824b1cee39c474281770112545209dc1e503c60a34124813b02ee39da2aed509006a0bbc17c83011cf239f41e69249191e39c474285b92279152601f80d500fa07c43f843e78916004490d902d1ce90f660f782292a02004432b869d0102153c90d83ab851a423a168c1ef0452540403285351e023c6437641db9cf201040f78557061a39f409ec65d0e06194c33e848b03de08a4a8093d706ae39e49168e8308f639a40858e770aae04f4a579232827b02ec2aa410b9cd205dc86940f387ba08b4a8080f31ce202240858e6f2976239a085d04726b239dc14f8e69243605dca4d40f3845a54040799249297639ba079c8e72a2102de0a1908f08ca11c475140b3a6a639cc1f3808301e2386c05981ef1cde092c2a692a0816754042e283e7016603cc7388653016e39bc12585ae81e7020c70d807d00820d9c73c40b780224114824902b0a6a0a348478e69051e16cc73b40b38106386c07885c507ce02441238efb227201cc73d83712436020487688cd1cfa4d3c29a8f9929dd01a60798fa8802300cc0858e7b00220f2ca7e401183b604f40088e850d1e0b447418549016e39bc0858e7b00d239a403380b3004a00ac0418edd1c3639cc88c83ab0dd21bac819865d0a9e04cc04043ab821639ec05b8e6f005600940088e8505a23a0c76e8e7303b6020c70d900f0a6a01a473480b300ce04f42a4868f223205dc73b91230b860fcc01988cd067e39f417883891cf20eac9b941db80223a1405b8e6f05a23a0c012802b01063b7470d81ef1ce500461ec813d05a23a0c01281db1ce601a473480b71cde1524059810b1cf614e40088e770056020c86b82e901de386c1f591cb04e23a640f68e7d0b6e1ba47368721040e545c2d443d9827a0b44741810b1cf602dc737854901660f620edc10b1cf602dc73782d11d0604f4012802b010643d470d94b11cfd04f605b8e6f021639ec0348e69016604f40ed8e850a72004473b823f048a39cc73894bb1f92412473f86a30dd648ec92a8fb2827b034405b8e6f05a23a0c0858e7b00d239a407a80af2a12540473f8e730d06090411d813d1d0a39c434285392a1d076e05b8e6f00d239a405980f5049a091c73b8e7102ee0a3c87740b783b602dc11e8e732a0201a473482491cee05dca7240b783b6090c7388089016608f4739950100d239a41248e7702ee03d401880b683b7076c735810f00660074012802b0062352c0f081e30a8e3c6a2a4c02500560354a8480d307ca39fa168c0310aba39bc168824929ce157473782d1049201a4734817903b639ac05980f50a9241a404494c48a9300c42a442d18aba39bc0188e7705a219aca808e73047a15262a4853503c519ae73b80f500d239a41688179016641a434794f485a3157473782d11ce6540414680691cd205e401881e529ca07822aec0691cd2157414787671ced15763358e73021639ec3798e850a7215740348e6902f202cc07a854925c641a23b3c66b1ce6042c73d86f31d0a14e42ae828d20e239d22aec0691cd203d411d823f1ce239dc147855d11711bce3358e7300d239a40bc81db1cd602cc07a82410de61a3c834828f1cee0ba4077815903091a3e019868e8cd753fca8080691cd205e40858e7b016600cc0f781e90a723a14335868f8116440a335c0691cd202cc0bc8e7501ea4144834921b051a0a3c73b82e7216507a68c593c5068d076e0858e7b00d239a403380b3010e05c40ed8e730cd6540429a81e921763a0a336c3cf242107a601581db1ce607a401295010d1e034c0348153006600748da866c83b7076c74280250056090437990d70d1f076c74280691cd205c4043810b1cf6019c05983cb07da19d473e86eb118d19ae0ed8e8500d239a40b88087021639ec03380b31ce6540434786750dd619ac1f688c71cf919ae0ed8e851ce607a401580250cd51a3e73981e903b63a14012802b079619ae96280d283d354040ed8e85021639ec01980d1049a39dca7e866a83b707a473780691cd205c4043810b1cf602cc29c83dd0d1e1d9c73995010ed2076c70d828f21a239da3b3c68f021639ec0f48e6f0a7201a4734823b257639c2347c10b1cf607a4737853901ea0094015868f01aa54240698e7f07ca0f8474187671cf91a3e0858e7b07ba07a4737853900d239a40b8808700ce02cc339867520661bac3478e7329764b42347c0691cd207a473781db1cea0a3c73b868f20e1076e0858e7b07ba01a473481710166021c03386750dd619cc81981e91cde14e40ed468f821639ec1ee81e91cde14e40348e6902e2021c03380b3051a1524339867520661bac0edd12503b515260858e7b00d239a407a802500560354a8480d31cfe0f941f08e8322f639f20f4c0310a9207a4a8093271ce507a60a9854903d21a3c124866b1ced1a3e2a4868e83d3) (ReplayFast.packedGroup 6 0xcf40ec80f31ebe39da09cc0111a9605c40bc8e6b1d06448c2e193310c5d03ce05b8e6f032a02241e780831c3601d411481ef2a02019488c83cf0106386c03a80b71cde08a40f780f303a61a8c822865328aa00248a840f382ee386205bc13904963a1403a80f31cfe16e41e982431ce202241248e77044a032403895010106386c1368e6d032e02dc0d18e7b038a3a0c09d834d29c507160418e1b00ca00440bd94f90dda00e437e830083470f4ca8080831c36068c29a9359038a065c03880831c36004401c8041006e39e419081c0834716e40fe8206816f01d409c8225048639c40798e7f0112068c73d8257016d068e0418e1b0aa6068c09d8e82816f39e40418e1b00ea39d4a808139044a092c74282431ce209b473680f31cfe0f4c032833d05e20de405b9359053e39a498f85ae816f020c70d80650022352c29a8547068202dc83185af1cd103ce09c82431ce2092c742822500ea54040418e1b04da39b41868e7506ba0dc41b38e7b1d0239e40fd80f2861b092c74295010106386c1ae83671cf639e41ee82f10082393403e426d807e07c40c9807d03f3194c35581f884af020c70d81f11cda065c8fc41c5a9a2257209cc07100ea54040418e1b00ca04e473f90531cfa022c12b8e7b038a0f5417a81f1016639b473a8e85247e411c9ba829f045a14d473b8e6902ee419212bc13929b5071609c8e7f00e2071474183e511a2034c73880b3061907161ea808b027239fc03a95010106386c0598e85045a150c321895d0a6a00fc91f8e6c827301d40418e1b027239ec0e285350a9a3a1411685b903fa081c0f88e6d1cea411c9ba829f1cee39a431881771d06191c73e824187d62592103d5010106386ca61800906821ba435d825683fb194c37086b2838b04e473d8075049e020c70d923f1cda00fc0f894c30cb61aeca6581e30aba4a820d0c22704ad04e62a981a10aa60fc495040759ce601d41038e7f027239bc11e855306a104e61038e7f1ce601d4039848702720f4c1e68e851cfa090404980d28273121c73a8e7300ea01cc09c8e850482426c06982e5254904e67398139038a39c411782071cfe54240418e1b00ca07f4044866f0d3a4ab4146848700ea01cc008826d1cfa024c069823f0af339dc14794de84db0714738822f040e39fca8480831c3601940fe819504d907f624381c51ce2065473a8e7300ea01cc09c80bb290608fc17280d3213609c40498e850b6e39f42bc81fc890f07147388195045e020c70d8e75040e39fca848e7300ea01941e583ef07d20fc47418e7d1d0a09b499a81791cd109b604486730d623f2a0e2c0831c36071473a81ed1cda39cc17586f2838b081c73f95091ce601d403981391cea121c872826d07960fbc1f483f11cda3a0c73e8e850322022c969823720661c840e244879cea081c73f95091ce601d403981390106386c0328e71011208bc824869d2066173c24380d307960fbc3398e830e434cd495c8e68890f39c40498819090e39f22e7ce71011254240418e1b00ca090411f8e851cee520ca8a44878a960c367428579103909b61038e7f1ce601d403980831c364394134884107d216dc73c8e7d042b010418642079ce60d7403ad4c700ea173c10394331cdd081e73d807506ce39e417880b31d0a081c03a85cf0106386c6a581ed04da0854736420787ba4acc46c81951cda39947384075840e39ec09c80831c3639fca8483cf00ea39f486490630e021c84738809121ca437473784870ece16dc2e384031d0a488c11b88b9108207b4736448780de39a40418e1b0efe191c11a84868eff05dc24347219cf604e40418e1b1cfe01d473e90c90dd240cc3bf88c71cde08bc95687210c8e386614692171cd1231e3bf81f7040e01c411e905924ed1dfe03a8e7d1cf639fc103877f1cde08f488492a08eff04e40418e1b21921b8c356819521363f2c74240759cf639fc1e780831c365424103813900ca01d4a6387671ce209c473a823f1cee520ca6c906306891d9e97990e48e430f3c0418e1b2a1201940fb8e7505ca39dca41828f29b21a749564269847653a203ac207012643747378e7f1cf6020c70d85c71d0a08dc45c81ed1cda01d4132910f04d101d62e38e851cfe172c6a5862f0106386c11b88b903da39b43798e710efe3a0c73a83cf2a1204e4a0e8e7905e245c403a921b09e20632379c23b25b9081e73d813901a21c843168767298e426c85882711d0a39fc2db820720ce39ba103c3cb0106386c11b88b903da39b41038e710efe065437948b98106386ca8488e68ed350ec3ae82208ecf531c8e5472181a24dcc2e594c88de707f474185792471121e1748e76827304e473794c721363a1429c84871cf51a3e273913f2985121e09c8e6f298e426c742823700e60d741b083571cfe39e424390e50d1e39c4741808903451a3e03990e51ce2020c70d80411cfe542409c8e6f0a6a0f4c347809327ae034c23d823f2436544c855468f9cfe3864272818c890f0fbc1f48e831cfa022c0d1c3571cf20d8474080831c36118c0d141398a6a08f4923924926c204e473f85cf216209bc110858d0aea0dc480641398a6a4924738868f1d0a08f495081391cf6020c70d877f1d06121c2e586f3293e472a379d36124924162347c5c70b5504e611e83510271075e0eb8685807e40ea029c0531f61)))) (q (q (ReplayFast.packedGroup 6 0x194c82281d3001a02cc73994471ce207540048e69026a0b140e881711cd500360038e6d032200140058653208a074c001807501aa020c70d8065027204d4376400b800e39b40418e1b007e00140e24007800a002c0068653000e1a8c37580831c3601d4004921103f639e490d83551cf6445ca614007800a01d400480831c36002c908800d0ca607ec73c80072436074c09c80b706aa39ea003c0831c36001ca61400d8006020c70d80091cd2002c002807501aa019482281350dda04e40b8902b0019002e001800b05ce39d2005c0b31ce6001400180091cd201d40418e1b026a002c0b88e6b24220204329865d208a1c0c0088e7b29623a14836828d20565312008c075001239a490881791d0605c473580050006031c06180c10106386c0088d4b22fa067c73c85550b721a542ab419f80be0be401b818f033a075423c85352221020603a80d50106020470d400b800a002c03a41358112021c006ce71058a39aa005c0d50106386c0329026800b01d40418e1b03de1fc2001c0750fe201d406a80831c3601940048e691cee05dc002866f0d3a1bb432980031cde0a3c2a740038006020c70d800b007e39b40cb8075018a0782005c003001239a473b81770106386c032807501aa00143768653018a4dd40ec8e6c800b000c73b80091cd201d406280c300220224045800d1ce239f40028e6d033241d473c81350016194c822819f26ea39ba0cfc28f03a504d603a80c50106386c0f781e11cdd002e03a80831c3607ec9084005800600247348e770106386c0f880051cde0a3c3fa4005a9d6000e73b80051cde04d40d18e7900220224738819f011639f403a80c320ea39b40058003051a002473480b31ce60764329867d2555076e27a90ce83b3020c70d81f1038b01d406a807c834701d43f88135011639f40448e7100ea48440e286e1033e01d4062924929f6068a0e2c075018e352c37e92491cea15342a38613052e3a142fa877d07223f0209ac0091cd205dc03a80d5018a020c70d80650dda19bc3299063027a02cc09a8e731cf207ec0f88e6d259248fc0d1ce7b0a6a16ca09ed21100e904d60048e6902ee020c70d807501aa030c06080111a9602cc7398e75052e0a8409a8e6d007e07c44ae4135832e47da059c0ef00e9001614680091cd239dc0bb807501aa020c70d806501663f748a481ef1cda39cc09a86ed209e194c00290aa826b01d40048e6901aa020c70d8089001639c409a88411f8639e4079c659207902ce14680091cd239dc0bb807501aa020c70d921b242203bc73981ef016639e41aa8e7b032a000c006914728a902ce02081fb12ba194c006904503a5005625282be801301d4077866b001239ec23d8e8308de3a040418e1b1ce603cc73781ef00ea03541ec8701002a39fc1e884e7080210141ab92230b7239e473e8e8503f6152c09e401581e201d2004ce7301e639bc11480831c3607bc00486530dc241140d180b303aa00541a141a38012194c3708e7301e639bc11480831c3607bc82280111cfe0f3c19f80150756074a004c011211e020c70d8e7301e639bc0f7866b00ea035406180c10022352c146861500123a0c23a854900fa39b402081d9033a47dc73c40098452020c70d81ef00ea0f6c90894c30a9e00248a886a2816f01d406a80831c3601940f480b3016e39fa079c011297e423a05bd1190006530a03ac0f31cf607f403a83ef08c63a0a03ac1fd038a39fc0798e7b00e602dc73780750106386c0d18e6902ee05c40bc8e771cd63a0c8fe808f1f7a39c474285b903b604e43bd41db81e639ec0418e1b00ea02dc73781ef03fa068c73481771cee05c4735808f00e605e47418fbd1d0a071473f85b90452540497c81da8347068c33541db8106386c03a80b71cde07bca808080834703cc73d834d040e39dc0fe81c51cfe03cc73d80831c3601d405b8e6f03de54040d18e6902f23a0c2338e81243602041ab81da8347081c73b81c51cfe068c0798e7b016e39bc03a95010106386c237847b1d023a0c1f384e721720f6473e870108020d5c911420783fa03cc73d817702f61a0a0fec1c51cfe068c0798e7b00e601d405b8e6f0452020c70d81ef2a0200440fe8e71040e39e402081fb12ba194c045800d208a39f40e983e9051a47f42bc420781e60d5c73d41fd834601d405b8e6f0452020c70d950100ca022433780831c3601d405b8e6f03de071473f865703f639e40798e7b06aa0f620fdc04129850766008908f053239d20e2c0f32a05068e0798e7b29b607647418075016e39bc11495010106386c0f781a3038a042c73b80f31cf601cc1e983cd1d0a39f40498fbc83b301d405b8e6f045254040418e1b03de068c0e2810b1cee03cc73d807307a20f7c1eb8e7f1d0a39f41269052838b03cc73d81c51d060f44a7641c581e639ec1aa84671cf253b40418e1b008202ec0798e7b00ea02dc73781ef079a530c73e865305a24f5a0d1c0f31cf600440a1847b21c63a0a09cc28d002204cca6f40b38a7202ca079c0f31cfe04e4059c0b31d0904e60418e1b00ea02dc737822903de540447340f3867a01d405b8e6f0452020c70d81ef2a0252c40ec83cf1d0a18f429a80f31ce2024412380d300de39a409c878d032b019488c413982ee04e473b40f3816e39bc0418e1b00ea07bc11483cf2a0218f429a94b11d0a) (ReplayFast.packedGroup 6 0x1dec3db4fc58f863f0600a801900de01b40d180251f513ece0c080149c6701c47198ecc9f5306040924f23a08a194ca2a48b98b1a45523bdc07300de484c85784cb0ef5220e2b4881690ff18042ca86b083d3028c0f4487b815e42aa424c56f109121de24e84a709d121c6039807100de22e48ea484f88aa2caa305c60b0c4d1fe625284ad09d100564388015019a030c038806d0032009c42788830ae21fe413881c11659213e791887710e221fc00a807100de1fe4a0d87750eda1d0c7bd887b109e0a9c795c2d326b521ee438887f285e21ea791c871019a030c00c80270aca1fe413881c1002a3bfe038806d165921c6438856910ed21c600a807300e221c477f8fa91e463c4429c8f2a9f5315bc98087f89f23107c2e84eff8032009c77f487180de00540388f9105a60a9c438884e8d5f140c3574f918b263e427cfc4bd09fd3e467bf8f9090e3005406187f9039e15bc84d92d725b1219e2ca85ba8c77143431d401590e23d9400a88669ecb3d9427448719f3e21c415f4e4b83e2392a438c4ad10ce01cc0379213215e132c7d488830ad615c43fc88770e4221c27d4c77b27be21da3bdc07300e21dec9ea4f9f90fe15cc15f4f918ae6220a7afc05d20353d5626284608afb15f42dd4f35872a1d4278cc0e30dca12fc8864f01811e034a1e1c17929e253da007d49b001e0f0a747c08501163a3a77fc56f03813bee1e68395080241fc04c4ef9894e12f42304e8b85e23a220cfc1d1033d3a2603583dd20c90c76223804906390f6674483d91d160e647814edb83a224ba767c48d15d13a8e021920a9d330fcc27141fd8e1207f2742c60124413a0e02b81c09d0301f45bb803d000539fe9d88d109077024441d45258a0606c4292457d872615f2561d29d232e4daa027c06d009e2b0a0e9c1d3126d2f3e5dd896f09222f3a73ec3d3274539ee7e280fa9cf30224113866e9cef0c44a0282069ceb028c2c78fe69ce70fb49604333866617bc8de4e7186ea0f22737c3fb0b8139b62468ffa9cd712740944e699e4e3d540f58f469ccb142ca1641df83be0ac2730c11324bd1dae1e6876a9cbf023410d4e5984520384a4381ef25f1395e01980210259044609f811087af021c25983d709ad04be219812e9cab520449c4e4d84e2086a71ac59904ad386e7bd922e988f12446234e199a2a123c65d423586ae14ca118c23504623cda6a5c3750ba119b6302866c849709fc12541a78a3e069a00bc51f002d21e625388788d2705cc34946d5897a1b52644c2092615083610690048f33130c3cc4c5381ae510a5bfc265274d2dde01d945a963f052c4724a67893a4742011c02f004529262c49012852f059c14b49bb82ba0a624d1c43328d103a6074948c934309fc79a4991a5de18ba011c01b0045259613e927291b303948c448d181ca4c6a463c05b201103ee0b880fa8017084c0054165820205940ad48b98bd64d52420c4bd095213fa40ec1230242146240cc311091a476a3fac4931ca91fc62c491548fa3494c17b463b8a06143c31d477f8a3e15d23bec58904ca121c809477b8b2619423b3cf7909091d4e0ee81a88e431814379c59911f64f0236ac4a908b51ade9e982ca8d63487c30e46ab869a1844219847e8d4312f48d1469b8a0650b231ec63d025d1a5634a8d250b42349a34ac5970b32348a341cf4f211d19b628585a10a7919ae20f84ae8407165c10190108167166405946438986116231ecf9f09fd173e28993948b8703bc0c645af890a03fc41a457983ce0924164430986fa0c242be455d8a06081a2adc75b0e6a50b22abc6c70515155619e84848a930f3c2014543808e0c64a1e8098890f06f40e08589214111e61f98f5e88c7076428e8fef255d0f9e73083951cbd0f667448efe8157039405543ab8b2e50da058c6e30caa0cfc05890aa86a30e1ca008378823f03e408f434187ae1b52186d4c3079e3932180c05b00ae05ba168d17f11990a8618891c0853304040ad429781ca0a3e02a80a684af0fec2dd424d8e661b0494b852284974f6c82c82db020e49241584207862214820fec5d5089507a62c7822283c33fa453341d98066008409241d3823629520e8c1d10922124c64441d1999e123c64941c59df23b6c0a48e56833f067c4dd41a39cb2068c75a814f1c69068e0a6814b1c55067e0cf8b1f1345067e24689a0827b26444ca848d133d04eea09850b234104e611686b6826b0994176410b8bee183c806942705560bb43e88b7f281d02de1be91a7097102ce281927881071634299408186160dec55240758b1e0bda008c58f16ed00361e8817b0dd9002e073805701523e4434d400982023b3a003c4b318a500167e783c08007000c03a80ef289a39ca001c00900ea03540418e1b0006001c73d800d000a4844a6a83d107a6002c7418e851cde119c0858e75149239da002c0111ce6020c70d81ef1cde004473980030106386c002909e8023000c0038e7b00ea031c06287531d0a152c852400d80ea03bc001828d001a39bc09e83d11d06001c73d80bb001239a403a80d50106386c73981ef29aa1a84233921a801b001c73d94db0017001c73d80831c360f441e98e831d0a156c09d40078cda01d2002c19700ea03140f192c90a9a53cc73d4003800a39bc0018e75053642da002c0831c36001c736819100ea035400180050016)) (q (ReplayFast.packedGroup 6 0x216606384de83c309ec16d82f703c1214e83194d8909309ec16d81e1a7b641649e981e09083103c21180d28fd70b84069445b898a17bc3f5845a88d309ec234483f843a3a0c10f483b827e0492410d46708b506be2ff81ae8d6f1adc158446988d20b2a40fc27b0596503c158481d899a33ca40dc4c52481205e4d08f688c7b10cc25e863c89370c2c097c49b025d18f692f849b0c79030e2cb80c2819f131c067481584f61fc416482cb249220469e982b090171fc417b48058e621cf4a1b47e788661f9a3ffc7ff100a0e541c98e9c900b3d641cc8e9e802b00549738393073238823ffcea11ec60e5c7ad40e781ce09c23fcc19d25fd001e003883a8fe7001c78047ef800e231a3f5c0071039146600385188fcf001c99d47e1800e414a034c00700d11f6600392a88fa7001c78d47cf800e46c23e5c00727511f0e00393868f7f001c93b47b7800e4a9a3d8c0071e091eae0038edc8f53001c90147a7800e43123cfc007151d1e560038b7c8813001c204478f800e394a203c007080d1e3600391b48f03001c95f477d800e43923a3c00721ad1bce00391fc8d7b001c74945b1800e42fa29bc007234914b600390f489e3001c7de44e9800e43da069c00701a510860038420806f001c01b44a3800e3dda234d40f05550f9e7d581a686530a740a343238bb2081a0e2c2850ec906fe18888190ba617543a38520837750e48db40cf81462a940b7837b138103362c780a30441030e32694730b79025e1be91e480e7080426380a300e60bf4183916880e7001c9018037058a4852038c29b287501be191864280db0a5c0b381250252041480c4045808a064c04b907d1165018e174932e804f03bc99440199e1e050a00ac3e71c3d001e0318015000e01cc037807124ea128c30682b3242612142658429003215ac3f988170ae615c440f88152782140c012d42b0f0d006606780cd00e2030c00c8015000e009435e812b00c649d415984a3004e01bc036856b0ae23974483811b03623894758814d1d89033e0668071000e018c25192130996005493a82b30a6a073c2b985710c0a217c37992fc819b01c40618019002a001c01286bd0256018c251930f1c65030e00380630946484c265801524ea0acc3cf87950ad615cc2b886070f6e1efc37987b080e31ea40318015003200947d48063018612f40388461000e033c1b384e31081030e00c8015004a04ac0388063004e06ec0c092db0b62202a038c7f9000d018e003885b099623bc2744027800e006401392ea80530bc418c4007805213a40148007004a0064234812a800f001c014cfb30199001e0148811000e208427480630f2a124c0dd849d100a0054039807100de0ba415387f30c063e5c29b876f09961c2406141bb802a01bc03682eb0345018e0318371019a3ecc7b240cd800e1f2a031c1bf000e1fcc3f78015004a06ec2fc858d019a4f6c031946b0c5d06ee0df800703761fcc00a87ef102a071440f88830b122404a0d85930ede4a1440d41c58b6e07142ba42ad8c9a4b7c2dd41c58c2603320dfc1bb000e01cc03686030c3a1dbc37b87cb037e0de418581c50bf20ca429685310ade1ffc40f87ef0c5e088c26080951dce20420e2c06d00e60de418586030c3a1dbc39988152022206a0dfc877000e06ec301861d0ede1c24360828d00e601c4037806d004a00643c68805037e1e5409582bb0236071476c8eb51dae3b4c7158ecb21820f3c099804b01c208a44ae41bf89160c2c227811b0f2906ee003882080530aec0678028819b0054038806f04f60b6c158402989be0332003c029000e018c8fd84e8824f07ac6994029800e00a406784df10220334429886110b217fc26685368053001c4088127037622d424788e90052477a0ddc0071022049c7cb84930eee1cb40df81bb09d106fe3c088108377001c408812709263e5c3bb872d23be1dbc384807300de2284061c0c308524ad2093c6070f861e9c29b84cd0f55033600a807300e201bc27488710c2a475417393148187018c24440a7839e4caa014c7270e120c4a003c015019a001c1328589289e00a41568991261e16c2014c0150ade030c00c84c1097e029c3be4007819a15bc01281bb019a107c25f84bd1092128427884c122a651ac00c80290676009c0df8025024e033c1c492db107e3af47618ec11d6e000c7638399000d06ee0dd80cc8b6301c403688a90b62389c0f58e288b6307b40f88ec883773ecc2d88019004a049401381bb0ade172c41f915925b61dee6b1862e8b6300640128fb3024a009c0dd841f019e15bc41f88a925b6129c8e384e30d4103363bd85b1019a3ecc3e745b1802a0094a3593da819b1dec00a80cd00e201bc2d8862f0bce178417382b08b6300543bd81810b1a01c42ba8613002a00943c787eb0fc21f9c28281b10bae3e2c3ec929909163db2156c019004e45e446140cd8ef60ab406687d30c5e16342d847d3819a1dec260878f1f823bfa066c0cd018601c40368019004e09bc0dd8b2c855b01c403785e70bc20ab22d8c903019e033403980710b62461c2ba477b8ef63ecc3e94fc1804e00648bc806f00da009409281c1034616348b04eff9dfe01c400a806f05d20a9a454c07100da3ae471281ef1d751f767648e2903da3aea3bdc8a90ef6128400a81810fb91dee7e28fc10f7e1ea490984cb27be) (q (ReplayFast.packedGroup 6 0x3a3e193938c9c970c4495e82069c8f0b8c1644e2b9d7a338a713c9e10b2e278a70cc0d105c533369d793b29987165c65d4c6fa6ca087261cc529121e0c4463e4c298d2a3dc246acc6f091a313a44fc89f11a92e9e4ee8cb5091e343a5d1ce1913c5122624183610911146630885190abd2e6678e8ee31dc12e0671281eb1c4d2c5e22c862d0a6508de0f68236835306a4003855e9587503c15342e59e8e053477a420584c20b9410282c884b7096c97d8e4703de3c8212dcf3b1c963c4a03cc22901ba07bc12d90ad00f12a9e062818694674a1c92e4a17807a00ec001498d998633324c5c0f1084d156e2ad8256930b12f42568433248218347b983570b5d260e2818e7692ff509430e47d3a3ea14643e9445b88b64f224bec1e92506204c00881990122017c17d87a88d1f0f44347496b8bb21132191c3231e99033e7fd90890226033a4b1c091011a0882483c5051fee3a3c92e48758a161684a1645218a0a14844b186488937141481b42998502080414c82ce819b126c4c5849b019a12446048875019a124c24d8c2d1d6a12f40978c3927de0c2c94f8c3290eb305c24dc875093625aa43ac49b019a12445cd80cd0926126c43a8b9d174212f49f74875819a124c24d8b9d17422e8c09791291d6a0c2c5cc8b81012e2e7a277c30b02263d5224dc875019a1244277849b165d13be277887589362552277c4ef019a124c24d8875097a3dba43ac907098a28ca277c0cd0926126c59a86030c3a1dbc3998b31025e0c2c8088b368937126c2778926893713bc0668491145a21d4277849b097a4fbc517449b90ea13bc3018a2f093628d243ac0cd092628cc277c4ef04ee180c43a897f130610ac80e927b0ede26243b285050aca261a43ac4ef0c0613144c093ef16b2489c4c344ef819a124c248860309de21d4601861d0eea1d0c9cf8c050bf215949968e2b285e302a43ac4ef019a124c30185fb098a21d430e87750e86241c99693ef0aca25f4a178c14920f4fbc60848758c0621d4301939f185113be0668491156603342498603098a2ae455a827727de13ba43ac27709dd126e24d8ff689df18742778c1310ea04ba277c61d0ede14147fb876506163d8a066c0cd174e03344c584ef019a28e2277c0cd167603342778c330c0622e4604864f184513be0668abf0c06186c3b787090d821ccc9b781b1251e1764860830b256a044c604945f0866305a066c0cd12d613bc0668b1689df13bc0668a1689df033448384ef17461634310876f11722e6c08d81fd0c3e06ac2b28ac2920f0334277856f174513be553850503623e2a066c90709de0334301861b0eea1d0c4f4942f0aca28da4bec4bd27de3062483cf05147613be4838955019a17e42c6895b120e3ddc06686030c361ddc396898509de0fdc1fd921d12f9241e30c8f05019a3d947b682bd131a3da47cb84a10aca16ac4834f978c06186c3ba8743285e159460a49038bf2240a7b4c6030c361db47bd87750c9a3da27b2cf771eda0334301861b0eda1b2413b93ab0eea1d0c3b787091eca50bc2b28c0718560c4c6104f658c361db47bd87750c9a3d927bbcf051eda2636301898d18153db606684c51eda3dbe9f78b309edb22e40664f698fee3d963fd8f009ec710a44324f5b9f7e029278dd36124961742787c12302421f3a782c56f01993a7e0f78e9e8f4f204c3d380109dbb04bc0c440cd819a28d430180cd0c361dbc3998ba9a7f64972066cba9019a3b7460280cd0c06186c5ac887590ea1db47bd876f205e388418f832f18621e342d140cd8c06186c3b787331e0a40bc282925d202206ac18580cd20220c2c282860316b243c455981bb15613c16a1a8b369753304c301861b174b1dbc399925d03622ad2561cba517524a742ca8ac30eea07dc326927f04393c062cb843126fa2e4c77fd1c90b753b9e178830c931b26343278c249dbb180c30d876f0e12261c08d8ffb183d3a8e2d18c3a9d1f06ac18580cc8f6303443d84e7d85ee28020dfc48d037d0f9e26383e6916b036c751445188a222d2552c0871d1d1e6621a879882170acc08548bd80ca22f22d6c0330b5904ee2d0813a84db089c136468f81be1a3a473c22d1cf91ec606587b0823f053c08f454f8452153a0ebc1ed03ad21864308cdc846f08dc473483983de403a066c0cd10722a9276cc589289d3b5e02e833a9da740740618774869f0d3c2af4ecf869a184421985af239d033e18580ce883310646634ec989262522486c91b233624320a2c145273210dc9a446ab893a1aaa75ecc91092226e275ac4bd1c3d3ac687694449d4312748e74e9f84522e0a74ecff5198d3a4e241835509113976a0a8c8a9ca732fc2668cc89c6710ac92c4e2b980e12444c44e2997b612345e0485fa262217a710c4c51c3f18441a6849d086616bc9204b7d806610e441a487790ee0872547c0e5043d27062c7915a8fcf17ec3f349a18252000a441d2491105264601b87cf23dd241e2cb8f6e920716344ad48ef84f6168a474c2f7141d231ea3f8ca5092626aa30fc61f0ede1c2436093cb0515230e45590df0c6922d60828b2a91670b6c15f48a987f62b3a441c88303c522867678ad6884b10942089138910708f410e4877a81a087a19cc3390f9d21c6a3d8c8a90c3323424889b490bf271c24689a490b70c7c3ca4353893a10cc7ca83532481) (ReplayFast.packedGroup 6 0x1eec001c08d05b6000c2b2808d0a260cb42b2827b27b63eec153849d281e0ac42f585e90a6618b44dd845e854f4f4c15885eb0bd22c5a001c2a700060e847e042a78aca15bc153451384f6416492493710993185456142a78006023415383a18b1a17e4264862e854f18843b7902f20b2284c50881f726d623a2001c08d05b60a9c2b2808d000615bc30c827b20b207dc92486b70c2a191475e8e8510c1000e00182a7865a21942f585650a260232001c00305d20234001856520b24f6c92493d305d60a9a001c08d074215bc00184a1011a21245098a1120b207dc7428a5e800702341d0808d05b615bc2b2808d051a0bb4310827b20b23eec055877703ee1a240948a131422248c742947d00063b547628ecd02a203640eb4513a7b6092c0ad44e1897a4f6c7bc934910423ff21d0c58d04460b6c74882ec84fb09f43a941b389c23ee41f985d0811b06cc04688b914050236046856f140616344bc83a10a26159480e85ff1c521dd49ef85990c9a1ac42dd824f09ce08745ee85c183ee3a12289c08d12f215bc50183a10b1a18843b787750eda1ddc817864d1ef61cb428991d917264df42cb824f045605ec8d585bb043a0b6407083d103ee1b448e180bf10a20df442b4513976a4c5c5ee43a1978a2fac5db8bdf27362f52198c33106421ea2046c1b311aa16348aa89cb0366144c4bc88d5019a16dc301861d0eda3dec2c6808d010615942f885170a2a475c1d0824f044602743d482d311862c048018af8874318743ba864d0b82476458083fb15a1023630e876d1ef61dd4326876f205e1bdc18589ff012a023404e83a1064215943c68a431e762b42521c3fb073e2c041be8af4874316ec1d0859715a127fe2c6822104460244100833106420ba43d449cb8a2625e42b78ae316222b4c57d939b160523562b78513019a2a8c4548aa08a2725e40d9851311720bda289c5130ade06cc501858d0bf223544ad85650c0618743ba864d0ede40bc66686b10b76093c7b7821d1ec607dc6258f8f192d144e2b281b3140616342fc895b0a261234248856f139523562b785130366033413b8603030223542b28a43196e326c659837d13fd290e2468d1119d64fa46864513940629e404185130a02290c301861b0eea1d0c3b7902f0b1a15bc5428fbf199a07dca0586b0950b180c30d876f04ee280c53c80830a021d9428985f90b1a06cc521895b08562a1467c8c651ec6318a67cc6030c362d2e3bb872d262d2a166748f6319cd29e652181b3140616342fc860312b615bc1b78a790aca16ac666836b0d62399c0f88f3294f30c2c30d876f205e1c242c684492112176453c8c65086251d4a324a798616186c3b787092112113c14485650b560d9c1b58f331e5e0fec7de4a43940615bc301861b0ede09dc53c830b0106140428987650c06186c3ba8743150a10ac5214a8599fa21d467c4a798c06186c3b787090eea1d0c521908919fa21d42b28cf89487180c30d87750e8632dc43a85651965280e0d987bb019925e60d98181019910de1be8ad8836715bc21b8a27036610dc4bc8a5493ff073c09d4979886e2a2413b8a6f085649ec9f0496d90ea2a1221bc437144a286450f837d0aca4cfc5114437836625b4301843692db180c4b68a6d12e3193c49a496d819a22a630c859710ff0aec47f44378c3a1dd43a18a530aca3da20d9c32d0aca15bc0d9843710fe288424988a9010614044b8897712f625b47b28978915310dc0d9887f1442124c491487f90fe0cb421b848b0aca15bc0d980cd0bf21864454858d010617bc2f4845d12260aec7a685af06ca0d2c5968263051e1df411048a99422284c7b188e890ff10dc0d989f30926248221bc32d0aca15bc0d985f90c3210dc04185ef0be217a448988a91cd2093c31087750c9a27fc5108a03144e21fc5114a0397d639bc5da49ff8c421db47bd87750c9a1dbc81789ff1406290c2d18a8494873d8c7378a42940729147378a8893ff29e453a8f6314ed22a62b78565036627cc21b858d13fe093c31087750c9a27ec4fc85c110fe22a24ffc21d03ee27ec4fc8e8513ed10de0d9832d0ade27fc4f28fc50c5a159430c8b4b140610da5a5c45908522d2c474850b142110de79084369f8b15942fc832d0a6617bc2f489130ade06cc30c89e51cd2280e12786030c361dd43268a0b142617041fd8a029cd310dc15d8e68886f0ddc15d8b2c83670cb48e688650bde17cc21b8083024a007c0d94e918b1a17e431788d903060b9c0418e9122c53f06491849114093efe666857f178632c4a168ae09f7b4ec46744fbba4923fb27d9d24904b53cee2d18ace9c9b101c1e445458a8a42ba017c091011a03040648e4c805b00b4017851c96db3cec5b64fa9a1f63f5410f4f97938a0df44cf49cd9ef24f4c24149cb939627244e68f6312e534764a783fb127d31e663c8cf506fa3472402c80524b906ce7bc81b29eef06748af4f7186024f8a7b7cca307f631327b6c59506fa42d255ccabb15622ae40df8ab29ed327b4528942f14353d962ca837d07f642d25f1cbe317862f740df8bb49ec7518ca12942e9e9b24ac2498a5a9e7751045b14f21954e079a450c8a115e53c7620994009e27329c1888c709ceb131c73a4f0588123eea1e3d2b1078d3b8e21083788fb70c443ed4ee1995e123c6844ac395860b2a17fc2ff0a39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e343b785050e661b0451285292182052c185811314a63a84530457d828a000c51a81451456051451781450312051451c85ff1fee0c2c188812f14591386188844c88b71f5463a444b81c646241bc443783de10da13ec51b04f901be21a806e87af05d41eb4073812201ca031c23f00c501b602a806c886f0f3c807413b8c0a04ea136c0dd04d9002e221800a882312bc6f343238a0a12d20a2c57d08220c8c80e876f0e6617fc0a28003086e10fc22581af100206c4878925d0a5209342838509133622544498049022a3f920d7d01d0eea19343b7902f0bfe06bc2828ff721e20c2c1988b5915e106be80e87770e5a1dd432684e10dee095c73783fb0b32093c934845b0faa06bc2658cc10d5633da22dc48b1032124c4ec845b1c411bde262901d0ede2c040d8824d0226490466544e1a03a1dbc39985ff162206c48788529049a1764185811316b2517c4c685f3074633f2225d01d0eda3dec2258c6918ee31d42cb8eb318c1112e80e876d1ef61dd4326844b09c24eb45c984cb1c9e340c3558e9c89c340743bb872d1a0e275440e849309d5112e68d8d0513a60fec24981af19e110de208857d203a1dbc399844b086e0c5680e87750c9a1dbc39985ff02961384414901d0ede1ccc0a584e10eda3dec3ba864d0bfe2b844d486f7116222b47b781b121e2124c737859d04ae3f84294824d0a0e1424116825309a20c5408a903e905314149d68842889717fc001844b132e31243278c60889740743b68f7b0eea19343b7902f0e1217fc414844b105622ac2cb91d9275a2e4c8d585bb045623b44e3817b07f20ff432784d69057341c9cd8cf28897341422589d29053327c65693ad1955207640e8d068afb06041914437900206c492e824d1336046c6264411882205145bf81f7064616240c08265203a1db47bd876f0e6617fc30c880b0afa10dc41485df092604f2414cc65277e2b2221bd01d0eda3dec3b7902f0bfe052c4148505231e43c421b4829993226a424985de8afb1ccc270814b132a193c62f44e199464efc56d44219a8a375c0f88da488230c8c0a28a490b1206045bf8265203a1db47bd8003101643ec42f84110bbe318480e876d1ef6177c57b8c950ede40bc3848421089607dc95a85d9168615f2225ccf1062632aa210c9bd13a64e6c4d244118bfe327c672864f138d0c8e2108411203a1dbc3998323089e20a480e87750c9a112c80e876f0e664efc49a8a7709260fec0d78a6c86471084208901d0eea193400183231481112e4f993ad13f11086208814516fe29240ff8fc70b611046208901d0ede1ccc001844b08421384414c801036249745224801a03a1db47bd87750c9a17fc5698ad110021ff445591d91222165c77f44e1a03a1dd4326876f205e17fc22784e1272e27e2227c5ff13f64e7c5444421884220a2225c411203a1dbc399844b089e27ac0d8925d20f20932227c411089640743b78733029627b49df8a5282971ccc0a5444b8006290400192a3203a1dd4326876f205e1c244988a4f14fe1244227844b0bb20cc453e482994fa22a453f4411828a2dfc524861903fe104415d93db260e2342208c1350b620b4c20892f11efd20666658493136d1d4e5808ad1037e2b8237bcd11190206fc65b45df9d6650640d7457d8ba215a41b88fb28663165c2be432394e629fc9d68a7c828b0cc40a283230dee177c17b46f793ca06c42ff8f8d0a024f2450345df8302279480e876f09c31ccc0d8824d0a52044c2ef4421894e1382191c331000640743b78733064606c492e824d0a522d6c188895686630514001842106620782210c003170a10841988b7b141a202c40c93df1711108680e876f0e122d5c1988b7b12c20c4c5b841458dee10840a289e51c422a5a0a2c0030842051437b87531052186441582bb1c424d9c26e81b11e5120ae41486190576248c24981b11e4e12745034829a03a1dbc36087330b0e2c8429490c10616044c5058f55093a2d8a40cc4cd16e11bde0018323000605143a98003203a1dbc3bb872d0e6617fc40c86f7168e12348ef8b44903340743b68f7b0ede1c6439985ff16aa2c6c4158829036243c412685290bb2141c284804916a6133480184b705ae4f9a37bc8190622161c2944145828a1bda191d01d0ede2a743998a93152a052e1888322828b10844178181203a1dbc0018331094e248c30c82bb1d6a05140d88ef31e4e052c126482f800606044174851862214a2417d01d0ede1ccc5069333268214a2210c421105e0bdc4f2482f8842000c3a9901d0ede1ccc0d8942324ba2e323a9c2f71419108621086f783022792210c181084217fc9cf8a108bbf0c2c77c442180060cc60c08a0c811b0aec176408383ce092417640038aca020c19880030ade02321d0cea3187d02362c685f920c2088401382228107020c0018e7c81070cc4001808d0c320e8419691cd10ca0afc2f585ef0be651bc0418fe902ba0b3a1d0c33112060e8424583310006023430c8023123e185426082bf0bbe0b8421084ff09b214da1d0c3310982000c04685f910ba0e82289c0db1df50e8613d86210eda3dec3b7902f105e2cea198c08d000640743b7876d205e3dec51c88ef146d000e2b28002854f17bc787945e8007023416d8003011a0bac289400380060a9c2c6821d24d2088c04e82010f520cc428a8082854f) (ReplayFast.packedGroup 6 0xfec0ae815f13ba45ac10d8d2307160df4781907b1dd2052473144ef9a4606046928d0f0a4e0dec277409f8b1e101c04f87a68a4f34942938d0e8673349416e83391a32348c54385f9172216344ad8d0f09de0dec293cf5319f513be5c8891719f62d3463f840700210ce6692824b17d2181c1698d2311561e143998338896f149c387896a86734efc587432585ee0bfe0b092f68497092c30a8cdc849741645c8820103fe09ec16d824b03c60aa2125cb0f05fe06ac0d88d19150e2e442c685f920b208042778d250496348c16d891712b633ec1928d0f169a31fa17fc339049641645c8820105b6207c4ee82ff27b62c3c2778d2503ee054c69189170516176c2ee8a8728ca1d243a68cfb0e5e1c7c25b8f83277e133463f8d1913a6343a19ccb0f05b6207c82c8b91040213bc692824b03ee4f6c0a98d2304f6245c36186bf0e6e1d1438b93bf28ca346428087a927924bb465a8cfb279a31fa17fc9170226046c5438cb5098a10cc9e4845f06720bfa277d05905b616dc92484ef103e2e4416d90591a4a492426482eb27b618541258b0f0dae08042c48815196a51e43bd920920f64cc42c292f70382359c6958d6500723a7a3bdc22327ea4cc43bd46d783622e4468c9331256d155e39d82770aad171e95181af1ca9112e9f58f9f09fe130436b89ff089618b450185c70446210c12385b0940713fc9f58f9f09821b5c4ff8a03070e02ac094857d0ae6281a501c44b0ade04a42be862d0ae60de472a80eb01c63ec42e3801d0042088c99883890f9e3adc5cc8ec714063b02225c1290afa031c1f883ed272615cc2258a49140f39545cc8b4e940712cc63349ffa7d613fc73984c111b23e7c09486d70afa18b42db84e50b8e15bc111857306de0d5c72a87cf1d7e3aec7618ec71c4a3b041ed80dd1f4a233236bc5c709fe13043168f9f27d615bc14981bd0ad2378c4218199038201441bc83f121f90d06179839706821b5c04c46af8c021abca0d4991803e514219bc089226d0c9619b832489930b6c13d84c909dd048e09184a28f9f46cc5c547a98bf22642389d01d0ede40bc38c84cd06fa4c0c94491bb05a617640a9871305990c962c587cf064a1ea24e9c1ff04020cdc20487a69397123c13f49b78356051240fc27b1f76207a400c27b100126a650b90aa934b01ac04583d50cdd20e611481eb26111dfe1cc831b8cd21c0c33186dd20c60bc42d98549063614d42db877e873b0e7459b46a1a1d61a8229cc539107126562f382ce92af162c9bf48278bf2255a386c3a50e1a209a1d2c3cd07261dca15cc2191ee109c61d282b884d7034486640c981920304135912d04e125e6077827092af162c7c249358c1e189a488c3df07ba3d823a7c5eb0e9d23d62d584dd198a30a2338c3f30ce123567a083db1e91230e0e9859928f922b60c0819e9153216c42b886484fb080413e488989564032443c5b1044521de2c6924903c64f0c062887690bb133452c485b8b1a145c0db853290af17bc9b184a290872a3c43b4841899a40047fd427fa3be3ffc7fd411184fe0442417c60f26d90ce619c82a68b53065c2d445cb8b9615d2415c81300220c2c1bd919088d309ec234905905b6184c9248ac28103080c04090b48903132c240482983622a8a40bc1b1127520062d0880123d22012085c27b05b6042c9ed479983b21e623e9c49d0ea60c523e1c4c502463d7ca2f475382460cbca2f474f8bde17cc40b46f7834a31ba350c27b0fa510eea488028822310ec08845d384024e3a2d4cc8f248e1742234c2db08d113be16d93708657024472f431590b61f0a0d7c0690199027e263809f25a904f60ac82ce80d3026c034813d0bf604d6263818100ea18ba034c09b027a131c0d7806905d24a0c0f49253058a0664180917880d3026c09e84c724e206bc2c780a30c32147c15d8135062a09743b487b71fd601a4203801107d246a42ba4315898e49c428f928303d24d741498199006e0cac73a41cda7da2cac7f3406980d24f6400841c986d60dc440941af8dee0bdc04d413d828a06ac04d81af091604f499c85d30c3a1dbc12684ef251d04f60d781c90dee0c5409e41af8a3e05140d5844f0392026c37b86210ede1ccc92e824d022614a418581cd098a117c2198c5b035e026a149c035273907360a281ab03921bdc310876f049a1ccc92e83151f1614a428385091336012408a811b1112221c7f2413d8c32311c09e41c98136147c0e487f1089d07262db86190d4209940a2808d03560b4c37b851f0bfe40747bf93030ede1db41ef87330d821b2492e875317c609dc9bc90c128463e3429493ab052607340e4804901ee141c2d4874f0d02190458f88b10376225237bc18101351a8628f844f837a0512205c48d17b9026e04d80cc876f0c9c1db43c188260c9c35088651df251c481283c0876f3e24432409b905240743b7873324ba06ac41587750dee163c061844f0b1e498c1328b7f149223d40ff809b0b26240420583b70b921e7c2f387f3059520a680e87770e5a1bdc4178a7714da20a4529912914c120be41586f70b1e12fc31789c114a624d483c8129092235c42508a60905740743b787330a3e4ccc92e8a10905312348ef481d8ad2498c5538fc7108216d44804801921e386c39846f78dee2864301857d03563e342828a448def17fc2be81ab203a)) (q (ReplayFast.packedGroup 6 0x5cc72480df0292053c77a8f4701520d541398f3f05e20ae47a481c31e7a0cfc04386e320c61a34337951502ae08947a584b30b620fb47a141c382d600f40b3862f228a0ef42388465061a2cb402b852f0432070a1dec1470e9e117c08d8bfe86ab05d47a482b988d61372139ce4901be36bc3178059018241541de924504e6084405acf39165a40a479b40a98056059c76581731c92053c7a380df02be3c2c0b580431e820f3c03580c11b5e13d47a4862f02ea02d479f805920aa0ef413980a913a63ce410886571cf23cda05ac02b02be3c2c0b38ecb02e639240a78f4709ea3d240ba84e5007a010c07c80871e820d5405a8f4309661c3205ac02b02d636bc31781731c92037c0b38ecb02be3c2c07c80431e820f3c03583b1016a0ae479b8b2d2082018c79e435585e2037c1e7807d12ba4a4c45e865d044a0e4c46287030b623d0c20283ed0b363d2a0b9d0fb0055010e01590fb00560fdc6d78e49008605cc7658297204a163c1aa836d80aa42621aac2e527ba0ce6812805502ce0a5c885910c82e739240a783611e8d010e0158daf00863b2c0a7835480873bdc14b402b82e63cfc01580431c920dac172404382e627fa019d0630d6500ae015804300663922021c143003a0db2019c02b23063b2c0b98f3f029e272a015c043080645ac8478033003a1e04847802b05d2386435e40439d2a05cc79f8403067211d4765804301b602146d7836f1c9201940a78f4708de11ac7a488d508ee018c79e817b04621bb490344778c2a11dc162937088ef05bc260914526e111d606084c903090ce620181731e7e3a546d7836f05f20ce40498f431c92036c906866320c60d5c4668f4085f3392401d82fb05f10ce602e80630671100e0b98f3f1d2a03040298e490076100c7a3814f1d9611d42d682f985f23d0c7168f4088eb03040b98f3f00a639242018f47029e3b2c17291832122185407f8e9500760d5c7a08e2d1e8611440498daf08fe1fbc51283912775100e0b98a0a8477231c5d1420b81b6528404c41739d2a36bc23e847702e6018c952417388ea392403283991b5e018c11d91650cd21c0c3b984e50b8643848b2865f1e7a11d46d787b702e608c411c820b1e9618bc8cf87ab07da05847658f491e861a2c78541739e7a036c04286ed02ee05cc77a8f0b020e45ac13d8682847736bc0318f3d08ea3924032839901b6021406091650cbe19a438184030b6e09bc112823b0dda05dc0b98ef51e1624548b5447788fa392474a84770732198c3a844779c920c2c831865716ee2cb42a18ecb00b6144c46e8f410e8e460c23b846f259d1d1e1b082e48a273b2c07f851305c9150e0a78f470a272374503447d88fa3a52288c1431de911f61bb83651e8e4c947a0447587a60f447a587ab1e910db60608fb086c70e642a142a3a1f63a52060c0c10a25066e845916482130e648f6916481830304288410386c63d02062c47d05c903060788f4501823cfc06280eb1c92521c32986e10cfa23747a0847b1dea066c07d8f3d1e16522c4dd8eca818b03ac0608f3f01e23d1472481031e8223743718661018e03142d88e9507321d42081c46708f60b92060c0f11e8a03041e783571e81030623a80f11e8a03040848f4708ce11ac7a08ef502060db4724807b1f861d1a081c36d08ea39240a48ecb0206213a084c0c108ea122c0848e4912d60b940a782a321223b2a084c48b08ea17b42f9810906b21212084c4750bda17cc151810908f620d24b5c0c11c92066e23a80c7018a16c474a8c530ca619f40cd8ef50e8f03ec1618f0a833711d41518109211d030623a80c7018a030479e80e51d2a03ac3a38f390456066c0b981771e163bd423ec27b22d5066e724803b010a11d406a895d165a066c8fc447592d603ac7248a171e8e144c0788f4508ea3cfc23e82e5029e4c947658f4108f6460a23eca0301d652ac7244475940603ac724847529550f361e68f4288eb280c06080c70a2603143a380eb1c92285c7a380f11e8a36bc172814f1d96460c07f847d08ea41743f78a249407144c0788f450722280a516cdaf0c5d285e1bb80e51d2a0d847a08e49142e282c0788f450ea2198c515d06311b9289679c8f1113a6422c8544a178722144c0728e9501e23d14501c3951e860e649dd8f3e8a2703c47a28f490a26139c7a38a03140f0d847a04a03818a031c0788f451e9216c474a8a071e86280c06280c701e23d142d88e9501d639242738f470ea2198c83188dd14170dac79f4a0781e23d1406280c70b623a540758e491e6a198c37fd0631199144e7a480e51d2a03ac37f85131e851bfe0758e4901e23d141e880d5140e100437f86610ea1281e0788f45018e280e1c8839925823cfa4ffc36f1e7d277620083912581274e7248b2d26463c424e5c36b1e8d25ae0728e94922f0e1c7a1435586aa3d1a40ac14f1d951e3e1ab8f3e8a27392401d80f10a263d123c1c15b1e151dee1ae8f408daf0dc47a343c588d63bd2040c50501460f141fb80808b0b17dc3e84527845616f2120c2410a5a0042277cae3129e2c0c4e58afa884f074c72a947d1d0a41e219cc78f0f0509fe26392b6834f08040d340d1987a2a1c5c880d10fe232d4a3c81811a1e2e9c13f8cfa849707fc10f40d1950e0ce46928b91049613bc06280d103fe09741669283030231fc2138d0f19f6) (q (ReplayFast.packedGroup 6 0x15477a816b09ee235202ac07b1e8a01bc79f8043005200ac9a18e4918a6194c37088e100a905ae02181371e8e01bc79f802909ca00ac89386e71f861c1407d84991e1615f4080934c80f701bc79f8043005213941e780ab01b61004515870080df01bc7a283691c92010c0748e9500ba00ac62986530cb219f4382807b087e04b407f81011dea03ec785407b826e3d1c01484e500561252037c3571e82010c01580c100de1c0432b86ff1e8601ec74a8c53018901ee1d6828e80df0d5c7a0806f02d604dc7a383cf00ba010c01484e5005604e472480df00f6100474a839118a60cec32c87050a6215f424c416b8086395a037c137008603040b582fb00de3d0c8c48e95072a059c1b78e4882d710fc7a08043005603041b78e4902d61c0432b8c531d2a0c9c147416b81be04dc7a383cf0052139403d84011d2a0e4410b4167805652aa03dc04301d23d14060828f0052139406f807a826f00a40e180438086059c74a40a986d2392203dc391075a0f342004043a10a392401d807b1e7e00a4015815d1e1602a47a282f900860e441ca816a8153035c03284e5005613dc7cc8f491e86018c1eb84b31e8208943d683e30a6d01ee03d80d7015101ee03d8ef5026e0e441cc83971e8a479c7a14137808e00ac06080430e96392203dc029008e04dc373866500f602647a08391072e245a09bc02b1f8603ec0ae8f0a80f723744708f4500ab13dc7a4404398a6035c8a04029808600ac0148e9506ea1d8c7244029808600a41f08055077205b45164029818201ec3a58e491e86010c015835d1e8200a40318e948053059c02a80291f5e01ee7a1804300563bd41ae83751e82392403188cd1d2a1b9c7e180fb00123c2a021c02900f63cfc02e926b1dea3d1403d8f3f026e3d041b780431c9104de03d878e81731b8433e833f002604da03dd08501823d14724807b030d02ae060839107320a3c74a40a9a10a392203dc02b02ce23c474a4043805601ec7e180fb13763c2a014c0291e8e010c7a2843f015202e479f82311e8202ac10c8e94846300ac1b28e49290e19743818231074a3d0c9eb83870a960e447a583d30ee5086601480b91e7e02a47a380431e8a10fc01582191e820d9472494870cb21c1424a823189ce3d241f784da843302e40148043067a0de40b38fb4817300a47a380431e8a10fc193831f06de0d5c7248f410172085e0158c530cb21c1403184951e86139c4198f488153010c015912901523d040b48b5906de0c7c72482971d2a018c0b5c38d1e8505a60608186815723740238399087502a68948f45087e00ac060836506ae392479f8b590082521c1c3828f0caa3d0c3ff86db015100a60218f45087e030422a8f3f01560e4401480c59fa63922014c02b0082521c32a86db0052281a055c4551e7e010c7a2843f00560d847a082f1018a04e472480410156521a09cc0c11fa5031622a8f3f073202e614b8e94816b521c1c982f301574ba432a404386ce010c7a180ab1e7e0bcc21f802b1f2a05b474a8047072e0c6436c86df0dc219744668c531e820d7c72440ab805613745b48f488087479c021877a81530bcc18c4045998a06bc74e4043808601141d9915a80c75214629404580563cfc321843321aa26ec8c18f491e163bd473d88e080870e4421f802b06e611547248f3f00820d6c7a080290dbe197462990ab1d2a03748ae8f38805702a472480ab05ca3d1c0a78ecb212200ac7a280c100c6103405a8043011e1faa021c0451e7202a472480ab00563d14031840d018202d43798f37044e13dc7a484e51e8e053c76580431d2a035c0328f0b07ae3d0c2d68f1c816b00ac7a2806309ee3d2420984e5008a3ce40548e4901560b947a3814f1d96460c84880ff00863a5406b80651e7a1a0c5ba822b0169018e6d780c100563d140218e950152392405582e51e8e053c76580451e72018c8c190910c2a03fc0c3815d1e1602e479e8b6f0d261ec479b898b20e644a47a592091e222cb409c40b9815239240558f47029e3b2c06082e5030e05747858169031a460c84880ff00863a5401d80d700563d1416f87e11e863e747a4835306822cac79f4063883e061c0b485c8808b02a472480ab1e8e053c765802b1e8a03046d78045083e17348cf8186808b00ac7a280c11b5e0114209840d0efa018c0158f4509ee3d2427280a91c9202ac1728f47029e3b2c8c1909101fe010c74a80d700ca3cf43418b75046202d606283871e160f5c7a140458152392405582e51e8e053c76591832122185407f80431d2a035c0158f450182451479e8b6f0f621df44c58f37225201149048f10815f04a4092810508b1010e02181671d9602a4724814f1e8e02ae01583711e8902a601583751e89010e0158f45018243ec724818709fa3d1c172814f06da3b2a015c02b008643ec7244043808602a401580c1030e13e425f8f47051e2052021c0a900863d041e7802b02d6139405a80af015602a405a80af017236bc01581730c5e086410b8f39165a512c4e941c3894e04a205ac16b09ca02a40218f41079e00ac6d781731c92037c05a80ab815650c41c8805908023cfc38082f1263d02d66d7802b015205cc72480df00863d041e7806b043218bc1088217016905ce0718fab0dc905ae06081870153010c7a083cf00d600ac6d7816702be05ac7658f0b01f2) (ReplayFast.packedGroup 6 0x1dd411481eb0559012656d81b11942417c48482b320d62ef2021c043167e2cf459b839d037a0afc4aa8823166a209424985d7023618847c58f27023204543b785090a0e0dc49478f2507f63f92021cb3f073a06f40218049057e16447934049967e2cdc1ce85d71cc22cc2021c4a1166100ae25f84c10af900a671c8f0703de3c22009c5990b2e2c2a000c0010f1e010c7a380291d96004c724803d000201547a1802b088e02d409b404386c20002009c365000300041ba8e4900523b2c01e8001008601547a18f4105ea01ac045802b1b5e018c46680b11d2a1bac0af865d1e1601fc71e80f901ba18fc79c81ad20c23c4402b87e88003004c74a8f450002013406f8048809b01547a18f41119a1bac32e80131d2a00040148ecb005638f4024c69f1c91010e7a080551e8600a4765802b00923d140218fb51c9200f406f8102808701247a28f4100aa3d0c6d784e50086013474a80db072a3e9a026c0e302e60eec78c404380923d1402a8f431e820f540218e48809300040b484f71e92013402a8f43005645ac0248f0a809b01340b484f7018200040c2802909fa24d427d8ecb2772471c5ba86150f26395416982df084a3dfc7c088c2808701547a180291d9600ac01e80df008642ac79f865d0e0610041c8839511b23a52026c02b12550126259892c8003000477a80551e863d0446680291d9603dc02a8f4305ea0f5401580c10dc61b9c3778fc307064c4407d948b1e923c2c79e808f09e20b1493e400180523b2c77a80551e863d041ea802b072200047a280591e7e0e5c74a804d1c92012489386e70dd63f0c32e887b203d01360148ecb01ee01547a183d50056013446883731e163d1c0b89113017219da02ccef500023d147a080591d2a02a402a8f430056018a02ccef500023d1402a8f431e820f540148ecb005636bc074815f1e1605c402c8f3906d2392401e80dd215602e4329405981d201643f4906080030e440148ecb01ee01547a18f4105ea01ac045802b01820e541c98e951e7e016492288d11e1605c403d80e11e7208241098f371e2200040c9911a80f705c40148ecb01ee3d0402a8f4300f619fc340868d134a055c11284b31e9216c41f98f4b045a08cc79c82091e6d01ee0b880291d9600ac80f406f83263f2a02ac05506e201547a28a07005601bc79f80bb1c92521c32e87030ca61b8432b80df00ca02ac03d8e9500aa16cc0798ef50286503c00e8f0b010e04e40ba811e82730f3c04980c10cde089406983ed1e960cdc2cd822d1e6e152479c8391246103ce02a80ab01e600ac0378f3f01763924a4386530cfa4c4408fc1db1e9103ce0148ecb01ea03dc28840ab80de3cfc01580ab0ca6521c05d8e48815701bc79f80550dc219f446e8f4108ce02ac7a440bb854601ee02a807b06e6004a03dc07b012a01bc79f80550056392406b80bb08ce3d240558fc301e502ee724806f1e7e01540148ecb00563d044d486530dc219f489380bb11aa407c1e2407b80aa01bc08f801306e601ea08fc06f1e7e01540148ecb0056503c77a80f703b63d2409c81671e82235408f416786b6015209cc055281e3bd40ed8f4900523b2c07b806f1e7e00ac7a28a07079e047e98886870dd6449a037c36b00ab01bc02a811f06b23cfa08fc06f02ce3c2c0b58f4900523b2c07c81391d2a3d1c01591130cee19f458f816c80ab05ac7a48f471e8201bc0148ecb02ce3c2c07c802b00aa27fa037c16b1e92059c78581391d2a3d1c1bd811f1e8a0ea40378f4082db1a7c77a416ba74a04e474a83b1075e28b20b3c1671e8a3d1c09c8e9502d63d241f592c31e7e00a4765802b02da3bd407b91130cee1b8446e8fcf1e8105b60b58f4907d6024c0608107211e09ec3f58f4e82d704e474a815f02723a541bd81671e8a047c7a384e7099600a476580e3075a0ebc79f9459088e13fc526411f9c92037c08f41678272192c74a4139827239240158f471f9e3d0462986590e0a195436d86530dc200a476580131f323cfc22382f1224e4d4424b831d07ba1aba09cc3750025047e7a38f4300523b2c724803d005604e47a284e707a242aca5686530cba1b843818401072205ac0b3811e82d71b847a183e907da3d047a585990d65059e7a381391e8a139c72483d1005600a4765803d2156197438189dc827300a47658e49007a00ac09c90ab0ca61b847cc811f823e3cfa09ccdaf04e1047e47083871e81040ea4290aa8027004c724802b0ec5004e1b78f451e7e00ac4788e4900523b2c0098f472642040a009d1650cc619ec06d84472226004c1b140c5879e0e6410540ab80523b2c015846f11ca3bd203dc0291d963c2c72480d700563cfc478811f0dae3d12037c0291d9603e40158f991e7e015647090392225010ea4390bd074900a6014804300de3cfc0628ef501fe01547a280ab00f64d0c724816702d5015602a877a818b01547a080c5026f0d747a240c58272392406281011e1601bc79f802b290e194c33e80fa818b26ec78581371e8e00a4272802b018203ec3438fc30e2a196424a843f018a010c0158c5302d74ff474a405580de04dc7a38043005213940158055087e12f422c810502d63bd424a87110cfa03ec3c1416b80520154037807b825e460a02ac055018200a409b806f067a104c7e9837880ab0304021828f1d2a01ec7a2833d0052)))) (q (q (ReplayFast.packedGroup 6 0x18747c6876f0eda1ccc1428520800f0ccc43881af0c32067c24583a7123e09ec82c820108d200ac715841f040a16242e88183000e112a015c33310e218640cf86450a0a0cdc0158324866f06ac99c4333866618640cf892b12060e9a199c333051a124444e889915ae19142b78ebd123a165c8ec86511efe08ac12984d309aa45da199c6450c3215bc75e8bcf0c0618743ba8743066e12441998ad6866f18642b78ebd179e180c30e87750e86033c199d42f0aca2182192d01d0eda3dec3ba864d0c32067c2458597172616ec26583f709fd0c663ee8b8103e207bc75c401587b2053400a42f99332123c62542b9886616ba0b6c58502da012415c856b17b50ae65d783110a521cec363850302e2046c4b9417185161774725416d97422c840348be1155a15ac0d88bdb144217ec5ee925d0e621cf4405925317be2ebc2ca828f17a105ae0d8905e81873a6c07080d91c4502c60b591dd205e030c80e876d1ef606bc13d85a3016215a44df416b818606bc13d91dd205e1ccc2ff816d02d6241c80e8771016210741be856902e105ae058816d01864774399925d035605ac2be416d9246139417b40c389ca030c17b89230187030c2b780b08187030c4cb87131379030e05880c304fe05ae80e876d1ef6162430c84e5124e09949e7892d125e177a061c58909ca40743b689bd1ef624c44c3880b04ca217c2ef40b18bfe139415c901d0eea1db43268f7b05f2165c8ec93ad0c6a16ec12782d307ee05ac058899712fa24c2058c2b905f240743ba864d0eda3dec2cb8b930b76139c05884e502d6030c2c7816c85f30ae42ff89d50a0a43c406740b1930e1e8c05842b989ca40743ba876d0c9a3dec15c82f90b2e4eb4759816b0632249a15cc2b9064a40743b6833304f64f6c0a989c3287e13341d189df137210a408a4333a03a1db47bd87750c9a13942cb93ad1d6605ac18c892c864b40743b68f7b0eea19342ff879d0f4225ec2cb91d91726167431a85bb01c208ac2689176857340743b686c91ef61dd432687430572477481785ff09ca0be413b859723562e4c9d685bd0c6a4eac2dd84d104564b7c0b5887506320c762b28932863309fc4c942f993860ae6266901d0eda3dec5c989670e26267413f8936815f02bc23041cd8666000a0dfc11b13d9033e4a6893d124224ec17c8947019e0ae44a485f707ce24fc0e681bf1281073615c89490fe215ac0e6894a837f248415c8949127a24ec17c8947019e17dc1f3893f02961d642b9856b02023474433894a819f0ae44a4879712a206bc9ed905902b2033c100893f128606fc119894085f324840c0893c85730ae4490890312750ae62b88951128e15944a582b90ade040215cd3df099a25120e6c94302020e442818595039a251c68e90b506fa25120e6c12f0616025c4a2410193f601d603a8101039a2c5458482f9022640743b7824d136e2b020e6c1cd06322aba0e6cafb02022c2403a82b9039a2b8c2628b110a0a181c1468ad3160613341be929521be387c57841cd80ea040417c81130c0e09dc5848ad306222c4428282b315f5040655182f902262c445608101155e09dc30381cd0356430435f87171622163403a8ad305722c0c8aa8afb27ca2b8a0e6cb110b1a0ae403a8ad31606000c58a856322aa2c3457d8ae30a161334215837d2299040603a8ad305722c0c0858afb0e262c5203ac4c705f20ae403a87d11efa456c2fb8b09162a06bc56093db020200240e642f985f22bc218cc10b15810be617c881b13f50bee2fd87d085f30ae4571894f023613ba17ac32d115106a628d81a885e74a34726420584ca0812172d1311dc10b7624e8ece818b011c06242b9958206044fd42b3885649bc90c42ad807e3c8c41c42a3a6ba056a147c50b24b509ce169808c84e305a40ed40a98e121c64054424b936e4ce2119c4330fa508c612f824a84330cb42c685f90c5e1f944b1885b0a66215c44185e904320aec10bc8f514ce114c10b421985b604e210bc4c911ea4244a014213836214a4932828a8413073c9bb41db9c6e1ccc3ac87311ef616649ad80b327824d5c2de41c3839e0004041d361010506b62cc8ff081b7036c08441a781ae47fc740419383622bf20b9c9d7036225420b8c76d1ef61dbc81785a3133102c62ff861b0eda3dec2ce876f205e1ccc92e80b107562e4c21883ff032613445b0416d8c421dbc39989b724b905ae17b892282d31a6c47b8e3682cf0cb425e91cd094e016c05741579f2e278209cc27b0d6d04de74c90d50ba1047e16482cd050651aa08cc4f909e6112a08ac5f90b9d040e91593830cd903e63e78d9881ef205c4b040f38c5e03a62f382c881c734ac0be8d44819f069c0ff809e8103165c263858f010103060d58804817739544d040b983fe0b7416640b585a64482058c5970e5502ae0e78000815310ac067407b8c0225fc29e4063860611fa009c01321bd016604e821e809301642b9806300f6327c0248c0280f715c402c40638ad6016602c8c9f194e01340348c0280b3329c56d804d177a180c30e87750e86328c43a8565194101366018ca7194601349ed8a4d064a17e44d38c9f00ab141499c404d99460a3445188a5194a40748ec85970eea19447bf864d02f608ac2dd83d101c245da024cca11146229465285990092329ca118f7f27be40747f886af02f6) (ReplayFast.packedGroup 6 0x4a9400e815b254a02e416585b101a609d40028183070e2e64625817118e50436015857105ce183480685f7254a0432030c02b05ce00ac2b881bd201a0814094860d0bee4a94109831906ca043202bd00d0056081403b812902d215c430685f700c20d4c9528057021a0d941a587b7063104365be801d0219015e2b8860d201a4d7402b810d906a17cc7bc82ca80af15c430685f706ae0d7402b85f308e627341654057852606ac0ce8f77038209d402b828b000a1b0c1c387371732243c520406180560b9c0158571037a403410285730c1a17dc952810d00c20b2c8b5821306320d943b3421385d600aa030c5f30be20a0c140883506ca0d5c1a483190f963224030410d805615c40de900d040a183416682c9021a17cc41a836505d60c62102cf75108e15e20b4c5710ae601dc806811302d2473ca3e816d03a6082495141698ae215cc03b900d06160814a3e816d2546230c0b4420580564034306835706ce0dbc03b85730ae2081408985f7087e10cc8948f2d185e18b4a0e891304260bac46c82232665084e03b802b04260bac12d42138bee18641098e411c8a390c46686e30cc222d446c8e1c8427053c24b87050cb238f406a8fa0840b044c0d5935d040a10cc1a091ce840b51f40b681d3064a4a8a0b6c9250236286a09dc1b106220a2c36186c50e6e12da03bc5730ad601dc09d8135201a15c4142816d040a084c0c08d02842715c48068285026a05b41028ca918e6274408d83fb091e21046774205a01a0a140d8820512ee2f045d9811b062207360e685dd042508168068285040a312c0c0804919620fec148c1b1250108160d882050236266418885290e721bec0c089c9073626fc1be89d8840b09dc0d8821321820c443618737268905c6109831118d60be4948416d97ce276c68b8cb30362046c2ab8c38826b17dc09a413b80ee04ec2b8856b19a2336c0d8816d18b2020466c416d99b24a040c083fb199104ee03b856b16cd04ce0d88b6480ef15cc015900d00ee188c2b88133050a04ec5948b5d1712259c0e7811b0a0620a486081710d7d04ee2b9857100ee403409982850bee04ec0b68571040a142c5c34205a01a00ac2b88b23039e09dc304862302e21c94148829502620814214859921d10a4636787430b3250b2102d00d00560a142b88b570c4617dc24184cb03022dec3e8848f0faa2d220b8c2770c121b243919421052a14fc21481310aa905b628181b126de082439d8b1b0d8e046c0b883e7163104ee4a9820912c104ce5b58b1d04122d9203bc573201a17dc2b8816d050a081409d925300ee06c44d58bc50c1209dc0e7836280ef06c4281807712f62edc08d890f24ca05c203bc53500ee4d1c4ef816880ef073c13b86090362140c08d824d2182460435286cb0e7e1b0c032807703e60a54148869b0a7e1cdc115813307ba081c44b904c827740345f2835918ee073c68d813b06fa33ca102d00d005605b414285710c46081410486090b320d6419b89970302271c4de83fb27090cde1ac859906d231240c0833700910da61ac8277023606042cc81cf0c120da4285813b020643a42588ce50ab631821b4cd0518ea33c424783fb10810d662fb9252840b40341028bbf201a17dc1ac925317610d668068975023606045ec848f07f621045e942058a064dbc3988723201a1c8491b84cb067a22ba0b6c5710ae640341028359179206c4390818102da13345e34359a01a15cc2b8820504120d642858cd286b340342b982050b3217dc104925318ae06041ac42058c0a2f3446788cb137233541028277039e140c0d8842906d209348c086a50d961cfc03b81f305220a5429e822b02ee169c82643698226046c1c08c9086c7243c398873b0d921aa4363829503ea0d7e0a490c086b3156c6634355a1f643cc111401d806200747f787ca86a70b9c01542858c1a0a121a0c35710690cde0e7860907f6156c12b85db0eb61d8436687350e5a0a542a08131067a12042764285a33210cc1c08357057100ae2b982850056182c926900d0202070c5e64333a6ba4822142c57100560a14926900d155605ac5e442858056182c926900d038627bc806860b005615c40e18285249a2bac2fb83e716a251741fd8ac6850b00ac305924d201a070c574818113dd00ae2b8802b0c164934576402b8c1649348068bcb050a06c401590c10d861cdc92e860b249a3362142c60b249a334208cc1190ba10736188940709c100ae0158627022617ac305924d039a32341c08a5e839b4934305802b023626d2015c285039a49342b985710056322c56b820919210c960e78908805715c42b981cd0c4e044c2fe85eb249a0e0436a911f08ba0c2c5318333198e00ac62b42858236073431385fd249a15cc1428325088a26e4199c59902d2202440681da864b09dc14488de850b15c492689b2840b2bc497a8cd4839b0734926900d17764934806811b12dd073608986270bd6182c80683811446189c2f58113201a447c36a83810ae617f49268a21144e2eb4015c59907f621747f14007800e00ac102841909160734196861916da3d340db81b9098a0c549458458840b001c1428205097a4ada102c48b039a08140b342858056304c015818114b900ae0158819182e0604530420583022cc2015c505000e122c10284c5005508167a68505000e122c25e802b8bfe)) (q (ReplayFast.packedGroup 6 0x22474b92cb09be3abc3188eac82734b1c1c54125a31a229a05cc0a3010e022c05c87f10ada0494448888f111a46ec38e874523362252092c873010e022c042812511ae01248c6831123c104964358087011602148dd871d0df21d141cf919b062222c205cc881014621b40458125010e022c042919501721bd48ce88e2824b22547a9888c819303240928135895a0012056c0ad164d04963f681810193032409287c5019204944758139116e04d446941398236123c8dc41358192049401b884a824b049409a80050956129444e41358116021c8c6871d0df21c6c3858005091617dc04283130f221f443d2818b232a1ecc2b787c0824b001425288ba824302b48aa40c9920a235c002848b117e127c02491eb0f5d02e60458085011246fc8ca40979ade359c2dc8d7480c70b7c0694037806e006c3558eb51c423f1c26f4037812e00dc2c48ed922aa207201bc063006e0cb42ba40aba142088a04bc037065a025c460858900360cbc18f849d086602ac1c0823302421e34100802d1c8e002411840ab80c628f400d80cc812f006c01b832d00c60c2c89480cd188203446218bfd186e309c2ca80968107026c51a4063893a006c0029416806f2d6476e80371d42018c5ac8754806f127400e8b591d42018c7e881ab02263e5400d82dd086644a42fd81d90576020c83d875f00da0d4407887ff0a5617d42fe80ab0d8e1de430e803701a102ae8608a1880c72d64097818900c62d64894857d00360b7424e801d04ca08642ba40639f2a18b48948ea1052e088a01bcad501562ee2016c0370f1a51b200dc01b0bf609ec08a802d0c2a10cc3fc402d9d422d6402d8eab08c61274219883b21fd008600d811504f6185421985fb05263dda00dc11504f6185421985fb0036008401685f4804300845ac84330ea60c7c0928121006e006c08a802f04f618542fd81a5059e058c11085cb0435006e0108b59063e10cc3a98125024209ec355801b006e077405c401b803603241954021824a1274219802108b220840b24021824a127408a827b0c2a10cc2fd84bd08ae3aac14c81350a3a008418280631f3621649db4135893a10cc87f834d0d563e6c7e68378824b1274894811504f6185421985fb248205a47508eab070218b4197813512c61f9c0ce401b893a44a408a827b0c2a10cc2fd801b1d5604949208169070218b40ce41258bf6185413d843300360454755802d08c608cc0d28b7f005e15d200dc49d086643fc09f827b0bf647d44b28139003608cc9e993da8037127421990ff027e1aac00d80cb20b6049209cd2411d4218b41978963006d044630a813f02220b14158411588661854533832d093a21945ac81152276500a08ac32d16b205c413d8eab0a2e10cc08a858d005e185444188b3027105c613d8eab0a2e10cc08a802f0c2a44a4196886527de2d6429588770ade000c10b8188805f05c419681a91e5a05c424f8433104209ec0b280050c2a17ec82e9115202e46140178795034a0d5c242909d059105960b28124835305c413d8615086617ec31684c3098a3aac82e856b033b14747bb801f0ded05c624f827b0c2a46648e790171d5615c423185470a8a427409c4169863e3a8209ac36b0c2a04fc09a4165827e1854735813586ae4b82086c5d305ed035602f805106f102e6308834d003e06a428c856922cd0186754908d00c219e417640779ad218ba030c0050575015e3bf91648057065c7414005800a00740308057005617dc1f34057800a007402b80618ae22baa02bc01d000a2b1c067805715ae40345558aef00c209dc188811b0a0a18241598ae680c315ac5764057800a00748068aab04ee00ac2b981010ad615c45768aeb0c12015c5638aef0a06165403092cd0616025c573406188521d045738749051d015e002801d005640647c98a96805700144f7801d800a00742b880cf0056403402b8efd13ce27b44fa82770ad627dc304850313ca163c9da89f113e610ac937831280af44a4094402b8ad600ac02b857302020fec4f540578ae215cc08089f713ea27ac4f885031eda27e2015c02b13e640344c289ec805715cc4f58571201a04042b589e70f921f344fa89f70622076a014c2070bb2138200ec005003a04d40c080cf00522b2c580811b15ea10ac150857115fd00a680682850302012200ec0050bee13943e885730202403414285710ad6033c014848f15be2b74562850307f60072014c5730ae2040480682850ad6033c01483fb158a2aa45668057159d00a62b8856b019e00a408d802b160e2b3c73b8505161500ae067900d00562aa456680578a062b24189842b28421c1a015c11b1306210457b40298ae615c480682850ad62b7456f850302022b1400ecae11eda2b62002c56b201a01dc002857114be297450e8209002b15cc531400582d20014894801d052e4034015860d000a10cc03b8169003a0ae41ab8f7302ca18b489481d906960e244c881e506ba0d942b88755087e17dc30c82e705d6424412d822309123e8406a8057002a00a40d88b48805300a40308e311c86391471d876b1c7d01860a68eef03de3bc202bc49701ee1c4438280290cfa196407d8e3118a63a1a00ec4330ae21834015900d239e0d5c1b7883505d600c49ae81e5063100160158077025205a42b8860d0bee015c030810d06ae0d741a4834b05ce) (q (ReplayFast.packedGroup 6 0x514034825d1ea217e42fb85fb0fb20aec1b6885f0392379a11fc0f303ce178c134875d28ee164c2f38f7f05a60b22079c56903cd039e0798383071206d431481e70bc608fc073876920da51da079c383071206d413581e70c56178c31480f328764b2ca3b43898bee0adc2fc81bd073a36621c1c5e10bce17dc1c0823f047a2a421c0c979036a3fca0f3c5f90bee079c2ba43738bf625621b4c37106d60d841b4436d8c5617e42fd8629254604a403b43699bc237947738dde86c7166454441e783ce03b42f085f70bca0ddc1b284850e9642540ec43598f9e358a130c5c700ed079e0f382610bee06d42fc81bd0d2e0afc3e780ef0bc2179c90082a9019909860da81e706a6079c2f085e704c20ba41544261836a098491e43538bee17e40de82bb1a72366400087cf03da01a454e41e786a608f40f381e3249200c4250823d036a416417b93f886a708f40da81e3003e00c491e85fb02560762056c48f099a02b21a8c749069310aca1541c38a6a070a0ced1d90b2e3e3c127819c8683165c19bc7490f0e1ef2195c0d904a90c9682e83c68633217452d4305a66e029217fc76d1ef61dbc8178a370b4628e2133c2672925091e12393910b6909f660a8aed04fa17dc66c82ff19920c1466881b124ba1ccc52f875907ce31649d68cdb1016323465f8e530de10c162b8827c85ff04d413ec2ff04fa334217fcb6705fe33242fc858d12b6297a17fc0d104fa33445b3901d0eea297c326827f18b215bc66d93ad19b109f6068901d0ede1ccc57681b124ba33620b8c171180e15946028209181a40743b7873304fa3022104c30502e30bfc605831902e2301410485711819081e07083d1040d082610482ff18163dfc169827b0592170460443198b2a30220b8c2ff1816147c29a8325063205c4559432585fe302c3028599245e23ec559431985fe302c2cc8319064a16ea18cc2ff1816166418c85bd064b1d6439993bd15650c661e8817b04120a34431822b01c20c568ba820680f71664281828d203a01ec9ef81ad28463dfc3ba88390e86193434e92370b4a0f3c070825a841303346068571180a08240d78c0c84130824182c56b180d08266028b9b05fe302c1048ab285ff0bfc2b78c0485ff0bfc6048573181a301c0d7941b0ede1db48178f7b11dd09f613e925c85ff30242b08c050a0a159c13e9339181909f60d88ab2836f215c0db827c85f34f6c317810f28d50b7e2f98275229e117a042c0851e010b760428e8a8573021474442b3810a18ea0cac08503290036042800c8547021426b42a1810a534a14cc08511cd0a46042903e850b02144ae4281810a4b7a138c0852409096e0429234846702148634219810a18fa10bc0850ce902fe04280be84270214376420d810a19ba103c0850ce50816042864083b7021435a41d9a202379a0b2c9a302c9073618881b10399040e0e78102835312a400241a585464f6a0cec1f71085062e1db83c083130a7c87c417392ae15d20b8cc050e42301a02acc95036205c464e8055193105c664a85f702e6012452583e702e105ce2568005180105c664c8ad909ca16dc1488049188a0fec64d416987ca034a0abcd711a5605346b04121951a165c545408b93c2055c4cf808b13c604844e78b4d1389022e0458121101624e20abc08b279e24e40ab89d713c62784040896882af24e413f8968811724e44b4808b02d209fc0ab416981160dec4c787c702e200440b481f725060974203416982e2022c1bd816913c6275c00883f70242273c4f089c507564a6c7db417182ae022a0b4c98f01160dec0ab82650b12131c05181e922d202ac97f408b82e2278c0b481f712d226b44f080cf127215bc4eb918f03621d24397808b244905c60b48969127227840fb80cf02e6275c13f817082e7463c8f193be82e327842db81f70242273c4cf8e270b024fdc12b416982d205cc09089cf131e25a40b481ab16fe278c2c68221043a0254127893904fe267c8ca86fb0ec239ba0b4c96902d224e44f0898f0242273c0b8826513c63d4c4e241718b1a17e4830821e82d325a44f089d7131e24e40b48e27146505a62c48b7f04ca20fc10f815f1fb504962b280d08243263c0c089388193021413840ad815220ac39391ae81170c2c188938b133d022626785a70ca1021e0d88100810b02b4042861d0bfe02b2042c1690ede40bc0648171121a1dbc38c80ad010e022c0908089010a01a409288da810b022c042905927b608340de935d05263d6c6ad82ff02b502263b78719205e02b4044818900d10226043808911b6242c9e788911f06176492b4189824240bc8cd93db108a4d743f8815a824340bc38c80ad010e022c090919b11c605148c693cf1161048605680870116236c8c688a7279e04842be41718ede40bc2b7808b0112246c2c1850b0f7103260b8876f0e3221140c480c911f9062638c87e282e34da4056416982d22204045808902e21dbc81791c310f905c680e80ac82d305c40c4816910e506260d587d7015a000c13f882482e321f40b8856f10e505c692e91e3233505a60d887fa8193021c04588e3231a12e445888c90996006c31e40ad815a03243eb40b9894e0c52056c0c9110a032405680b882c7183c40f41398236012205cc8250b0a04e496380b9010a022c55280891d2e0b14753816302c244520b1c0850116) (ReplayFast.packedGroup 6 0x15c6a940919b1a374a03fc05f1b8501de1b880770bc217dc2f2807f07c60f94206847f0122001c66280271b4d0246071807f07ca17842f283e1081a0f8c23f821701ba01dc6d28e031c1600fc0f882d080ff01dc2fc85f700fe36941ae823b0ae901fe071809100ee002c079835d06ce012c04981c7017a194c03f8d9728aa364a03fc00b03ce36b40f6807e817b002c370904503d602f40f8949701da4d446d941eb8016365c6c98d9503de412205ecdd11b5a373c17881ed0179024e03b809101c603cc1ae83670096024c0e3c0f10de5024e1248367001618a410e80930ca6050431585f90bee18a42d887cf038e010a0f3c1f11059024e12483670dc2024c0f38dc526a2371a049cd9f1b3a51144708da11b4e024c29641e78dc2002c0f38dd126a2373a0f3c1f101ba089ca25807c81e714d405540e38bee17e407185350ae9038e1ae8d3f06ce34f403b8d31001634dc0718d3326a207ac98c40e380ee34c4048800b0bf217dc31480e3082634e4038829b043a03cc15b40e3812217dc2fc857500ee34c46a285e5004e038c87f909d1a7103b60058dd1292e36d2048c371015614d403b835d012234c46cf8da506ce012c6ce80ed0283002c6cb80dd0bee51548558d93029a366415d829f1aed035e0bd83db03922382048c0ab0016024469b8d3b028207ac06b8d32828302441b38d3d01560d7469f800b1a6e14d40a08d33292e1a8c3759350828334ec06bc54d1a923e743188d4681230d740558535001600fc06b8dd11bde07c406e822b00fa194c82294971b6a1534703826d03ce371c7028091048614b206bc367007e02ac1ae823b0a6a002c06b8dcf03e2037403e86530dc24114a4b8db30a9a1acc6ff40d78a6a002c178823d1b9a08fc0f68dcb1b5a15346ed814101ae01b4110414184720f7400582dd22e205dc0a78d7b1ace03fc0a0423f807e14d4005807f0ca61b848228347017a0f746d6854d1bb501fe005807d00fe035c0a7806d1acd08f6178803f0a6a07c406e807d0ca61b841a1423b8a6a002c6a28dd71c060d9c01f81f101ba37ec03e82f10ca61b84822834707ba385c2a68dbb017b064405e4237998632e2110c17d1acd085e00585f71bae37640038cc4836b06d46ed41e782f60f7c14241e39a7a34fc69894571a6506d60058dcf1ba2365ca2b8dac81af002c06e80d71aa502ae2fc85f70ae9012e0778d3d009634c203bc0ab06ba01dc0da41df801617e43148197053e50ec0c2c83f037901de03b85f90bee17ec1b8925126ba15d429a818502620aec15f9209051a078c2f085e705ce077c29641e3826252a40f18157078635ca0f1c149078605f470a41858bf217ec19985f70bf201dc2ba853503c635ac6b080410576002c6b3828d053e06146b241e38bee17e42ba935d06e217940f181431f3a507a0f1c5f70bf6179487f8d891b02111c0a78007135906d61b881b51a8907762fc85fb066506d62fc85fb02fa0ccc695407780ee377c055c05f001617e42fd8629037a0a4c8bc833b076a02aa03bc00b0bf217dc6e58d39008215d41ae83710a6a37846f3807700025154076c6530dc24d4203bc00b1b9603743158629220a03b46f5807707ba053c8b8418583de08a4a6b945481f32b941888ad481e7113c3e740ef808200fc6ce40ed80b6370a073cdf300e2379a013c5f90bee17ec45081b11cba335a005c00b049e18ac2fc85e10bce17dc2fd8629004e04a407382eb05d208fc03b82a905563954076823d028600c49ae81e31b3215a407990790862074a073c0ef0309036e01f8368804f039c01380ef001617dc15f949d031a426c6f580db1aaa110c34b80f31bce0d841b88de11bca037c11b8001047a0e02079c5f90bee17ec079808b019e06c443840db8bee0afc2fd80db123e379a06dc4e506c20dc41b584f51222379406d8dde81e718ac314814d029e35f48c1807681cf002c2fb85fb05d6039a013c00b0c5617dc2fd86291faa0dbc1bb836506ea421487d83c9100e009c07982eb115a379a079c5f7057e450ca478fd91bcd009e2fc85f70c52022c07b8145036a009c11040ed8bf604a431585f70c5201dc69c8e5501da3f5487d805306ea0f242be40e7830222b420840458bf217dc022400b81ce17842f380f3001603e484041c98dd6085a0e3c2f3028903e617480e6801703cc07385e701f2079c2a980f30bf618a414f813f1bc2071c6cc800b1b8648246aa805f03b2377c1b893211bc9071e0d580f3054a039c14f80ef03ce15346f58ddd027e071c0ee823d0bee17ec314856904de258c3db87d91f8e18c404f8de9028a11ac6f3823b0b2e3c5a0e3c1e701e6077411e81c701ce093c2fc85f704820a7c09f808b019e07240d881ab01ee1ed41b6809f0289090607980e70bce03e20e4c08b210e033a07cc2eb05d2474a07ac5f90bee06f407c40f38bf203d40de80f32126039c2fb85fb057636643e780f700d22d5c2488de706ee0d4c11e80ef0f7d03d62fb80f5057642141bb81d881eb09841e581e7069a0724073826304ba3d4429a862b0bf2178c2f085f70bf618a42f282bb0116378469c823f068a1b8c34682e91bba03d46be90ff263a0524274867107d6090403b876927da3b5c19c40f5a2d6423c6c880f5226509860738f510f6d08fe31585f90bee17ec314812904c107260738263047e))))) (q (q (q (ReplayFast.packedGroup 6 0x362c0cf8de908fe0aec0be8189051a04fc6b98dbd24120ab46d3403f89ce0f4486d802a807b03bc01e803b007e0dac6b1806d1a9d00ae0158077001602ac29a807f0122015c69b8dc11b5a226c82490450ca6002c2fc85fb0ab201f46cb8039007a4d740958d6680af024403f80ab0a6a00ac03b800b0bf218a402b81bd107e063c049889b012a36e4114946129290256005889b0c5217e40de883f031e007c9ae81010a6a17ec04a807d007a04ac6b28097086e152c6b640958ca6196c82286bb292a09541138daa812701fc314800b0bf2015c0de883f031e087c0488101015614d401580771a8634cc2dc94951a921a8c2a586eb0125024603f80ab005601dc00585f90c5201bc0de821f012202546a18d331a7234d411480e10a6a17dc15d828d255a1a8c34e86eb0d7209642dc8d490a96024a04ac629001617e40de883f003e087c149935d0a6a17dc2fd8065113607bc6dc80011b56025419982bf1aca053c0a48dbb1af20dac1b082e7214636cc6da8db11b7a0f3c2d9817b10a5025629a85f7012a36cca4386530dc216cc6da854b069a0d846df8dbb0b72001c67140958bf217ec1ab8d8d1bc636d46db80a3219204b437580991ac9024603f8629001617e4015806f037a20fc0c7801f043e0a4c9ae80ab0a6a01dc2fd8dd51a6e37046d68dcb113602546e7915706d636346f18dd71ba6028c04890c9025a1bac6b380998cba38f204ac535001617dc02080951ba216cc374903305760a349564095845e002c1b08dd7012207e48554091801617e42fd814f0666359a03fc077001617dc03f8199212e45e401c805f00b602446ea8d371aa6373c6b3889b22ca0e6418d94ab1ba2053c1b08dd68123024403f819922f2016c02f8039212e02ac0158077001617dc061809503de36e46a88db31aca45941cc8669063652ac3818db5029e45bc2a583611c2d0256005807700fe425c061819922f2017c01c80ab0bee350c6948d3d22ca0e64334831b0e0634fc8b7854b1a91024603f909700ee06648bc805f00b600e4055802b001617dc0808091018602546a18d291a7a16e48b283991a920c6c2a58d3e812b02540d38d5c812b14d42dc80951b6637fc21b854b1be9025629a81fb0ca6195437086610b6645946af854b1ab102460058dd51a6e354c6e7819b03f501fe00580571b2e00ac6d681911a6e00fc03b889b1baa01bc05585350ab2194c82281d52932152c9078dd080af00ac0378101015614d403b800b0c5201fc0488d431a6616e4a4b8d490d46015c2a586eb0446024e69f94450b66429a048c0ab005601bc080807f0a6a01dc0058629113602446dc85b91b7e015c2a582231b6a156432986e1219216cc6db8d8d1b650246055802b00de040403f803f0a6a3c8ca4b407f8a6a00ac03b8d311b26368c21b85b91b3e152c6d4406f80de01fc69881ef1b2501fe0f8812680df002c69b8d9703da36b202bc0ab0a6a17e42fb8057005601dc005810100de34dc6cb8dad1136075c2ac87cf0c06194c358904525a501be29a85b900de34c46c98da9086e152c6cf406f81c217e42fb87cf1efe194411583d102f609c4699803f0541015e01580770016350c6dc8dd51b46226c0f78685292d00ae2fc85f7005615d2019c00b0bf218a40cb8184805700cc03b85f90aa600ac0de80571a8634c42a68d490b7220a45c440578aa600ac019807700ae15342fc81bd0a6a0dac037807f0b7236a40f8803f241e381a03fc5e10bee179408081f11b32369403f8485010f0a7c15d407f8bee17ec715406f9c2638046d1822d03e200fc0f386530cb61b8435d9445065638246c68d5c80af17e42a9802b037a00cc29a80770a9a015c0378e0080af012c0058077113614d402b8e071bfe36a42d990ed03cd015e11685b9020207c46cf80571b3900ae019853500ee002c2fc85f70c5217940158d430a9a35242dc8d39012201fc1b58d31043a3514043943b1a3e0a7c87f80068123350c2dc822d1a7e038469e80578b66412c374402b806601dc2fc806500ae38042a68e070b7204040f88de11b3e01fc015904703be37d46ac8def1b060e640bb829880af1534019853500ee17e402b806f012237fc02085b30dc61bac330865d22ca079c6af802b1b5102460058077113600cc29a85f90b7204040f880911b32377c01580c51aa902462fb82bb0b7217e414d829f012235dc6c0802b018a3532048c5f90122366c6f6802b2642355a048c22d00ca05dc318829905720b743238dfd07220bbc4198df680df002c44d85f71c2637e411682dd1bca0aec14d829f1be205dc6c34057801618a403f8223043a363402b8da31c1200fc75881e680af015c6d48e0d007e079c87690c880af50ec11685b9020207c46d08d990c8e01c414f8d9b02ee35da019c53500ee002c3148dd51a6e154c2a680df1ba2376c02b80331aa601bc10e943b1b9601c414f8dcd1af608e40bb82dd0c8e02446e7406f801601dc29a8d370aa637442a68ddb1baa00cc6a980df00ae365c7ab85f90bee010c3e781451b960e440498dcf1b1a374c8648fe90dc63704356806e8127019406f800b0bee16cc83187010576152414d829f0b3e37346bd8177041900ce0058dd501be015c6cb803f0bf217dc31480950446010c3e7814507220264019866280af002c2fc85f700fe370c0158dcf0072) (ReplayFast.packedGroup 6 0x375c7078041004e369401e81e7042a196c70586bb0342091c6e440278016375c01585690b6e18a42d48e9f1b750026005802b06ae17e42fd817d007e002401c80410096121c6b581bd26ba01fc9a64009807e05f4005802b06ae0d842b4889b0c52009c2fc85fb00c6194c33e8009037a4d742d4804500f24d3403f805b090d01fe051838680f300ac2db800b02ae359c6b78e591ac9002601f802b001618a42e885930ad2003426585f90bee00241238077843a01b632887ce801300fc0be802b06ae009c3158d631aee053407d8d8f070e00249c04063801617e42fd90ab029a055c6bd833303ce050201fc35706c2009c031817d0016226c2fc85fb007e1c0432b806d215601f40ab833300dd01b6015806d0095018e005802b0c52415c2e8403f801600ac44d85b7007e01b40228063005616dc0058dd50cce374a022c02b0b6e002c022406d8c5218ac1df817d001617e401c8041090e0a5c6b54067805616dc00580450016226c01585b700ee018e74f8db70cce36e201fc04b00de018c03b803f005616dc6c28db7029a01e2031c00b009600ac2db80459b9e3a7c6d9403f8016226c037807d0cba1c0c01585b700ee199c74f8db8804f0034015800b0c5211ec01385d1055e01b2013c00d08f600ac0058629083e06ca007c29d057500360068371001a00ac20f803f001617842fb85fb0bca018c23f800f008a019c2b483671142009c03f80911b9a18c46ed409180ca03740f780911b6a36cc6d8822b01ad0246005924900663c546ce8d9b01ae367a03fc00b1bb2369c0f78dbd249200ca033c02b0b8a0032022c00d0056171470a800f1be618c470b400f8bca1784031847f001a00ac207841f0846003c01f80650016019c2e2807f1c2a375c7018e1707be037411680451b1205e40e49126808b0a74022407f8bf617dc44f87eb0f3e0ada033c5e50bc2018c23f802b001a003c01f8067083e002c2fb85fb06ce22840138dcf03de36748238db280cf0d9c6fd406386ba0032007c02b001a003c03180f1083e0632031c40f083e002c07882ed0c5617842fd85e5030e49c4031814706e20d7423f400f8bc2179400780670905003e006802b001e00ac00685f70bf619ac6f3403f801a00ac2f085e5007e01fc6a28483001d01fe006802b0bee17ec335803f00cf00341ad931c807f003401f805786e2351201fc00b005617dc2fd862902fa34ac07f93f52412088c20f8576801f17dc2fd841f033d00360338d3900ce003402b8d2d001e35142378d3f00d6350c6a383d1007e17dc03f8d3d11ba418c15d829d053e024469d407f801e019c1b58d4480cf0034007802b001618a42e8889b00ce01fc00585f701260d841ab8dd71c2a379c6fd83d105760624020829d1b7602546f94093801617842f2847f06d6024c6f08ddf1b960bc4020830d03e207bc6cc91050001024e00585f705760a7414f80931bea373c6fe8ded1b660f3c115817b03de0652049c00b0082024c7028dd11bde36d41e8809582f608ac0f7828481270104032800b079e23741789063061a024c0488dd903de36f2049c00b1b6207bc6e64091801605ec12d820d045636b203fc00b113617dc7078e111bca11bc70083db06d60aec6fc829d053e449c6f88db920c6096a033c5e10bca1222006c00b00fe226c032802b00ae003c2db85f7001a375c6f38e0f1c2a362419482bb053e0f446f98dbb02f608ac033400d801601fc44d80650056015c2db85f70bf612bc27280911afa35ec6c38d8b057e0f4417384051afe1bf4115800c812317dc2fd84af0056002c2b486290ba217e40a3918302860a34018935d191e01bc0678091037e060415f80db0d2d02460058d631ace0ab46b2407f8056002c02b800f0b6e17dc2fd8d371a86351c6968d45007e0f441b08d3f00d612bca078d3909ca34bc194840502ea34ec37e822b042501de01585b70016375469b82151ba5015e09885e10bca1224007802b001618a42e885930bf2015c0d581bd26ba441403b85f70bf2335c005862919c228cc40281f7132a087c0ad80a30e5101de2fb81310b26002c2f085e720460b4c158808d019901b61f8911c80cf07bc0ed4057805615a42fb800f001617e42fd805715d62bcc56b85ff037627bc56381e9152d015e005802b00ce003c31485d100de49245af821d007a0dac02b8d311b46369c6cb8d951b3e367444d817907a228ac73c40578bf204ca01ec00b0841003e015800b0c52174431585e10bee17ec2f2848b09fe00f4098848303a215a4450802700ae36646d38d9700de05e478d924905362d7c78a8da307a203840078d9e80af122c2f085e5007a04c424185fb0c5613fc2fb802b001615a42fc86290ba206f4149906f06f203546f1848701463b6a01fc00b00ad00f6005803f007a015e44d80e11a6d00fe0158d87007e05f46b7403f81fe17ec595800b0c5617e42fb85fb0c5248249fa8de51b464e0411182bf028a1f3a01ec5fb007a351c69683d109ce05f469580ff16564fd469e81091a5100f60158057007e1c0432b869d0c56122c27f800b0bc217dc2fd85e5033e120c23f817d007a372c0ec948901fe482402081e71b3100f6015800b0c5217442fb82bb03120a3401e81dd1ace153c6b2403d805616dc037803d0d1d015e005862b091613fc31485d10bc217dc2fd85e51bb2)) (q (ReplayFast.packedGroup 6 0x46c9488ae68097009c0858c0e808f15ac61040458ae2009a006c597001900ae051858f267a104c1c24027804e00ac066827b004e40743b68f7b0ede40bc02385a3005630842b48044808f00ac61140458056308c0158c25004e00ac066901d0eda3dec3ba864d051a17fc8ec8b931156441c115817b10d2010616c86d3040d00fe3a980b88057009c005802b00d240743b78733007e01ec02080750362497467e40418002002c54d802b007e140c1258026807f00fc013802b203a1dbc3998041028a06ac92e8cfd0ad233da020c001008200fc013802b203a1dbc81787330bfe002c4838a9b19f901060138b97005500fe01f8a99004e00ac0058af9203a1dbc399925d010226da01fc02700562e5c013802b00d240743b7902f0a3e002c875905927b607dc10081ff02b20eac04f8c650296015401b8cc080570104015800b0302009c01f800b04fe01146328e4f0aca318a022c027007e01146748e4f0aca339a022c03f004e40743ba864d275a0fec2d2856519ed00fe00080270ade002c13f8003035616342ff8cfd12b633ac45c8c9b091a00fa020c00b03022dc467280270bfe0104679861d0eea1db43268f7b004e17fc0058cf1275a4764455910718c2093c16983f712f901060008ce5004e17fc0058a9b1016051464a81ab091a33c401fc61f023602c201ed01d0eda3dec3ba864d0bfe22ac8ec910716820b5c16a8280806712345a5402b8f76002a013c03319ea064c613800b004e06046764027804e319c0198cf5007a33fc0158d0107f64a02015cbd716f200cc67a802718ce002c3f88c9d26961cec363802b218100f667f802718ce00f468083fb00664a0467a403d80022de40058c2725ee00e60b093da806704940008b79001615bc680802718ce16344ad8ced07f633fc88387571ef61d6c39a8759205e2bf4a1788ef17ad009e000800b07ce3df467a401f897a05947b9400f80023e1a006c72f066d002e518800d001629c40078a69003e15ac535401f943e181c13b89f1277a06c40e7935f0e621cec36486c7125a0d7c14a400f800a287c4f8856314d618940e1400b94da003404d8a690ade29bc727800a801b28c40858a6d14e200345348a6d0bfe141487889f0801b40743b68f7b0ede40bc13d85a3001715945354009851a020a000c00d001618a400085fb210a00242e8800f003e122c2f085f70bca0d942428e2b02fa025a007c0010bc600341b285e10bee17e4005862906ea17442ba855f2042003c00f848b0c5643ec1e4822300860184227829f01e9007e006800b0c52007c6a58000803f007c00680010bf2178c2f085f706ee0d942ba855f010e379a00fc00d0002002c3148d4b001a009c70b800b1bae08b46c480010bf2178c2f085f70c520d941b783751c0637ec70785b901c215d408085350abe0b7481081771b4a039c0d8821d1711003600085f90c52003402881bd22f206647d4400d80020ddc00f817d001a000400585f90bee18a46d287cf21f6088a015c11b0115007e00090850c52002c00f8223001a17e42fb8358801b003400080eb001618ac2fc85f70c520d5487d8053057e39c4227402786ee000200fd0fb0001003e1b78000801b003400085e10bee17ec2f2836506ee379c0cf848503b203fca04400d801237942c980010c5617dc1b2837706de37846f384ff1bbe132c328808b264a43ec6aa400986ea000601c8033001200ac00585e10bee18a42f2800d0ba20dc4242800f001634e46e585e1006600242f2802b001618a42e88371090a00e400f80271bd600f4000400d801a00e4015856908f100e62f38039059500ce019800d0056002c3148e990ba100e6006802b001618a409b803f0072192c01c803f1b1a0034004837909424cda01fc00d00720fac0158a09266d00e600f800b008a011c01c806f009600fc44d807d0cba1c0c033403f8056011c01c804b003e01bc022800d011e00242db800b084605a42e28225170606d201cc02b007e011400f85b7001617e484b84870072016c02b837100823a7c6dd817d1ac9015e006802b001618a42e883f32185011e01f802b0ad200340058629008d011601f802b0ad200340058629008a011e1b380470ba101160158009003e15a46a0800d1a7a011403781e31a92011e1f990fc808b00ac0048d3f001634dc2fc85f7212e34a424380d9008e45cc1cb805b0cc60c6c69586dd1a86215402b4041801608846eb403f805615a4006803f08f203a201fc02b001618a42e8841f1f36003201ec3dd0a71009e0048e03294e42746f0401f804e00ac00f80090bc21794019803d0ad207940188834807b0dc400f40338056107c7dc800c804f00ac00f841f001a3ee40058629005615a49248033043a007c1b8841f001217842f28485053e379c1b980f4803f002400684cb005616dc00585f90bf618a42e88569220a164c6478f1b2492087400f8035004e34c46d18d971b3e3c7c6ca8d9900ca0f3c113829f053635dc6cd81771cf208cc8318391067623746ce40278bf217dc0364009801a132c015800b0bf217dc31480090ad20d742e88593004e441492480771a61009e0138009293a0b9c69c4027801a00ac005862906ba17442b485e10bce009c158847b055e439a013c009001617dc04694a480130d7401585b7001618a42e8889b0ad20d841ab80091bf6) (q (ReplayFast.packedGroup 6 0xf480587770e5a477c014403d8052005c7644029809a15bc014803d13d100a6014905903ee0404026803d203a1dbc81789f313f2209c8e1800b06fa27aa026c03d002e27d201ec017007a2aec0c0804c807b01340c0856f020240743b68f7b0eea19343fb8abf0bfe00f2026c80f002e2bfc80e876d1ef61dd432685ff160215bc080803d972622ac8ec910702f608ac1404029819a005c0148aff030227d2014c0cd0ade04040148181101e2ab401e8b00805315bc08087c913ce00f44fc4017a03a1dbc39980a9002e15f40d58529061600a4026800b086617cc214824d02263be418c83a2802f06bc014804d0866005c046807d015e01b2046d155005101f6026802908660234036404d835e00a400b801b00da40743b78733005202a40a281ab0a520c2c026945f02260932026c0a9028a147c0d24029835e02a4055901d009a00a4056877104f62fe45fd85ff068100a6026901d0ede1c24399807d00520a24428407d8152005c0a2807d015f083c82c407d815240743b78733009a1c640d5925d0a46243c2808c7b04f64f6c309805502a601f4636924f001502360548144809b013405480ab189e17fc80e877104f60d04626404d815640743b7902f009a32dc282800b24ae07dc82c8c0a809b002c026901d0eea19343b7808d27fd0136057827b203a1dbc39986190a4617641d184cd009a06040b840af815240743b787330afa06ac92e8a52815740743b78733015e06ac05580a90166214480e876f0e6649745fc40b3815640743b78733015e06ac92e8c08815f005c054857d00ee02a405585ff0a3e05c455c80ad21e214145fc40ada03a052c3b740ab81520514055901d0ede06ac399890f203a1dbc39981ab24ba15a465840ab835602a480e876f251e0c44399925d049a046c4cd40a9802e01d402880a90156003c00b40ab802e163c05581d31da641e2055d01d0ede09340d889f3203a1dbc12681b113da40743b787091cda002a054c017015212fc03240a9882a005c2c780a904ca17442b492c5030d02a680e876f0e662ea451c4069891a02a200bc0ab002e01a480e876f0e6649740d581450eda3dec817827b0b4601e44248a9e8157005c3dd8a108087128477140179402010c2ff8b2f203a1dbc399801716761414808925d08820712021d01d0a3e18643b7873301560c2c71b8b390ad2010a055ce7d025e2cc2050c6bd110d027e5f78bed169a2ee204dccb918a208dc19140998356051404b81b101f1025e5408c3703022e2c684808b0016335c01b8097195e0b9408d8c79200d025e65780ad150102562c484f300ae13e42258900812712940024091899a002a047c08f195a006c66a408f8122023c605808f04f6042c65d901d0aca1dbc3b691931965023e04788b91475023e87582f50ae20144047811520b24f6c0fb8153001626340498c850d2a2132049c98d001609ec80e876d0ee23dec049922b06fa31f2049c00b131a10749158d0c8123346c65b811519bd023e875827b036e47ca043c5470aa20152040cf5d1eb212cc786407f84321b8a036cc17010e01fc5988589011e2fc4517806d001630441be84cd1ca2159c13e407f982e2ad40488c13011e2fc460c808100fe1d649d68c10812315c4043408f966201d4517407f810e15ac03f4087810e306a046d02f0e6614141989010810f02340438c12811b03342b2827d203a1db47bd876f205e23bc60b40878c32305c60d8ba52039020e247811b108102060d8873324ba305a03fcc13036209f403f9423183501fe13e8c1300fe05c425e84a90106044c2309349061610a42f5852525ea189c3988b9d1ef60202041cc1300fe05c40d8824d0f0a09f4487873b0d8e43045ce882f010315cc0b18f2b183101fe13e81b11302046c12681cd0f0a2fc499e857309964f0460c400180020c9203ec00105f101ee00086a08033000400c407980020f9a03bc0012659013e000804e80eb0004929406f80024182036c00112b5019e0008a9a80cb000497b406380024cba030c0010605016e000905c80af00047d14055800217d2028c18b05f60144255800522b6163c500405380021f42028c00100a21f4443c805180a2456c2c5858f00a606bc5064053a2b6163c50a405180a2014c20984170319014e4e08051082644a444480fd00a60bdc00581bd142a01542c384cd0fea03da02ac4dd0632001c798405386e20146028858f1d1e028419384c3221a204c3cc80af094e3f1c1c740518002130c89a8001098601442c5862e80a301441e0805303c2010a029c57500a322241e08e7c8097046c023c1fd0c3d0116000862e805f04044b68a26805728442d188e8804f070c13e400b804e012c2528005008e009c0258573094a00146128045183e00ac55b88690c0a166439088fb166648bc017817b0412002c5f983110aba02cc39983d107fa0fec3ac85270545002e0058027009612940028045183e15cc6128053166500ae028800b0056009c02584a5000a011460f8573184a014e0408c228057009c02584a5000a15cc6128045183e00ac60e8bf307f6014401b82090622080c611402b804e012c25280050016014401b8209173e011460f8573184a21a42b5802b18422fcc2cc831101910146013804b094a0014599404b804e15c40258bc7004e303c00284ab091632f413b89af190e) (ReplayFast.packedGroup 6 0xc66240bf8006395205ec0030d2902e6001841a8167000c59240b1800628f2057c003192502b60018ce28157000c66740a98006310a053c00318a1023e0018bb8811b000c62e408980062ff2042c0031909020e0018c7080fb000c4fe40698006291a02ac00314f501360018a8c8097000c620404780062eaa021c003160901060018b3e807b000c68a403380062fba017c00315a900ae0018a648053000c51440218006295a00bc0031975004e00180211906002c00980170302344c04580291a4e0fec0418cb9006e3382014c0030116008464180170302202c2b78cb9012e046c0e68b128043004c03a801780062a2a009c003172900262668048800f0d2c02140038012159400480070006131401492b705ed000e00180070052002400980210ade01440344003800e00a40048619065a014400181ab009a005c2b780370c2e40743b786c100560c643288a610b2e298a015c4c505be475c42d82a710ae015200bc02905ee004e0268009005215bc01e4007809a0104004801704fe000c0d580290ade40743b786c10056001c009802f006643042058046806700a4003802b001201042b7901d002e09fc00181ab002600bc019876d0d921dd4353876f0bfe0a1c08e8117010a1d94286850f00962fac6888919039e3fe404481f303ea0b5c16a80dd0521012e014800700560024020856f203a005c13f80030356004c01780330bfe0a1c3b780850eca143c2868117023a1dd4326804b18da2f7447c80a70b4a06b410282d705aa03841fc820c809740743b78709091a112402588930565012e3ba864d1c6900ce6908c7b0066342a017d01d0eea1d0c3b785ff005e01f4246804b0c3e0a1c042927b13b50216215800a80fb343473f8e6517bd00be80e876d1ef61dd4326876f0e321b0401793b10b7a16ec12982511c9e17fc4798c6b17b62e4c45583f9218205ec08b80bf00161a440aa93cc805f40743b68f7b01222e4a00bc029001215bc80e876d1ef61dd43a18007002e00bc7278b93012229d200bc0090ade40743ba87430b562a0c1b18016808300a417b8041007b23a45088e4f142500ae014802b05ee2812015c029203a1dd432687430092001c00480130ade333401e802b04fe01f412b8cb71cca32ca03ecc4b1cca3132015c013000e00f4666901d0eea1d0c015403d97822f0c7278bc48057294c7328a50802f001c009861902520aec76f947d20f221d40b64007805200f40048013002e186480e876f0eea1db43bb864d1ef61a24020807d04f641640fb85650b5649240038129084e01246668ed10056023c49485bd092607bc0a8402ba05e00aa003c03d20b209ec8eb82db27b601f402080290012492400380850bd22042003c61903ee109c094901d0eda3dec3b7902f0356066401581b9000e04443d44007800e011a042c61902e615f203ec0090052010401e82f704f641649ed91d704fe15941008159000606e43d48069a03a1db47bd87750c9a1dbc817827d11de337c62d8e35199501362b28008807b00f4020c56f001100f60148009007a010402685651472393c51b404d9172033480e81710016159413d888b185a1db47bd876f205e222c2d18c2a80830024066901d0eda3dec3b7902f0aca09ec1d0403d9cfa00a601e80090ade00a40208a130c3228447278597141e23fc42482ba808300a42ff80090ade1634413800b289e01044b880090b1a15bc01488270016513c02085ff0c9e24dc004856f00521634413800b289e01042ff864f1c9e0c72020ca53203a1dbc8178a55033a28fa01ec0cd001200a480e827b0aca0bfa014c009120600a40098181203a1db47bd803d17262cea01ec03d019a0a3400584d509a62cec8ec882304a6094418a403da03a1db47bd85ff11562cea014c0090ade060459e4009801200a400b8a0c801300a4004801714f900260148017007a29fc80e876d1ef61dd432685ff0052004c30c8b9323b2441c2cb88ab04a609441e8817b00820b64146887f0011010600b86d10fbe02fa01ec03d0052005c51a809500c900f6014801714e602c404887f48053004c00b8029009a17fc80e876f0eea1db438c864d1ef600f4146818100d24f6c0a9800b00fa02144768d071726476488388ab09aa09440204085a87e493c2cb808e80fb40743b78719002e3414927807c80d31eec026403d809a060417b8017203a1ddc396876f005200f468d8d0500161334034807d995600dc6694069802e1234034845a807b002c80e876d1ef617fc02680170052186401e8d0723b222ac1278272807b005c80e876d1ef61dbc02680291d664e842cb82d3021a01f40a28c77007a07049cd85f30ea632b203ec01700d20144656404d8bfe00a4066901d0eda3dec3ba864d051a005c0098c3310de30d48ec910711562e4c128817b008100a601484c100ca019c00b844f166d00a617b8029009a0334132800b019a186413993a0809b0bdc0148067203a09ec005803d8ee2005c266841d282200f401b8c5706fa334a01eccab06fa3122014c067002e40743b7902f1a0a31a4005837d282615a46814013807a00a4026856f203a04043ba876d0c9a3dec03e801304ae023488384e7010a1ff40288802811b2b840288ad0802700f42b7801280fb00f42b7865100271594009404d8052123480587770e5a477c005403d8016)))) (q (q (ReplayFast.packedGroup 6 0x1c0058153000606040118077019a00e4184942901120dec2048010805f10ac0b8402d8016000c0c080a50006001c163800b02a601dc01680130eb61c6c0c08f8301124a0c1278095007212ec03285be805b000c004827b0302025c00985052856011a003c003030201dc00480970016001c16682cb03ee08042f982830026141401680330e921c2c017806d006e1304095803d02dd00be2608181013a1f0c0b78113019a10ac01a402d8982163c051805702de3eb43d383351655001e001800f0006001c0178009012e0604009850500ee132c0058023005a10a42f982cf03ee080401984a30e9a026c38f8e33011100b60018007005e002404b81810026141403b84cb05a6002c011802d00b600c40fb803301161d243a2870b0f1200ec2ea86368077026c08d803589c20222017c1810046130404e83010d323d7c021817f09ea13dc5c787eb07de0de2016c00300ee00240c0800728a6132c169800b0046025c0168035171e386417185ed0be2138c124834f005e004a01ac01304f601ec16780bd03ee2dca003c0030302008c003803b0f8600c40168035007d010e13d82c11062086a018c031007d00ee00184c10012025c01d858f0146015c0b78fad24da0c2c595837b00b607dc9c480128077000c0c0803b019a000c0048181012e0c44044403b800600240058077012e00ec13d82cf03ee004c28291ad006500ee0018181000e002c0048097171e386415e82750bda0a0c847801307160204749879b0172126a019c57f24ae0262003c5f300260b3c0fb85ef0bd60b4c005800300ee06040118009012e00cc01d800708720bf40308435008601142c9809901aa157c1888058808b025c009850503ee15fc3a4872f011a3f7c05740438026025c06780bd0c0a4dea003c5f30006060401182cf040207fc2608007007b084402240078bde17ac260816f02fe1bcc0918105009e1144003843c80770c1c1c640338be60b3c0ff84c10b1e028c03984091ebe3eb2001c00b00a6010c00480970026000c033803b0fe200cc1be808880670b340fb91210a0a463c023835102e1000e00980530006010c01e804b00664f6c054404b810a0df42668009012e141430380ad0bba09d494482cb0e3e0b4c3c590028007014c0218009012e004c2cb800301060df441b80ab0e9200dc397870b018a01249a582892431000e00985970012025c28284cd169a023401b80a70856000c0fb92e516e602d40474003899a16dc16682cf05a609d413d895f0c0e000a021c04b0086014c0048153018e012c038803d012e020c02f8037016602dc009405f8106012402f80128097031c0a98009012e012c009850500a6004c26680030c0e09dc0568b4d16821e140468719006e48a405340ad810a0df48a6842b015a00dc00b404b8012025c06580c10e3a1d1402580c701a5012e025905881a702a45a680128183032c0a980c10025032e065803700a60232065c0c702a6002404b805304f6133405392290e3a1c7c3a2878b0026021404c83ab23d218e2063c15300ce01d404480670076002404b80130a0a030438d871d0e8a495c0fb82c90fe209ec0668349008d03061be91bb279a02ac01b80488013159400440398b2e0252004c00b0ade0024009827f005f033c05e808900c60302004c00b11724adc06180390ade14d405e8181002609fc0048083005e023c266810280130df403180091ca1030e2b280ce818305c405dc03700d9029621580cc8143159404b409f813e15d42c680a112c601140c1879f01a607fc08f40a1813e15d40c080190b56059c09480bd1dbe0aec82c93db030607fc3f9409f8aea0064050809f018e103487980cb05ea06040948827281a02ec1e584e5017a16ac7758e2f014a14c477240a58732459483f87728143033c009850b019615d417a88270302132c26c800b017202f425a8068813f033c009850b081a15d441380bd0b56027c28a800b071a0fd419e834b0c0a14ec39f902f051e023204fc40d0b1a14cc11a8321071a0fd2025c04b0025006609a8181003202fa04cc5970109006604c811327a217bc2f581a91df2129c197925f030600640458fb1034502660c0811305ce3be4197831f27a23de43c040958152060402640718362025a037c4ab000901961fb837b0021018e2858605051e0df4215874928524f1c8e2405f88561f6a02dc283027901660388080807700ec12f806700c500ee01d8067057d00ee01d8067016100ee2c4803b048a08c49d380590ade01ba01dd12f012a01940338589013e063496380e50142162410f82c100ce20f4033856f101602640448859002616dc052800b0076030c30a87ff00be016c19d403b9ece3dac72d8ea506fe0df401d820a813f019403393f281330c14008409580ca019c9f8406f82be452a032c58900ca015c08c4067802615bc04b82650b1201bc20a85d10b26019c8f8809f04cd019e0378067001e061a037c569012a16241328f911202108c0c380cf0ade09942c487f100de011493081f70b42025c4028099206902562c482650b2615bc04b8045012a207403792611492027e0fb80c0809714140fb92568027004c02540038006027a04dc003013503560018236812f000c04b40d180060482045c003011502ee00180ba819f000c06840cd80063032064c003142903160018f128187) (ReplayFast.packedGroup 5 0x3600480008017018c0054001800204040128007000600341c880150059003600d8019005a00ac011827b0c0a00342ae40258006001c0008019005a2004011401b801e004a008c5a10b320024012400f80360042000c00f000100160028a348063001451b402f800a30ca016c005157500ae0028ab0805300145fb4027800a2fd2012c005187d008e0028abe804300144c4401f800a30c200ec005187500660028abc802f001459b4015800a4fec03c8ab0802700140b8400180223a340004011800a01b2007c2b5000b000400286250002024c00780150002024c007800704fa00442b8816b14b90046000800f012627ba007c0010ad6024c0078181000a122c0088049002609f44d88139130615c466340138302014c62a4011800215ac04980130302014c00880050916024427587251ef64f0426e8f6b07f63162009c0010216000400481010ad6024c0138bcc802300041b88004801f01bc00040098ae60002003c56b0001000e2b880018006003c00d8001030200aa000c007003a0002003c007019100060008008801f005c0078001003d003e0098003002e007c2db809f00320044010802900fa003c13b806902760282009c0030026005a00fc003003a000c004c0090099000e00180b080274f6c085800902b6004c30993db05b609ec083810f010e0ac2009c10b00ce416405e85ab0012004c0fb93db02a609ec005809f2492007c00d8022803f02fc094801f0222056a011c0b3109a0144046401f833e12bc7764001803e019c00080d100aa008c9ed81530056006c010808b001611b41894023800200ac000802900aa007c03380d10026006c010802300163d4c266842b0af600945a04023800200a4303802d0e8a008a016c3ab26d6030c04b40238f120244319401f800202c200ec067002d006e01b8017093e007400d82b5202d006e00d801f098a008c24f801d1401007e00d801f0046127c00e8e7c803f49040118f7300ba127c30a843324ea007c18f835702ba121484e87808047006c00bc0c90023000402080098302001e00082f680070104000c013000e000c0c0802d058a0b4c00581530012025c00088312506004400b80370f3602241be8597115640c441b40178a0a02242cb837d285205c2008c003030201dc0544001800e00b4161800303020b14005807700460b8401780370c2a0004018801708560042000c4c1030201dc2c780a325060004782826b071d00c60018181005e00dc00480970a0a001c00581530b2e00c41be9429019900c60018181011100be001818100d900b600181810176002c0018181005a0b2400981ff005e004600480970a0a)) (q (ReplayFast.packedGroup 2 0x4c03a80270022002c0174005801a000c00240158006005c006c00f002600340d8890f0e661cc400c8117023a003428182870c0a00542168648803300340d8824d0a064ef439887390e761c3c363828b0bba113418783170c0a005413c842f0c9100563c2873f002218cc29d853d07b601ac0e5807f067d) (q (ReplayFast.packedGroup 1 0x140038079006100060058009001e16dc0098005000e000401481cd02360082004c005000e002400e400b800a001c00f40058006003400a8005001e) (ReplayFast.packedGroup 0 0x1800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34845 : (runProg 6 (evenMask 217) (s34845,get4 s34845 0) p34845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h43 h63 h64 h76 h79 h80 h84 h90 h93 h100 h109 h116 h117 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4147 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1054 93),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2052 u36 36),(R (R Z5609 u32 32) u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3020 57),Z6634,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4459 u32 32),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5045 u14 14),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2237,(R Z5747 u117 117),Z2237,Z2237⟩,⟨Z3425,Z6897,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),Z4663,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),(R (R Z5174 u84 84) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z5835 u109 109),Z2507,Z2507⟩,⟨Z3691,Z7267,Z3691,Z3691⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4829 u32 32) u43 43) u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1893,(R Z5295 u22 22),Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),Z6202,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4182 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u94 94),(R Z4959 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2074 100),(R (R Z5627 u32 32) u109 109),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6725,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z292,(R Z4558 u109 109),Z292,Z292⟩,⟨Z1376,(R (R (R Z5069 u22 22) u84 84) u117 117),Z1376,Z1376⟩,⟨(R u100 Z2273 100),Z5769,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3505,(R Z6996 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z473,(R (R (R Z4733 u14 14) u76 76) u84 84),Z473,Z473⟩,⟨(R u100 Z1741 100),(R Z5215 u22 22),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5863 u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3754,Z7518,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4859 u43 43) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5436 u32 32),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u63 Z2836 63),Z6378,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4231 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),(R Z5006 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2138,(R (R Z5648 u32 32) u117 117),Z2138,Z2138⟩,⟨Z3321,Z6799,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z318 71),(R Z4596 u43 43),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1484 93),(R (R Z5124 u32 32) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2390 126),(R (R (R Z5792 u43 43) u109 109) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,Z7089,Z3564,Z3564⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4758 u76 76) u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1788 u36 36),(R Z5258 u22 22),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2638 u52 52),Z6006,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3787,(R Z7590 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4879 u76 76) u109 109) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1972,Z5468,Z1972,Z1972⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6450,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4039 u76 76)⟩⟩,⟨⟨⟨Z87,Z4362,Z87,Z87⟩,⟨Z1217,(R (R (R Z5025 u14 14) u43 43) u117 117),Z1217,Z1217⟩,⟨Z2188,(R Z5726 u109 109),Z2188,Z2188⟩,⟨Z3373,Z6858,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4634 u109 109) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1590 93),(R (R Z5153 u84 84) u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5812 u43 43) u117 117),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3642,Z7146,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4778 u22 22) u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R (R Z5277 u22 22) u43 43) u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2693 116),Z6102,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3831,(R Z7751 u28 28),Z3831,Z3831⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4899 u76 76) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2007 71),Z5492,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R Z6542 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4098 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4153 u43 43) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,(R (R (R Z4929 u14 14) u22 22) u109 109),Z1105,Z1105⟩,⟨Z2058,(R (R Z5613 u32 32) u117 117),Z2058,Z2058⟩,⟨(R u57 Z3033 57),Z6654,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4515,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5051 u14 14) u117 117),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2241,(R Z5754 u43 43),Z2241,Z2241⟩,⟨Z3437,Z6909,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z427 65),Z4675,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1704 65),(R Z5180 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),Z5841,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3708,Z7309,Z3708,Z3708⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z4833 u32 32) u76 76),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R Z1920 u117 117),(R Z5300 u22 22),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2813 126),Z6218,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4213 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R Z4964 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5632 u32 32),Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z6737,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z296,Z4570,Z296,Z296⟩,⟨Z1389,(R Z5091 u84 84),Z1389,Z1389⟩,⟨Z2280,Z5774,Z2280,Z2280⟩,⟨Z3515,Z7017,Z3515,Z3515⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4741 u14 14) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u100 Z1750 100),(R Z5219 u22 22),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5954,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3760,(R Z7528 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z859,(R (R Z4864 u76 76) u117 117),Z859,Z859⟩,⟨Z1954,(R Z5440 u32 32),Z1954,Z1954⟩,⟨Z2848,Z6398,Z2848,Z2848⟩,(R (R Z4014 u43 43) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4246 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),(R (R Z5012 u14 14) u43 43),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5711,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3327,(R Z6808 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4607 u43 43) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5140 u84 84) u109 109),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2396 u109 109),(R Z5797 u43 43),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3572,Z7096,Z3572,Z3572⟩⟩,⟨⟨Z548,(R (R Z4762 u76 76) u84 84),Z548,Z548⟩,⟨(R u100 Z1793 100),(R Z5262 u22 22),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2644 116),Z6026,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3805,(R Z7594 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z919,(R Z4884 u76 76),Z919,Z919⟩,⟨Z1976,(R Z5475 u43 43),Z1976,Z1976⟩,⟨(R u116 Z2916 116),Z6478,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R (R Z4049 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4437 u32 32) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1228,(R (R Z5030 u14 14) u109 109),Z1228,Z1228⟩,⟨Z2221,Z5732,Z2221,Z2221⟩,⟨Z3380,Z6884,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z364 71),(R Z4642 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u80 Z1640 80),(R (R Z5158 u43 43) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5819 u109 109) u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,Z7158,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4782 u22 22) u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1857 100),(R (R (R Z5281 u22 22) u43 43) u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6130 u28 28),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3840,(R Z7759 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z969,(R (R (R Z4908 u14 14) u32 32) u84 84),Z969,Z969⟩,⟨(R u71 Z2016 71),Z5501,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z6558 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4107 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4162 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1112,(R (R (R Z4933 u14 14) u22 22) u117 117),Z1112,Z1112⟩,⟨Z2064,(R (R Z5618 u32 32) u43 43),Z2064,Z2064⟩,⟨(R u121 Z3058 121),Z6678,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4531,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2258,(R Z5758 u43 43),Z2258,Z2258⟩,⟨Z3446,Z6947,Z3446,Z3446⟩⟩,⟨⟨Z436,Z4699,Z436,Z436⟩,⟨Z1729,(R (R Z5187 u84 84) u117 117),Z1729,Z1729⟩,⟨(R u57 Z2525 57),(R Z5847 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3725,(R Z7491 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z814 1),(R Z4849 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z5305 u22 22),Z1924,Z1924⟩,⟨(R Z2821 u117 117),(R Z6254 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z3975 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4222 u22 22) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2105 u43 43),(R Z5638 u32 32),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u63 Z3231 63),Z6750,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4575 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1393,(R (R Z5116 u32 32) u84 84),Z1393,Z1393⟩,⟨Z2306,(R Z5779 u117 117),Z2306,Z2306⟩,⟨Z3524,Z7039,Z3524,Z3524⟩⟩,⟨⟨Z493,(R (R Z4745 u14 14) u76 76),Z493,Z493⟩,⟨(R u100 Z1754 100),(R (R (R Z5238 u22 22) u32 32) u43 43),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 Z2602 116),Z5974,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3775,Z7561,Z3775,Z3775⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4869 u43 43) u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1960,Z5458,Z1960,Z1960⟩,⟨(R (R Z2875 u117 117) u127 127),Z6414,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1189,(R Z5016 u14 14),Z1189,Z1189⟩,⟨Z2171,Z5715,Z2171,Z2171⟩,⟨Z3341,Z6823,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u43 43),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5144 u84 84) u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u63 Z2411 63),(R Z5802 u43 43),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3610,Z7106,Z3610,Z3610⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4766 u76 76) u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1817,(R (R Z5268 u22 22) u43 43),Z1817,Z1817⟩,⟨(R u116 Z2648 116),Z6050,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3823,Z7674,Z3823,Z3823⟩⟩,⟨⟨Z935,(R Z4889 u76 76),Z935,Z935⟩,⟨(R u7 Z1986 7),(R Z5481 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2928 u128 128),Z6506,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R (R Z4055 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4446 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1233 u84 84),(R (R Z5034 u14 14) u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2225,Z5736,Z2225,Z2225⟩,⟨Z3386,Z6889,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4651,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u1 Z1663 1),(R (R Z5162 u43 43) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,(R (R Z5824 u109 109) u117 117),Z2481,Z2481⟩,⟨Z3665,Z7204,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4805 u76 76) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5286 u22 22) u109 109),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6154,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3860,(R Z7767 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z982,(R (R (R Z4913 u14 14) u84 84) u109 109),Z982,Z982⟩,⟨(R u71 Z2022 71),(R (R Z5599 u32 32) u43 43),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z6582,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4123 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4172 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1121,(R Z4955 u14 14),Z1121,Z1121⟩,⟨Z2070,(R (R Z5622 u32 32) u43 43),Z2070,Z2070⟩,⟨Z3071,Z6706,Z3071,Z3071⟩⟩,⟨⟨(R Z269 u14 14),(R Z4553 u43 43),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1370,(R (R (R Z5065 u22 22) u84 84) u109 109),Z1370,Z1370⟩,⟨(R (R Z2267 u36 36) u43 43),(R (R Z5764 u109 109) u117 117),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3498,Z6986,Z3498,Z3498⟩⟩,⟨⟨(R u26 Z454 26),(R Z4709 u117 117),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R Z1734 u36 36),(R Z5211 u22 22),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2547 121),Z5855,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,Z7506,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z843 65),(R Z4854 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z5432 u32 32),Z1937,Z1937⟩,⟨(R u63 Z2830 63),(R Z6362 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4226 u22 22),Z35,Z35⟩,⟨(R u7 Z1149 7),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R (R Z5643 u32 32) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6765,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4590 u43 43) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5120 u32 32) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5784 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3547,Z7082,Z3547,Z3547⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4749 u14 14) u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1758,(R (R Z5242 u22 22) u32 32),Z1758,Z1758⟩,⟨Z2632,(R Z5990 u28 28),Z2632,Z2632⟩,⟨Z3782,(R Z7578 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z909,(R (R Z4873 u43 43) u76 76),Z909,Z909⟩,⟨Z1966,Z5462,Z1966,Z1966⟩,⟨Z2888,Z6430,Z2888,Z2888⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4338 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z5021 u14 14) u43 43) u109 109),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2183,(R Z5720 u43 43),Z2183,Z2183⟩,⟨Z3355,(R Z6844 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z337 7),(R Z4626 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5149 u84 84) u109 109),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2432,(R (R Z5807 u43 43) u117 117),Z2432,Z2432⟩,⟨Z3632,(R Z7130 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4774 u22 22) u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u100 Z1848 100),(R Z5272 u22 22),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2656,Z6074,Z2656,Z2656⟩,⟨Z3827,(R Z7742 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z942,(R (R Z4894 u76 76) u117 117),Z942,Z942⟩,⟨(R u7 Z1993 7),Z5488,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6522,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨Z162,(R Z4451 u32 32),Z162,Z162⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5039 u14 14),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2232,Z5741,Z2232,Z2232⟩,⟨Z3413,Z6893,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z392 1),(R Z4657 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2493 80),(R Z5829 u109 109),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3675,(R Z7252 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4809 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1866 100),(R (R Z5290 u22 22) u109 109),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2735,Z6182,Z2735,Z2735⟩,Z3864⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z4917 u14 14) u84 84) u117 117),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2033,(R (R Z5604 u32 32) u117 117),Z2033,Z2033⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6610,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4138 u32 32) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4149 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1060 93),(R (R Z4926 u14 14) u22 22),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2053 u36 36),(R Z5610 u32 32),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3022 57),Z6638,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4462 u32 32),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5047 u14 14) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2238,(R Z5748 u117 117),Z2238,Z2238⟩,⟨Z3427,Z6898,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),Z4666,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1700 65),(R Z5175 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z5838,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,Z7278,Z3696,Z3696⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4830 u32 32) u76 76) u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1894,(R Z5296 u22 22),Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),Z6206,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4201 u22 22) u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1128 u94 94),(R Z4961 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2075 100),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u116 Z3106 116),Z6726,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z293,Z4561,Z293,Z293⟩,⟨Z1379,(R (R Z5070 u22 22) u84 84),Z1379,Z1379⟩,⟨Z2274,(R Z5770 u117 117),Z2274,Z2274⟩,⟨Z3506,(R Z6997 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z484,(R (R (R Z4734 u14 14) u22 22) u76 76),Z484,Z484⟩,⟨Z1743,(R Z5216 u22 22),Z1743,Z1743⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5864 u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3756,(R Z7524 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z853 65),(R Z4861 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,(R Z5437 u32 32),Z1951,Z1951⟩,⟨(R u63 Z2839 63),Z6382,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z3997 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4237 u22 22) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R Z5007 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2140,(R Z5650 u32 32),Z2140,Z2140⟩,⟨Z3322,Z6800,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z319 71),(R Z4598 u43 43),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1485 93),(R (R Z5125 u32 32) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2391 126),(R (R Z5793 u43 43) u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3568,Z7090,Z3568,Z3568⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z4759 u43 43) u76 76) u84 84),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5259 u22 22) u43 43),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u116 Z2640 116),Z6010,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4880 u76 76) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1973,(R Z5469 u117 117),Z1973,Z1973⟩,⟨(R u116 Z2905 116),(R Z6454 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4429 u32 32),Z88,Z88⟩,⟨Z1222,(R (R Z5026 u14 14) u43 43),Z1222,Z1222⟩,⟨Z2217,(R Z5727 u109 109),Z2217,Z2217⟩,⟨Z3375,Z6869,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4635 u109 109) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5154 u84 84),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5814 u43 43),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3644,Z7147,Z3644,Z3644⟩⟩,⟨⟨Z683,(R (R Z4779 u22 22) u76 76),Z683,Z683⟩,⟨(R u100 Z1853 100),(R (R Z5278 u22 22) u43 43),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2694 116),Z6114,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3833,(R Z7754 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z966 u84 84),(R Z4901 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2010 71),(R Z5495 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R Z6546 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4099 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4154 u43 43) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1106,(R (R Z4930 u14 14) u22 22),Z1106,Z1106⟩,⟨Z2059,(R Z5614 u32 32),Z2059,Z2059⟩,⟨(R u121 Z3046 121),Z6658,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4522 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5052 u14 14) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2242,(R Z5755 u43 43),Z2242,Z2242⟩,⟨Z3441,Z6911,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z428 65),(R Z4679 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1712,(R (R Z5183 u84 84) u117 117),Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z5843 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R Z7322 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5301 u22 22),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),Z6222,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4215 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R (R Z4980 u14 14) u32 32),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5633 u32 32),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R Z6738 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z297,Z4571,Z297,Z297⟩,⟨Z1390,(R (R Z5093 u43 43) u84 84),Z1390,Z1390⟩,⟨(R u100 Z2282 100),(R Z5775 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3517,Z7023,Z3517,Z3517⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4742 u14 14) u43 43) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u100 Z1751 100),(R Z5220 u22 22),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u116 Z2590 116),Z5958,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3761,(R Z7530 u28 28),Z3761,Z3761⟩⟩,⟨⟨Z864,(R Z4865 u76 76),Z864,Z864⟩,⟨Z1955,(R Z5441 u32 32),Z1955,Z1955⟩,⟨(R (R Z2872 u117 117) u127 127),Z6402,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4247 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1174 71),(R (R Z5013 u14 14) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5712,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3328,Z6814,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z326 71),(R Z4609 u43 43),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5141 u84 84),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2401,(R (R Z5798 u43 43) u117 117),Z2401,Z2401⟩,⟨Z3574,(R Z7097 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z550,(R (R Z4763 u76 76) u84 84),Z550,Z550⟩,⟨(R u100 Z1796 100),(R (R Z5264 u22 22) u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2645 116),Z6030,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3806,(R Z7596 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z921,(R (R Z4885 u76 76) u117 117),Z921,Z921⟩,⟨Z1977,(R Z5476 u43 43),Z1977,Z1977⟩,⟨(R u116 Z2917 116),(R Z6494 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4439 u32 32) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5031 u14 14) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2222,Z5733,Z2222,Z2222⟩,⟨Z3382,Z6885,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4643 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5159 u43 43) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5820 u109 109),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3651,Z7166,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4800 u32 32) u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5282 u22 22) u43 43),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6138,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3854,(R Z7760 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z971,(R (R Z4910 u14 14) u84 84),Z971,Z971⟩,⟨(R u71 Z2018 71),(R Z5503 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6566 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4114 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4163 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R (R Z4934 u14 14) u22 22),Z1114,Z1114⟩,⟨(R u100 Z2067 100),(R (R Z5619 u32 32) u43 43),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3059 121),Z6686,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4537 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1364 u28 28),(R (R Z5062 u22 22) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,(R Z5759 u43 43),Z2261,Z2261⟩,⟨Z3447,Z6953,Z3447,Z3447⟩⟩,⟨⟨Z440,Z4702,Z440,Z440⟩,⟨Z1730,(R (R Z5188 u84 84) u117 117),Z1730,Z1730⟩,⟨(R u121 Z2535 121),(R Z5848 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3729,Z7497,Z3729,Z3729⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4851 u76 76) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R (R Z5307 u22 22) u117 117),Z1925,Z1925⟩,⟨Z2825,Z6350,Z2825,Z2825⟩,(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4223 u22 22) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R (R Z4984 u14 14) u32 32),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R (R Z5639 u32 32) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6751,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4579,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1427,(R (R Z5117 u32 32) u84 84),Z1427,Z1427⟩,⟨Z2310,Z5780,Z2310,Z2310⟩,⟨Z3525,Z7040,Z3525,Z3525⟩⟩,⟨⟨Z499,(R (R Z4746 u14 14) u76 76),Z499,Z499⟩,⟨Z1755,(R (R (R Z5239 u22 22) u32 32) u109 109),Z1755,Z1755⟩,⟨Z2611,Z5978,Z2611,Z2611⟩,⟨Z3776,Z7563,Z3776,Z3776⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4870 u43 43) u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1962,Z5459,Z1962,Z1962⟩,⟨(R Z2876 u127 127),Z6418,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4330,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,(R (R Z5017 u14 14) u117 117),Z1201,Z1201⟩,⟨Z2175,(R (R Z5717 u43 43) u109 109),Z2175,Z2175⟩,⟨Z3351,(R Z6829 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4615 u43 43),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1553,(R Z5145 u84 84),Z1553,Z1553⟩,⟨(R u63 Z2415 63),(R (R Z5803 u43 43) u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3611,(R Z7118 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z599,(R (R Z4769 u22 22) u76 76),Z599,Z599⟩,⟨(R u100 Z1845 100),(R (R Z5269 u22 22) u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2649 116),Z6058,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3824,Z7675,Z3824,Z3824⟩⟩,⟨⟨Z938,(R (R Z4890 u76 76) u117 117),Z938,Z938⟩,⟨(R u7 Z1987 7),(R Z5482 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z6510,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4062 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4447 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1234 u84 84),(R Z5036 u14 14),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2226,Z5738,Z2226,Z2226⟩,⟨Z3388,Z6890,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z370 71),Z4653,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1666 1),(R (R Z5163 u43 43) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2484 80),(R Z5825 u109 109),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3670,(R Z7205 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z719 7),(R Z4806 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1862 100),(R (R Z5287 u22 22) u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6158,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3861,Z7847,Z3861,Z3861⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z4914 u14 14) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R (R Z5600 u32 32) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z6586,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4174 u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1123 u94 94),(R Z4956 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2071,(R (R Z5623 u32 32) u43 43),Z2071,Z2071⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6713,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z289,(R Z4554 u43 43),Z289,Z289⟩,⟨Z1372,(R (R Z5066 u22 22) u84 84),Z1372,Z1372⟩,⟨Z2269,(R Z5765 u109 109),Z2269,Z2269⟩,⟨Z3500,Z6987,Z3500,Z3500⟩⟩,⟨⟨(R u26 Z456 26),(R Z4711 u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1735 u36 36),(R Z5212 u22 22),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2548 121),(R Z5857 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,(R Z7512 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4855 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5433 u32 32),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2832,Z6366,Z2832,Z2832⟩,(R (R Z3984 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4227 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),(R (R Z4988 u14 14) u32 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R Z5644 u32 32),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z6793,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4591 u43 43) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5121 u32 32) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5786,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,Z7084,Z3550,Z3550⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4751 u22 22) u76 76) u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1763,(R (R (R Z5243 u22 22) u32 32) u117 117),Z1763,Z1763⟩,⟨(R Z2634 u52 52),Z5994,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3783,Z7584,Z3783,Z3783⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4874 u43 43) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1968,(R Z5464 u43 43),Z1968,Z1968⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6434,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4342,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1207 u32 32),(R (R Z5022 u14 14) u43 43),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2185,(R (R Z5721 u43 43) u117 117),Z2185,Z2185⟩,⟨Z3357,(R Z6845 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z338 7),(R Z4627 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1580 93),(R Z5150 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5808 u43 43),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3633,(R Z7132 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R Z4775 u22 22) u43 43) u76 76),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u100 Z1849 100),(R (R Z5273 u22 22) u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2658,Z6078,Z2658,Z2658⟩,⟨Z3828,(R Z7743 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z943,(R Z4895 u76 76),Z943,Z943⟩,⟨(R u7 Z1995 7),Z5489,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6530,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4084 u14 14)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4454 u32 32) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5040 u14 14),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2233,(R Z5743 u117 117),Z2233,Z2233⟩,⟨Z3415,Z6894,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z398 1),(R Z4658 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1692 65),(R (R Z5169 u84 84) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2495 80),(R Z5830 u109 109),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3677,(R Z7253 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z725 7),(R Z4810 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R Z5292 u22 22),Z1871,Z1871⟩,⟨Z2738,Z6190,Z2738,Z2738⟩,Z3866⟩,⟨⟨(R Z1046 u22 22),(R (R Z4918 u14 14) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2044,(R Z5605 u32 32),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6614,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4139 u32 32) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4150 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u117 117),(R (R Z4927 u14 14) u22 22),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2055 u36 36),(R Z5611 u32 32),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6642,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4463 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5048 u14 14),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2239,Z5750,Z2239,Z2239⟩,⟨Z3428,Z6900,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),Z4667,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1701 65),(R Z5176 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R Z5839 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3701,Z7287,Z3701,Z3701⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R Z4831 u32 32) u76 76),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1898,(R Z5298 u22 22),Z1898,Z1898⟩,⟨(R u126 Z2809 126),Z6210,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4203 u22 22) u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z4962 u14 14) u117 117),Z1129,Z1129⟩,⟨Z2076,(R (R Z5629 u32 32) u109 109),Z2076,Z2076⟩,⟨(R u116 Z3117 116),Z6734,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z294,Z4563,Z294,Z294⟩,⟨Z1384,(R (R Z5071 u22 22) u84 84),Z1384,Z1384⟩,⟨(R u100 Z2276 100),Z5771,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3509,(R Z6998 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4736 u14 14) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1744,(R Z5217 u22 22),Z1744,Z1744⟩,⟨(R (R Z2584 u52 52) u58 58),Z5866,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3758,(R Z7526 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z854 65),(R Z4862 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,(R Z5438 u32 32),Z1952,Z1952⟩,⟨(R u63 Z2840 63),Z6386,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4239 u22 22) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),(R (R Z5008 u14 14) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,(R Z5709 u109 109),Z2145,Z2145⟩,⟨Z3323,Z6801,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z321 71),(R Z4602 u43 43),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1487 93),(R Z5138 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2393 126),(R (R Z5794 u43 43) u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3569,Z7091,Z3569,Z3569⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4760 u76 76) u84 84) u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z5260 u22 22) u109 109),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u116 Z2642 116),Z6014,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3801,(R Z7592 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4881 u76 76) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1974,Z5470,Z1974,Z1974⟩,⟨(R u116 Z2910 116),Z6462,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4431 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1223,(R (R Z5027 u14 14) u43 43),Z1223,Z1223⟩,⟨Z2219,(R (R Z5728 u109 109) u117 117),Z2219,Z2219⟩,⟨Z3376,Z6878,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4638 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1637,(R Z5155 u84 84),Z1637,Z1637⟩,⟨Z2454,(R Z5817 u109 109),Z2454,Z2454⟩,⟨Z3645,Z7151,Z3645,Z3645⟩⟩,⟨⟨Z685,(R (R (R Z4780 u22 22) u76 76) u117 117),Z685,Z685⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5279 u22 22) u43 43),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6118,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3835,(R Z7755 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2012 71),Z5496,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),(R Z6550 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4155 u43 43) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,(R (R Z4931 u14 14) u22 22),Z1108,Z1108⟩,⟨(R u100 Z2061 100),(R Z5615 u32 32),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z3047 121),Z6670,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4523 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R Z5054 u14 14),Z1341,Z1341⟩,⟨Z2254,(R Z5756 u43 43),Z2254,Z2254⟩,⟨Z3443,Z6912,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z430 65),Z4683,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1718,(R Z5184 u84 84),Z1718,Z1718⟩,⟨(R u57 Z2521 57),Z5844,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3712,(R Z7354 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R Z4835 u32 32) u76 76),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5303 u22 22) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z6230,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4218 u22 22) u43 43),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R (R Z4981 u14 14) u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),(R (R Z5634 u32 32) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3207 126),Z6744,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4573 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1391,(R Z5095 u84 84),Z1391,Z1391⟩,⟨(R u100 Z2285 100),Z5776,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3519,Z7024,Z3519,Z3519⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4743 u14 14) u76 76) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u100 Z1752 100),(R (R Z5236 u22 22) u32 32),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2598 116),Z5962,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3762,Z7554,Z3762,Z3762⟩⟩,⟨⟨(R u26 Z866 26),(R Z4866 u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1957,(R Z5455 u43 43),Z1957,Z1957⟩,⟨(R (R Z2873 u117 117) u127 127),Z6406,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4248 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),(R Z5014 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5713 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3335,Z6815,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z328 71),(R Z4610 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5142 u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u63 Z2404 63),(R Z5799 u43 43),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3575,Z7103,Z3575,Z3575⟩⟩,⟨⟨Z555,(R (R (R Z4764 u76 76) u84 84) u117 117),Z555,Z555⟩,⟨(R u100 Z1799 100),(R Z5265 u22 22),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2646 116),Z6034,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3808,Z7627,Z3808,Z3808⟩⟩,⟨⟨Z922,(R Z4886 u76 76),Z922,Z922⟩,⟨(R u7 Z1981 7),(R Z5478 u43 43),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2920,Z6498,Z2920,Z2920⟩,(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4443 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1230 u84 84),(R (R (R Z5032 u14 14) u109 109) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2223,(R Z5734 u117 117),Z2223,Z2223⟩,⟨Z3384,Z6887,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z366 71),Z4649,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5160 u43 43) u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5821 u109 109),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3661,Z7169,Z3661,Z3661⟩⟩,⟨⟨Z696,(R Z4802 u76 76),Z696,Z696⟩,⟨(R u100 Z1859 100),(R (R Z5283 u22 22) u43 43),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2703 116),Z6142,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3858,(R Z7763 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z973,(R (R Z4911 u14 14) u84 84),Z973,Z973⟩,⟨(R u71 Z2019 71),(R Z5504 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6570,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4115 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4166 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1115,(R (R Z4935 u14 14) u22 22),Z1115,Z1115⟩,⟨(R u100 Z2068 100),(R (R Z5620 u32 32) u43 43),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z3060 121),Z6690,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z247,(R Z4539 u117 117),Z247,Z247⟩,⟨(R Z1365 u28 28),(R (R Z5063 u22 22) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z5762 u109 109),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3449,(R Z6961 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u26 Z443 26),Z4703,(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1731,(R Z5190 u84 84),Z1731,Z1731⟩,⟨(R u121 Z2541 121),Z5850,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3732,Z7501,Z3732,Z3732⟩⟩,⟨⟨(R u1 Z823 1),(R Z4852 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R (R Z5308 u22 22) u117 117),Z1928,Z1928⟩,⟨Z2826,Z6354,Z2826,Z2826⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4224 u22 22) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R (R Z4985 u14 14) u32 32),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z5640 u32 32),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6754 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4582,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5118 u32 32) u43 43) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5781,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,(R Z7043 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z514,(R (R (R Z4747 u14 14) u76 76) u117 117),Z514,Z514⟩,⟨Z1756,(R (R Z5240 u22 22) u32 32),Z1756,Z1756⟩,⟨Z2613,Z5982,Z2613,Z2613⟩,⟨Z3778,Z7565,Z3778,Z3778⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4871 u43 43) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1963,(R Z5460 u117 117),Z1963,Z1963⟩,⟨(R (R Z2877 u117 117) u127 127),Z6422,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4334 u43 43),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5018 u14 14),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2177,(R Z5718 u43 43),Z2177,Z2177⟩,⟨Z3352,Z6835,Z3352,Z3352⟩⟩,⟨⟨Z334,(R Z4616 u43 43),Z334,Z334⟩,⟨(R u63 Z1571 63),(R Z5146 u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2417 63),(R Z5804 u43 43),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3613,Z7124,Z3613,Z3613⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4771 u22 22) u32 32) u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u100 Z1846 100),(R Z5270 u22 22),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2651,(R Z6062 u28 28),Z2651,Z2651⟩,⟨Z3825,(R Z7693 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z940,(R Z4891 u76 76),Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z5485 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z6514,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4063 u14 14)⟩⟩,⟨⟨⟨Z153,(R Z4448 u32 32),Z153,Z153⟩,⟨Z1235,(R Z5037 u14 14),Z1235,Z1235⟩,⟨Z2228,(R Z5739 u117 117),Z2228,Z2228⟩,⟨Z3390,(R Z6891 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z387,Z4654,Z387,Z387⟩,⟨(R u1 Z1672 1),(R (R Z5165 u84 84) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2487 80),(R Z5826 u109 109),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3671,(R Z7217 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z720 7),(R Z4807 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6166,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3862⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z4915 u14 14) u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2024,(R Z5602 u32 32),Z2024,Z2024⟩,⟨(R (R u121 Z2964 121) u125 125),Z6602,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4176 u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u94 94),(R (R Z4957 u14 14) u43 43),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2072,(R (R Z5625 u32 32) u109 109),Z2072,Z2072⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6717,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z290,(R Z4555 u43 43),Z290,Z290⟩,⟨Z1373,(R (R Z5067 u22 22) u84 84),Z1373,Z1373⟩,⟨(R u100 Z2270 100),(R Z5766 u109 109),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3501,(R Z6993 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u26 Z460 26),(R Z4714 u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1736 u36 36),(R (R Z5213 u22 22) u43 43),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2556 u117 117),(R Z5858 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3738,Z7513,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z847 65),(R Z4856 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5434 u32 32) u43 43),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 Z2833 63),Z6370,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z3989 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4228 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),(R (R Z4989 u14 14) u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u109 109),(R Z5645 u32 32),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3318,(R Z6796 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z316 7),(R Z4594 u43 43),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5122 u32 32) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2386 126),(R (R Z5790 u43 43) u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3551,Z7087,Z3551,Z3551⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4755 u32 32) u76 76) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1765,(R (R Z5244 u22 22) u32 32),Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z5998,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3784,(R Z7588 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4877 u76 76) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1969,Z5466,Z1969,Z1969⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6438,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4346,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1210,(R (R Z5023 u14 14) u43 43),Z1210,Z1210⟩,⟨Z2186,(R Z5723 u43 43),Z2186,Z2186⟩,⟨Z3359,Z6852,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z340 7),(R Z4630 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1581 93),(R Z5151 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5809 u43 43),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3635,(R Z7133 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4776 u22 22) u76 76) u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5274 u22 22),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2659,Z6082,Z2659,Z2659⟩,⟨Z3829,(R Z7745 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z958,(R Z4896 u76 76),Z958,Z958⟩,⟨(R u7 Z1996 7),(R Z5490 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z6534 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4086 u14 14) u43 43)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4455 u32 32) u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u121 Z1276 121),(R (R Z5043 u14 14) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,Z5744,Z2234,Z2234⟩,⟨Z3422,Z6895,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z402 1),(R Z4659 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1694 65),(R (R Z5170 u84 84) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2498 80),(R (R Z5832 u109 109) u117 117),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3689,(R Z7254 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4827 u32 32) u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1879,(R Z5293 u22 22),Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6194 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3868⟩,⟨⟨(R Z1049 u29 29),(R (R Z4919 u14 14) u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2046,(R Z5606 u32 32),Z2046,Z2046⟩,⟨Z3018,Z6618,Z3018,Z3018⟩,(R Z4145 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4151 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,(R (R (R Z4928 u14 14) u22 22) u43 43),Z1103,Z1103⟩,⟨(R u100 Z2057 100),(R Z5612 u32 32),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6650,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4513,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5049 u14 14),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2240,(R (R Z5753 u43 43) u109 109),Z2240,Z2240⟩,⟨Z3430,Z6903,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z424 65),Z4674,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1703 65),(R Z5178 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z5840,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3707,Z7307,Z3707,Z3707⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z4832 u32 32) u76 76),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R Z1919 u109 109),(R (R Z5299 u22 22) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2812 126),Z6214,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4211 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R Z4963 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2080,(R (R Z5630 u32 32) u109 109),Z2080,Z2080⟩,⟨(R Z3120 u128 128),Z6735,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z295,Z4567,Z295,Z295⟩,⟨Z1388,(R (R Z5089 u32 32) u84 84),Z1388,Z1388⟩,⟨(R u100 Z2279 100),Z5772,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3512,Z7003,Z3512,Z3512⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4738 u14 14) u32 32) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u100 Z1749 100),(R (R Z5218 u22 22) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5869 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3759,(R Z7527 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z856 65),(R Z4863 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1953,(R (R Z5439 u32 32) u117 117),Z1953,Z1953⟩,⟨(R u63 Z2842 63),Z6390,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4243 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),(R Z5010 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z5710,Z2151,Z2151⟩,⟨Z3326,Z6802,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4606 u43 43) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1490 93),(R (R Z5139 u43 43) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2394 126),(R Z5796 u43 43),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3570,Z7092,Z3570,Z3570⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4761 u76 76) u84 84),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1791 u43 43),(R Z5261 u22 22),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2643 116),Z6018,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3803,(R Z7593 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z917,(R Z4883 u76 76),Z917,Z917⟩,⟨Z1975,(R (R Z5473 u43 43) u109 109),Z1975,Z1975⟩,⟨(R u116 Z2911 116),Z6466,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4434 u32 32) u43 43),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1224,(R (R Z5029 u14 14) u109 109),Z1224,Z1224⟩,⟨Z2220,(R Z5730 u109 109),Z2220,Z2220⟩,⟨Z3378,Z6880,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z363 71),(R Z4639 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u80 Z1638 80),(R (R (R Z5157 u43 43) u84 84) u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2459,(R Z5818 u109 109),Z2459,Z2459⟩,⟨Z3647,Z7155,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4781 u22 22) u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5280 u22 22) u43 43),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2697 116),Z6126,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3837,(R Z7756 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4906 u14 14) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2013 71),Z5500,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),(R Z6554 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4106 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4161 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1109,(R (R Z4932 u14 14) u22 22),Z1109,Z1109⟩,⟨(R u100 Z2062 100),(R (R (R Z5617 u32 32) u43 43) u109 109),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z3048 121),Z6674,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4527,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,(R (R Z5058 u22 22) u84 84),Z1358,Z1358⟩,⟨Z2255,(R (R Z5757 u43 43) u117 117),Z2255,Z2255⟩,⟨Z3445,Z6926,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z431 65),(R Z4695 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1720,(R Z5185 u84 84),Z1720,Z1720⟩,⟨(R u57 Z2522 57),Z5845,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3713,(R Z7358 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z811,(R (R Z4836 u32 32) u76 76),Z811,Z811⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5304 u22 22),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6238,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4221 u22 22) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z4982 u14 14) u32 32) u43 43),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z5636 u32 32),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6747,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4574 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1392,(R Z5099 u84 84),Z1392,Z1392⟩,⟨(R Z2291 u76 76),Z5777,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3521,Z7026,Z3521,Z3521⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4744 u14 14) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u100 Z1753 100),(R (R Z5237 u22 22) u32 32),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 Z2599 116),Z5966,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3763,Z7557,Z3763,Z3763⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z4868 u43 43) u76 76) u109 109),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1959,Z5457,Z1959,Z1959⟩,⟨(R Z2874 u117 117),(R Z6410 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4318 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R Z5015 u14 14),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z5714,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3337,Z6817,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z329 71),(R Z4611 u43 43),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5143 u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u63 Z2409 63),(R Z5800 u43 43),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3577,Z7104,Z3577,Z3577⟩⟩,⟨⟨Z561,(R (R Z4765 u76 76) u84 84),Z561,Z561⟩,⟨Z1805,(R Z5266 u22 22),Z1805,Z1805⟩,⟨(R u116 Z2647 116),Z6046,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3821,Z7637,Z3821,Z3821⟩⟩,⟨⟨Z926,(R Z4887 u76 76),Z926,Z926⟩,⟨(R u7 Z1984 7),(R Z5479 u43 43),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2923 116),Z6502,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4054 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4445 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1231 u84 84),(R (R Z5033 u14 14) u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2224,Z5735,Z2224,Z2224⟩,⟨Z3385,Z6888,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4650,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1659,(R (R (R Z5161 u43 43) u84 84) u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5823 u109 109),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3663,Z7202,Z3663,Z3663⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4804 u43 43) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5285 u22 22) u109 109),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6150,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3859,(R Z7765 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z976,(R (R (R Z4912 u14 14) u43 43) u84 84),Z976,Z976⟩,⟨(R u71 Z2021 71),Z5506,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z6574,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4122 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4170 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,(R (R Z4953 u14 14) u32 32),Z1118,Z1118⟩,⟨(R u100 Z2069 100),(R (R (R Z5621 u32 32) u43 43) u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3069 u127 127),Z6698,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4543,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1369,(R (R (R Z5064 u22 22) u43 43) u84 84),Z1369,Z1369⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z5763 u109 109),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩,⟨⟨(R u26 Z450 26),Z4704,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1732,(R (R Z5209 u22 22) u32 32),Z1732,Z1732⟩,⟨(R u121 Z2542 121),Z5854,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,Z7503,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z840 65),(R Z4853 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z5310 u22 22),Z1931,Z1931⟩,⟨(R u63 Z2827 63),Z6358,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4225 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),(R (R Z4986 u14 14) u32 32),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z5641 u32 32),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6760,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),Z4583,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5119 u32 32) u84 84) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5783 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,Z7054,Z3546,Z3546⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4748 u14 14) u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1757,(R (R Z5241 u22 22) u32 32),Z1757,Z1757⟩,⟨Z2629,Z5986,Z2629,Z2629⟩,⟨Z3780,(R Z7568 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z897,(R (R (R Z4872 u43 43) u76 76) u117 117),Z897,Z897⟩,⟨Z1965,Z5461,Z1965,Z1965⟩,⟨Z2878,Z6426,Z2878,Z2878⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4337 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u22 22),(R Z5019 u14 14),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2180,(R Z5719 u43 43),Z2180,Z2180⟩,⟨Z3353,(R Z6843 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z335 7),(R Z4623 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u63 Z1572 63),(R (R Z5148 u43 43) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2423 u43 43),(R Z5805 u43 43),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3620,(R Z7129 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4773 u22 22) u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5271 u22 22),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2655,Z6066,Z2655,Z2655⟩,⟨Z3826,Z7717,Z3826,Z3826⟩⟩,⟨⟨Z941,(R Z4892 u76 76),Z941,Z941⟩,⟨(R u7 Z1992 7),(R Z5486 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6518,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4071 u14 14) u32 32)⟩⟩,⟨⟨⟨Z158,(R Z4450 u32 32),Z158,Z158⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5038 u14 14) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2230,Z5740,Z2230,Z2230⟩,⟨Z3412,Z6892,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z389 1),Z4655,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1677 1),(R (R Z5166 u84 84) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u80 Z2489 80),(R (R Z5828 u109 109) u117 117),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3672,Z7224,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z722 7),(R Z4808 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5289 u22 22) u109 109),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2731,Z6178,Z2731,Z2731⟩,Z3863⟩,⟨⟨Z1023,(R (R Z4916 u14 14) u84 84),Z1023,Z1023⟩,⟨Z2030,(R Z5603 u32 32),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6606,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4137 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4178 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u94 94),(R (R Z4958 u14 14) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2073 100),(R (R Z5626 u32 32) u109 109),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6723,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z291,(R Z4556 u43 43),Z291,Z291⟩,⟨Z1375,(R (R Z5068 u22 22) u84 84),Z1375,Z1375⟩,⟨Z2271,Z5768,Z2271,Z2271⟩,⟨Z3503,(R Z6995 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z462 u14 14),(R Z4716 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u100 Z1740 100),(R (R Z5214 u22 22) u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2560,Z5860,Z2560,Z2560⟩,⟨Z3739,Z7517,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z849 65),(R Z4857 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5435 u32 32) u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 Z2834 63),Z6374,(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4230 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),(R Z5002 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R (R Z5647 u32 32) u117 117),Z2136,Z2136⟩,⟨Z3319,Z6797,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z317 7),(R Z4595 u43 43),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5123 u32 32) u84 84) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R (R Z5791 u43 43) u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3563,Z7088,Z3563,Z3563⟩⟩,⟨⟨Z535,(R (R Z4757 u76 76) u84 84),Z535,Z535⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5245 u22 22) u32 32),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2637 u52 52),Z6002,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3786,(R Z7589 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4878 u76 76) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1971,Z5467,Z1971,Z1971⟩,⟨(R (R Z2902 u54 54) u64 64),Z6446,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4358,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1212,(R (R Z5024 u14 14) u43 43),Z1212,Z1212⟩,⟨Z2187,(R Z5725 u109 109),Z2187,Z2187⟩,⟨Z3372,Z6857,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z341 7),(R Z4631 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1584,(R Z5152 u84 84),Z1584,Z1584⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z5811 u43 43) u117 117),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3641,(R Z7136 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4777 u22 22) u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1851 100),(R Z5275 u22 22),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2665,Z6098,Z2665,Z2665⟩,⟨Z3830,(R Z7750 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z961,(R (R Z4898 u76 76) u117 117),Z961,Z961⟩,⟨(R u7 Z1997 7),Z5491,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6538 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4097 u14 14)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4458 u32 32),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u121 Z1277 121),(R Z5044 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,Z5745,Z2236,Z2236⟩,⟨Z3424,Z6896,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z415 65),Z4662,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1695 65),(R Z5172 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u128 128),(R (R Z5833 u109 109) u117 117),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3690,Z7266,Z3690,Z3690⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4828 u32 32) u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1885,(R (R Z5294 u22 22) u117 117),Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),Z6198,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3875⟩,⟨⟨(R u93 Z1051 93),(R (R Z4922 u14 14) u22 22),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2050,(R (R Z5608 u32 32) u43 43),Z2050,Z2050⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6626,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4146 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34845 ok34845)
