import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s30956 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8455946251) (lf 1071953475720118320) (lf 90117)) (node (lf 2886000675) (lf 14227767324) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 8043744296414825070664) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449747505) (lf 1103512762401538096) (lf 7449747505) (lf 7449747505))) (node (node (lf 106507) (lf 1008916276754251848) (lf 106507) (lf 106507)) (node (lf 102816082649251) (lf 1026920782678638644) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724066449) (lf 1117018066275729494) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523735135) (lf 7453160220494521352200) (lf 8523735135) (lf 8523735135))) (node (node (lf 1812127763) (lf 109961363914780) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 7896071254737473241142) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 1130485979237498892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 7674512144379207122956) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 1035945572240769110) (lf 50031738724379) (lf 50031738724379)) (node (lf 565315) (lf 1026940574290886714) (lf 565315) (lf 565315)) (node (lf 1859683) (lf 1130534358689366042) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 7231844337501482516506) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138823) (lf 981883683873701940) (lf 1071978764487606360) (lf 1138823)) (node (lf 125905692565667) (lf 16643981340) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 1035937873914544200) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 1103509465611436106) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 14228185172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580123812) (lf 1026926280236859444) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916691) (lf 1117012562812010586) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 8191075019440519381000) (lf 3514795) (lf 3514795))) (node (node (lf 10182981046450943836164) (lf 1035926880543096884) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581239) (lf 117659958689846) (lf 1581239) (lf 1581239)) (node (lf 53332690034775) (lf 1130525561656688652) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 747674509863337996) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 15302066302) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 1116994970625966138) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1103509462792863776) (lf 1892455) (lf 1892455)) (node (lf 3424633) (lf 747685504979615776) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409392645) (lf 981884783385329718) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 102266125140026) (lf 15503581351) (lf 15503581351)) (node (lf 990906280989769924) (lf 15302492286) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147495) (lf 1130531064717836382) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 14630469643) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 16644030584) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 7231916385199915925512) (lf 3244303) (lf 3244303))) (node (node (lf 1252030385236402194) (lf 981886983549435962) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1414162721943142426) (lf 7379562422871689527354) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195679) (lf 1103509461987557396) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227973) (lf 7231844334202947633172) (lf 3227973) (lf 3227973))) (node (node (lf 778271) (lf 864791188308672540) (lf 778271) (lf 778271)) (node (lf 8412634141899923931268) (lf 8265096213702441074752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1103478676869480486) (lf 1908841) (lf 1908841)) (node (lf 117656804573195) (lf 1071944679627096096) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 7231862348606289805445) (lf 12482723851) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351817) (lf 14631141466) (lf 1351817) (lf 1351817)) (node (lf 14027448523) (lf 15302557780) (lf 14027448523) (lf 14027448523)) (node (lf 206716307046488) (lf 5682263782215928414216) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5436088337) (lf 15301959806) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 125356406194228) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 1103489669972656136) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375389) (lf 8191291192222633558024) (lf 3375389) (lf 3375389))) (node (node (lf 88520954929301) (lf 1035937875659374664) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523358255) (lf 900822188511789114) (lf 8523358255) (lf 8523358255)) (node (lf 1585320401457315920) (lf 1103509462121775126) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375445) (lf 1044916484390453268) (lf 3375445) (lf 3375445))) (node (node (lf 87046201075363972919820304) (lf 1008911876090232860) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973286981) (lf 15302393920) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 1130517867088445482) (lf 8523735143) (lf 8523735143)) (node (lf 123155503964256) (lf 936839987864404006) (lf 123155503964256) (lf 123155503964256))))) (node (node (node (node (lf 155659) (lf 116559776374868) (lf 999906875724726340) (lf 155659)) (node (lf 11208532131) (lf 117656200593436) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 9150548940839411433544) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047094321) (lf 134703328460868) (lf 7047094321) (lf 7047094321))) (node (node (lf 1155211) (lf 1117002667811340360) (lf 1155211) (lf 1155211)) (node (lf 837764100167843978) (lf 918836590645035060) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8265082710607389065360) (lf 1026943874973302874) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303889002688) (lf 8559964864919107715080) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14161191059) (lf 126454038577180) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1103472078054785036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 8781316788803793485836) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 125358956544090) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 981886981804605498) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1130494776672829472) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 747682206444732442) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 1035926879402246196) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 12081004596) (lf 125906229502117) (lf 125906229502117)) (node (lf 927853687049044106) (lf 14228750420) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 138002668650576) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 116556688949259) (lf 647185) (lf 647185)) (node (lf 846773498580074636) (lf 864790092957876276) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569923) (lf 126458870415456) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7674584199774221926408) (lf 3227913) (lf 3227913))) (node (node (lf 99516071190661) (lf 837769596450062390) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711606425) (lf 119858981978166) (lf 16711606425) (lf 16711606425)) (node (lf 69825498701911) (lf 1130485979774369812) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211583) (lf 936825694213242892) (lf 3211583) (lf 3211583))) (node (node (lf 1279038238836817932) (lf 16644243576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747322053) (lf 8043681241621995257920) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 1130496975964553252) (lf 7449927719) (lf 7449927719)) (node (lf 3539321) (lf 792721501253402656) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 13423181896) (lf 11879637157) (lf 11879637157)) (node (lf 990906280989720716) (lf 8265105231896812109908) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800663) (lf 1130534363923857512) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 119856096591962) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (node (lf 6376071255) (lf 1103464381204840456) (lf 6376071255) (lf 6376071255)) (node (lf 3227925) (lf 8560081958509419560968) (lf 3227925) (lf 3227925))) (node (node (lf 100615582834835) (lf 102264782962746) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224218816401005428890) (lf 8043645209526441345082) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245099679) (lf 1130488178931875862) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260743) (lf 7674584206371291693076) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 100064014286876) (lf 10671579287) (lf 10671579287)) (node (lf 5839118409) (lf 954868682575216704) (lf 5839118409) (lf 5839118409)) (node (lf 8121032777) (lf 1130514568285077542) (lf 8121032777) (lf 8121032777)) (node (lf 11543969803) (lf 792723700276658212) (lf 11543969803) (lf 11543969803)))) (node (node (node (lf 1122313) (lf 112163072041024) (lf 1122313) (lf 1122313)) (node (lf 1908913) (lf 15033794656) (lf 1908913) (lf 1908913)) (node (lf 16040714443) (lf 1035944470984310868) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 6493920521460625080328) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 7084387493895012302902) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882121) (lf 1103496267042521096) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522845) (lf 1071931485487562760) (lf 3522845) (lf 3522845))) (node (node (lf 10805780631) (lf 15302492312) (lf 10805780631) (lf 10805780631)) (node (lf 11732417493144888000542) (lf 13691732026) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 123710025212113) (lf 1103472078994309146) (lf 123710025212113) (lf 123710025212113)) (node (lf 3539285) (lf 720658409657204758) (lf 3539285) (lf 3539285))) (node (node (lf 123708011454623) (lf 954873077803057180) (lf 123708011454623) (lf 123708011454623)) (node (lf 7047094345) (lf 1035933475868033088) (lf 7047094345) (lf 7047094345)) (node (lf 13503584176538181550126) (lf 1130531061228175402) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 1245323) (lf 8560289140584953397286) (lf 1245323) (lf 1245323))))) (node (node (node (node (lf 548883) (lf 1409163) (lf 999910174259609674) (lf 548883)) (node (lf 11476983971) (lf 119855223881756) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249731208) (lf 123158724870216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 679987) (lf 1103512763743715396) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 15302492295) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1026922981701926964) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229187940496) (lf 1008926171754922074) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3219847) (lf 693629115311538184) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 105564660236352) (lf 12013756563) (lf 12013756563)) (node (lf 7986405399) (lf 109963377180726) (lf 7986405399) (lf 7986405399)) (node (lf 9224362949183415074970) (lf 1103478675124649996) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211569) (lf 693631314334793740) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 125359359197280) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 1008908579568877626) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 1103489671583268896) (lf 128108474425541) (lf 128108474425541)) (node (lf 3441009) (lf 8560226083593100328986) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597587) (lf 1116991672695062580) (lf 1597587) (lf 1597587)) (node (lf 1324087980348203042) (lf 125356540788790) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114912724082885) (lf 1117012568046501978) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 1103512764549021776) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 14362001419) (lf 1187979) (lf 1187979)) (node (lf 401455) (lf 1026930678283436084) (lf 401455) (lf 401455)) (node (lf 1531272257522516036) (lf 15436906598) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 6272640657369000624136) (lf 3178765) (lf 3178765))) (node (node (lf 810731505810817156) (lf 125356540624950) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711590041) (lf 9150593966940080570422) (lf 16711590041) (lf 16711590041)) (node (lf 69825364451359) (lf 1103473178103300116) (lf 69825364451359) (lf 69825364451359)) (node (lf 3350935) (lf 675621313871790100) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 1409052) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853765) (lf 900825487046672448) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 1103492970386636836) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359103) (lf 8560172043696106668064) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074084997) (lf 100064618856502) (lf 11074084997) (lf 11074084997)) (node (lf 1450151) (lf 1671340) (lf 1450151) (lf 1450151)) (node (lf 6376005711) (lf 963886876946251860) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 5903588682303826657288) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 15033171979) (lf 1140957193) (lf 1140957193)) (node (lf 4362477585) (lf 119858847760436) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151126) (lf 1103469878763061256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 882780299661443080) (lf 3277079) (lf 3277079))) (node (node (lf 118209782161559) (lf 1035933477612863552) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 105565599039546) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926708908190) (lf 1130496975025029142) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 765693306419363860) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 954865381221548060) (lf 1318945) (lf 1318945)) (node (lf 6912925775) (lf 1026940574693539904) (lf 6912925775) (lf 6912925775)) (node (lf 16712016103) (lf 137999850078246) (lf 16712016103) (lf 16712016103)) (node (lf 102264783036474) (lf 999889283538681892) (lf 102264783036474) (lf 102264783036474)))) (node (node (node (lf 145140366778372) (lf 1008911878976176192) (lf 145140366778372) (lf 145140366778372)) (node (lf 1400875) (lf 15436447846) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 1026940576169934934) (lf 5436465225) (lf 5436465225)) (node (lf 2056381) (lf 666607517547266056) (lf 2056381) (lf 2056381))) (node (node (lf 14026940553) (lf 1032203) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 8043618185729653817398) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 1103503963624030216) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 5682263784414951669772) (lf 3277089) (lf 3277089))) (node (node (lf 10268876937) (lf 1008922874964869204) (lf 10268876937) (lf 10268876937)) (node (lf 1581121) (lf 1026937275755954234) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 1130496975293464602) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359067) (lf 792716003695263766) (lf 3359067) (lf 3359067))) (node (node (lf 1008894837821472912) (lf 13422362652) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7047028745) (lf 13691846728) (lf 7047028745) (lf 7047028745)) (node (lf 16040706222) (lf 1130514568956166192) (lf 16040706222) (lf 16040706222)) (node (lf 10201686142) (lf 882798991359115306) (lf 10201686142) (lf 10201686142))))) (node (node (node (node (lf 1138821) (lf 837768495797583924) (lf 1044949469739286608) (lf 1138821)) (node (lf 1351717) (lf 1867804) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 15302459464) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 134703731114058) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 13691314302) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511141) (lf 918839889179967540) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 126458467762266) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 7231844327605877866504) (lf 3293443) (lf 3293443))) (node (node (lf 46731190509587) (lf 1409176) (lf 46731190509587) (lf 46731190509587)) (node (lf 16577388711) (lf 1026937275487518774) (lf 16577388711) (lf 16577388711)) (node (lf 15101305045) (lf 1130514566540247052) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 720652912099065868) (lf 3375413) (lf 3375413))) (node (node (lf 981886983751221386) (lf 123155503890528) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11953868501719538221060) (lf 126456320278586) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099005867797004452) (lf 1130517866417356832) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391859) (lf 7674584212968361459744) (lf 3391859) (lf 3391859)))) (node (node (node (lf 872488965) (lf 900819990092513334) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109418018) (lf 900822191598796858) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121510062301381) (lf 1117015866581385312) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007253) (lf 138004279394392) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 117656200593419) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 125358017249332) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1867902) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 747672310840082440) (lf 3293453) (lf 3293453))) (node (node (lf 954862087049461892) (lf 864793393237590074) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2039961) (lf 1035927978309894198) (lf 2039961) (lf 2039961)) (node (lf 105785658228184424395685918) (lf 1130500273425743892) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522881) (lf 693635712381304852) (lf 3522881) (lf 3522881))) (node (node (lf 253979) (lf 864790088797028380) (lf 253979) (lf 253979)) (node (lf 125907840311429) (lf 13691781184) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071984270166999206) (lf 1130525563267301412) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539327) (lf 8560226086891635212320) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221601413) (lf 963872583899070522) (lf 13221601413) (lf 13221601413)) (node (lf 1908903) (lf 125358554054740) (lf 1908903) (lf 1908903)) (node (lf 7449731147) (lf 1026943874570649684) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7674476113383164837896) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 1867787) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 9150593965840568942644) (lf 11879686289) (lf 11879686289)) (node (lf 135254360342678) (lf 1130494775062216712) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195163) (lf 7674755336560062316552) (lf 3195163) (lf 3195163))) (node (node (lf 7895918115861830975622) (lf 954873082366558280) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362559519) (lf 7896107285733515526202) (lf 4362559519) (lf 4362559519)) (node (lf 53332690018385) (lf 1130514567211335702) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342667) (lf 909808494495481876) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293661) (lf 102263037575196) (lf 53330676293661) (lf 53330676293661)) (node (lf 1468229559387799624) (lf 1026943873228472384) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 15638241481) (lf 1130534359494672422) (lf 15638241481) (lf 15638241481)) (node (lf 13691453575) (lf 792724799788285990) (lf 13691453575) (lf 13691453575)))) (node (node (node (lf 13490069641) (lf 1116998269764829248) (lf 13490069641) (lf 13490069641)) (node (lf 10994520702000933650442) (lf 7084369478396991160372) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912858317001) (lf 1026943874704867414) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007261) (lf 5903633718300100444168) (lf 2007261) (lf 2007261))) (node (node (lf 7674638256168252833928) (lf 98966247473180) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856932) (lf 9150422830154240180278) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 1103512759717183496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 6272559594774731063308) (lf 3162407) (lf 3162407))) (node (node (lf 32437673631771) (lf 1117009266021957716) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559201) (lf 8043744288718243676218) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214564941984) (lf 1130514567479771162) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162463) (lf 8191291199919214952470) (lf 3162463) (lf 3162463))) (node (node (lf 1008911880453030032) (lf 136353133035548) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 48933166948361) (lf 1026937276695478344) (lf 48933166948361) (lf 48933166948361)) (node (lf 909393) (lf 138000521166896) (lf 909393) (lf 909393)) (node (lf 126452897726492) (lf 909823887658270768) (lf 126452897726492) (lf 126452897726492)))))) (node (node (node (node (node (lf 155653) (lf 98967590330420) (lf 8781695110963702595632) (lf 155653)) (node (lf 3422871587) (lf 981902372551442460) (lf 3422871587) (lf 3422871587)) (node (lf 99135754527527676485861384) (lf 8265105225299742343240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860241) (lf 1130534360165761072) (lf 860241) (lf 860241))) (node (node (lf 221195) (lf 13422878792) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 100067638165556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085556881) (lf 125358687895638) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563640414) (lf 7674521149379438624776) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134659219) (lf 119856968712220) (lf 10134659219) (lf 10134659219)) (node (lf 12685058197) (lf 8043645207327418089526) (lf 12685058197) (lf 12685058197)) (node (lf 12765570287405265141786) (lf 1103466580496564236) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326247) (lf 666609716570521612) (lf 3326247) (lf 3326247))) (node (node (lf 50031738740763) (lf 14362542166) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 8486484160886587736122) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 1103472079396962336) (lf 6913024035) (lf 6913024035)) (node (lf 3408225) (lf 720660608680460314) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204359) (lf 1008905281637974068) (lf 8781695136252470034526) (lf 1204359)) (node (lf 11611185285) (lf 1032220) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 136352864600136) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 1130531063375659082) (lf 2023635) (lf 2023635))) (node (node (lf 918828891648401546) (lf 14227767307) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 792728653582860428) (lf 8486367063997741006900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 15302656096) (lf 14698602707) (lf 14698602707)) (node (lf 3383707) (lf 8560009900915381501960) (lf 3383707) (lf 3383707))) (node (node (lf 99516071190675) (lf 12080840756) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953510041) (lf 963870384271835190) (lf 12953510041) (lf 12953510041)) (node (lf 53332690034767) (lf 1103509461450686476) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391803) (lf 765688908372852748) (lf 3391803) (lf 3391803))) (node (node (lf 18143888187405) (lf 15436284006) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 918844288031850560) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449944167) (lf 1130531060557086752) (lf 7449944167) (lf 7449944167)) (node (lf 3449251) (lf 8560036935707285307424) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 1008906381149601846) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 12886310976) (lf 15503646887) (lf 15503646887)) (node (lf 936861435992506508) (lf 15436709990) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 1103512765488545886) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 1117012563415990362) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 9150539922645040398388) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 1103458883646619656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 7453277314084833198088) (lf 3260687) (lf 3260687))) (node (node (lf 1252047977422446610) (lf 1008908581313708090) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1126003273486450858) (lf 918839889582620730) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025162959) (lf 1130531059751780372) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162439) (lf 7674566191972782178324) (lf 3162439) (lf 3162439))) (node (node (lf 10805829787) (lf 900819985864507420) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 1026937276158607424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032807) (lf 1130500274633703462) (lf 8121032807) (lf 8121032807)) (node (lf 136348502523915) (lf 8781695102167609573408) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1122439) (lf 12483387450) (lf 1122439) (lf 1122439)) (node (lf 1908901) (lf 1117012565899018330) (lf 1908901) (lf 1908901)) (node (lf 14966989007) (lf 1117018066141511764) (lf 14966989007) (lf 14966989007)) (node (lf 16712130793) (lf 5903624711100845686792) (lf 16712130793) (lf 16712130793))) (node (node (lf 5436219409) (lf 15435874315) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882133) (lf 1130511267736879112) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391773) (lf 8560226073697495678984) (lf 3391773) (lf 3391773))) (node (node (lf 84122774184073) (lf 13423018056) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358239) (lf 954875283671515194) (lf 8523358239) (lf 8523358239)) (node (lf 1585320401457315872) (lf 1130534358420930582) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391829) (lf 1071938082557329428) (lf 3391829) (lf 3391829))) (node (node (lf 10625756967207516225552) (lf 12885426204) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7047028805) (lf 1117018064799334464) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 138000118513706) (lf 8523735119) (lf 8523735119)) (node (lf 123155503644683) (lf 999890383050309670) (lf 123155503644683) (lf 123155503644683))))) (node (node (node (node (lf 286731) (lf 117659288002646) (lf 1044942872669519940) (lf 286731)) (node (lf 11476967587) (lf 1008926169741606940) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035209) (lf 963880279876485192) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657385142991847472) (lf 138001863344196) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1269899) (lf 109960223506504) (lf 1269899) (lf 1269899)) (node (lf 837765199679471754) (lf 7822257255745224917044) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 941365585509941392) (lf 8486511200076538052698) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162371) (lf 5903651732698609958920) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 1245212) (lf 10403111059) (lf 10403111059)) (node (lf 3691405335) (lf 105565330604086) (lf 3691405335) (lf 3691405335)) (node (lf 9224371956933029675210) (lf 1130493675819008012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260715) (lf 675616915825278988) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 14630977626) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 1026943872825819194) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1130496975696117792) (lf 15504007363) (lf 15504007363)) (node (lf 3539297) (lf 765696604954247194) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 12080701492) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 1116991675178090548) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300426) (lf 116561923784788) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 1130525566220091472) (lf 2056371) (lf 2056371))) (node (node (lf 647199) (lf 981902375571374166) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 7822320306140008218676) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 136354475212896) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 738665111585325064) (lf 3260681) (lf 3260681))) (node (node (lf 117108257235077) (lf 864791194214334518) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581237) (lf 981884782781349942) (lf 1581237) (lf 1581237)) (node (lf 52232909938767) (lf 1103469879568367636) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244351) (lf 999876089399148556) (lf 3244351) (lf 3244351))) (node (node (lf 1279039888305586188) (lf 1245310) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840344261) (lf 8265042170506912530496) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 1103478676735262756) (lf 7986798631) (lf 7986798631)) (node (lf 3187075) (lf 8560081971703559094304) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 12214255627) (lf 4630814725) (lf 4630814725)) (node (lf 1368229) (lf 1117002670294368328) (lf 1368229) (lf 1368229)) (node (lf 1695823) (lf 1026938377012428884) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 5460866824533992112136) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 125359358738443) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 9150548929844295155764) (lf 16040452263) (lf 16040452263)) (node (lf 5973401623) (lf 1130485978969063432) (lf 5973401623) (lf 5973401623)) (node (lf 3162391) (lf 8781442887394336833544) (lf 3162391) (lf 3162391))) (node (node (lf 118207768879251) (lf 954868684320047168) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126002723126591642) (lf 8265006138411358617658) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008928926708973774) (lf 1103469879702585366) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293511) (lf 738671708655091732) (lf 3293511) (lf 3293511))) (node (node (lf 14966579355) (lf 864793387331960860) (lf 14966579355) (lf 14966579355)) (node (lf 6912860233) (lf 117660629778496) (lf 6912860233) (lf 6912860233)) (node (lf 136904835916005) (lf 1103496269055787046) (lf 136904835916005) (lf 136904835916005)) (node (lf 98966248153140) (lf 8781442902787499622436) (lf 98966248153140) (lf 98966248153140)))) (node (node (node (lf 145136608681988) (lf 954868683179196480) (lf 145136608681988) (lf 145136608681988)) (node (lf 15637815433) (lf 1867948) (lf 15637815433) (lf 15637815433)) (node (lf 16040845519) (lf 136353669906516) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 7231790284410349322248) (lf 2056379) (lf 2056379))) (node (node (lf 14026940557) (lf 16643981323) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 7379535399074901999670) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 1130517864806744072) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 8560289124092278980616) (lf 3178785) (lf 3178785))) (node (node (lf 10268893321) (lf 1671320) (lf 10268893321) (lf 10268893321)) (node (lf 11732696719620588290078) (lf 1117004870257147962) (lf 11732696719620588290078) (lf 11732696719620588290078)) (node (lf 141302345490641) (lf 1130493676758532122) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359063) (lf 8191075027137100775446) (lf 3359063) (lf 3359063))) (node (node (lf 123705863905425) (lf 963880277192015900) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436416009) (lf 136352327729216) (lf 5436416009) (lf 5436416009)) (node (lf 16040902862) (lf 1130534359763107882) (lf 16040902862) (lf 16040902862)) (node (lf 136349643497592) (lf 8781650069469870669862) (lf 136349643497592) (lf 136349643497592))))) (node (node (node (node (lf 548899) (lf 136350985674872) (lf 1044946171204403274) (lf 548899)) (node (lf 12013887651) (lf 125359358738460) (lf 12013887651) (lf 12013887651)) (node (lf 127556839309448) (lf 9150593976835685220424) (lf 127556839309448) (lf 127556839309448)) (node (lf 1666396739890462770) (lf 1130534361507938372) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9887580933094851559428) (lf 1671179) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059301) (lf 102266661453876) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 15302606938) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 8559982879317617229832) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 119858311397466) (lf 14161240211) (lf 14161240211)) (node (lf 12282388647) (lf 900819989488533558) (lf 12282388647) (lf 12282388647)) (node (lf 15101305051) (lf 1130500272888872972) (lf 15101305051) (lf 15101305051)) (node (lf 3244337) (lf 8559982881516640485388) (lf 3244337) (lf 3244337))) (node (node (lf 837756402512576650) (lf 1035951069798908000) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1017928978064244931) (lf 15302344762) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 128108474425509) (lf 1130511269347491872) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457393) (lf 999883785980543002) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597603) (lf 98965107228724) (lf 1597603) (lf 1597603)) (node (lf 1324114368627269666) (lf 12215222326) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 121510062301387) (lf 119860458668122) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224480056518695862450) (lf 1130534362313244752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187975) (lf 14362435670) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 109963242962996) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 1117019166726881382) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 6494001586253917896712) (lf 3195149) (lf 3195149))) (node (node (lf 954846693886673028) (lf 1035927980054724662) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581209) (lf 1035953270835429430) (lf 1581209) (lf 1581209)) (node (lf 69825364418639) (lf 1130494775867523092) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408193) (lf 8191029990041315360788) (lf 3408193) (lf 3408193))) (node (node (lf 270367) (lf 136350985551900) (lf 270367) (lf 270367)) (node (lf 125907571875973) (lf 954875284074168384) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 1130514568150859812) (lf 135805726941351) (lf 135805726941351)) (node (lf 3383707) (lf 909815091565248544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 100064014286859) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 136353133461624) (lf 11879637129) (lf 11879637129)) (node (lf 7449747535) (lf 1026940576035717204) (lf 7449747535) (lf 7449747535)) (node (lf 16577781975) (lf 6493884492663606050824) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 1369129474381430800) (lf 981883683269722164) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 135254830145746) (lf 1130491476527284232) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293463) (lf 8191237149027105013768) (lf 3293463) (lf 3293463))) (node (node (lf 118209782145171) (lf 12886147136) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 9150449853951027707962) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926440472734) (lf 1103478675795738646) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195211) (lf 7674638249566820237332) (lf 3195211) (lf 3195211))) (node (node (lf 35736342749213) (lf 981886979388424220) (lf 35736342749213) (lf 35736342749213)) (node (lf 1468220762757857346) (lf 119859653066816) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 15638257865) (lf 1130525563401519142) (lf 15638257865) (lf 15638257865)) (node (lf 105563317919808) (lf 1044925280483475492) (lf 105563317919808) (lf 105563317919808)))) (node (node (node (lf 145140366835721) (lf 125357211574336) (lf 145140366835721) (lf 145140366835721)) (node (lf 10994520702000933650442) (lf 16644407416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510223433) (lf 119861129461846) (lf 6510223433) (lf 6510223433)) (node (lf 2105589) (lf 8191020976244990836744) (lf 2105589) (lf 2105589))) (node (node (lf 11879587985) (lf 1138814) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 1026922981836144694) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438565960) (lf 1130525561388253192) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326241) (lf 5903624713299868942348) (lf 3326241) (lf 3326241))) (node (node (lf 10805780617) (lf 125358553890900) (lf 10805780617) (lf 10805780617)) (node (lf 4362477601) (lf 116560715481146) (lf 4362477601) (lf 4362477601)) (node (lf 141302345375905) (lf 1130500273828397082) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391835) (lf 882787996242837526) (lf 3391835) (lf 3391835))) (node (node (lf 1008911880453079192) (lf 1117002666804314140) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874309) (lf 1117004871196672072) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407076245678) (lf 1103496269726875696) (lf 131407076245678) (lf 131407076245678)) (node (lf 98965106622492) (lf 909820589123387434) (lf 98965106622492) (lf 98965106622492))))) (node (node (node (node (lf 1204357) (lf 864790093561856052) (lf 1071971067906162768) (lf 1204357)) (node (lf 160531180961796) (lf 136354743648284) (lf 160531180961796) (lf 160531180961796)) (node (lf 12175256455500754599946) (lf 1117018065336205384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 138002265997386) (lf 2007251) (lf 2007251))) (node (node (lf 112711552835717) (lf 963886877550231636) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 7822284277342989189172) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1035947769519194202) (lf 14430150867) (lf 14430150867)) (node (lf 3318163) (lf 7453205256490795139080) (lf 3318163) (lf 3318163))) (node (node (lf 46732801122323) (lf 837768496938434612) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 116560447045686) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 1103496267310956556) (lf 15101305037) (lf 15101305037)) (node (lf 3391797) (lf 8560009903114404757516) (lf 3391797) (lf 3391797))) (node (node (lf 8043618172539877081226) (lf 126459139260518) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1459205866317692932) (lf 1035930177333149754) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9003056068993060733092) (lf 134700912541728) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3252619) (lf 738678305724858400) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 112162400952374) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 112162669690938) (lf 12282290339) (lf 12282290339)) (node (lf 114912724033677) (lf 123158993551456) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 134706147213400) (lf 2007221) (lf 2007221))) (node (node (lf 1302667) (lf 1008926169741606923) (lf 1302667) (lf 1302667)) (node (lf 385063) (lf 13691682868) (lf 385063) (lf 385063)) (node (lf 121510330671253) (lf 136354743697528) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326221) (lf 8560036922513145774088) (lf 3326221) (lf 3326221))) (node (node (lf 954862087250813060) (lf 900822190256619578) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1116998272919437464) (lf 136351656640566) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 105785658223678075989245982) (lf 1103496267847827476) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 8559982885914686996500) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 112162266054684) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1117004870659801152) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108013067185963174) (lf 1103509463061299236) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 10201653259) (lf 8781587015776552484896) (lf 10201653259) (lf 10201653259)))) (node (node (node (lf 11074183301) (lf 981886982408585274) (lf 11074183301) (lf 11074183301)) (node (lf 15637733513) (lf 14228488276) (lf 15637733513) (lf 15637733513)) (node (lf 778319) (lf 123159530176596) (lf 778319) (lf 778319)) (node (lf 1693419988264484952) (lf 630578720528236552) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3288473609) (lf 1867915) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 1035953270701211700) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830145686) (lf 1130496974085505032) (lf 135254830145686) (lf 135254830145686)) (node (lf 3244315) (lf 909801897425715208) (lf 3244315) (lf 3244315))) (node (node (lf 7896026202252887867526) (lf 963880281621315656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523358267) (lf 8043681238323460374586) (lf 8523358267) (lf 8523358267)) (node (lf 53332690018337) (lf 1130517865746268182) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178833) (lf 936830092259754004) (lf 3178833) (lf 3178833))) (node (node (lf 10625612834976808796176) (lf 900825483422728220) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1468229559387799618) (lf 8486511185782886891584) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 16712016073) (lf 1130500274902138922) (lf 16712016073) (lf 16712016073)) (node (lf 116558434197588) (lf 8781442903887011250214) (lf 116558434197588) (lf 116558434197588)))) (node (node (node (lf 13490135177) (lf 105562176995392) (lf 13490135177) (lf 13490135177)) (node (lf 96218878664867) (lf 7822239241346715402292) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085573325) (lf 123159664394326) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007229) (lf 6051207670890045292552) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 100065759117340) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 837769594705231926) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558297154224275530) (lf 1130534357481406472) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 6493920523659648335884) (lf 3211559) (lf 3211559))) (node (node (lf 50029859676187) (lf 116558434123860) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953460897) (lf 9150548933142830039098) (lf 12953460897) (lf 12953460897)) (node (lf 9445746397716005126304) (lf 1130517866014703642) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277151) (lf 999881586957287446) (lf 3277151) (lf 3277151))) (node (node (lf 1335331) (lf 13691240476) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 116561655005256) (lf 57729259970569) (lf 57729259970569)) (node (lf 909361) (lf 1130525564072607792) (lf 909361) (lf 909361)) (node (lf 229387) (lf 936845485422542896) (lf 229387) (lf 229387)))))) (node (node (node (node (node (lf 286725) (lf 100067101958198) (lf 936856480538820676) (lf 286725)) (node (lf 6644097059) (lf 1008923970718318620) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035269) (lf 1026938376207122504) (lf 128107132035269) (lf 128107132035269)) (node (lf 860209) (lf 1103492972534120516) (lf 860209) (lf 860209))) (node (node (lf 352267) (lf 13422362635) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 819754096684089396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085524113) (lf 136353804124246) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018081) (lf 675614716802023432) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 123155503644700) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 8265006136212335362102) (lf 12148056213) (lf 12148056213)) (node (lf 122610245066955) (lf 1103469879031496716) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162411) (lf 8191020978444014092300) (lf 3162411) (lf 3162411))) (node (node (lf 50031738707987) (lf 1117010365533585494) (lf 50031738707987) (lf 50031738707987)) (node (lf 6644342851) (lf 119859250413626) (lf 6644342851) (lf 6644342851)) (node (lf 15504023779) (lf 1130493677161185312) (lf 15504023779) (lf 15504023779)) (node (lf 3440993) (lf 8560009910810986151962) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335431) (lf 1008905281906409524) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 981883686356729908) (lf 15369347237) (lf 15369347237)) (node (lf 120410282221763) (lf 13422805064) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 1117009264881107028) (lf 253969) (lf 253969)) (node (lf 846773498580123788) (lf 105565196386356) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134467) (lf 1117018066946818144) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 7231862342004387381256) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235091) (lf 1116991673835913268) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499289) (lf 8265123229802647207990) (lf 1499289) (lf 1499289)) (node (lf 69825498701915) (lf 1130534357749841932) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522875) (lf 792710506137124876) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305635348) (lf 1117019161626607718) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 7822320312737077985344) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1130534359092019232) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473785) (lf 765699903489130528) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630618117) (lf 1008906378532012043) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 1116998272247857216) (lf 127005875298467) (lf 127005875298467)) (node (lf 990906280989769868) (lf 16644669560) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147447) (lf 1130534363252768862) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 119855828156506) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 954862085505450036) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653250196) (lf 1103463281693196296) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293455) (lf 7674638242969750470664) (lf 3293455) (lf 3293455))) (node (node (lf 1252047979033116695) (lf 12483493946) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1126003273486450842) (lf 7822284280641524072506) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025162911) (lf 1103512760522489876) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211591) (lf 720657310145576980) (lf 3211591) (lf 3211591))) (node (node (lf 10805829783) (lf 125356539822108) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 116561118134336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274569) (lf 1103489671985922086) (lf 7047274569) (lf 7047274569)) (node (lf 10201653276) (lf 747687704002871332) (lf 10201653276) (lf 10201653276)))) (node (node (node (lf 1237127) (lf 1116994971229945914) (lf 1237127) (lf 1237127)) (node (lf 15637717129) (lf 119858311184474) (lf 15637717129) (lf 15637717129)) (node (lf 16040730831) (lf 125358553677908) (lf 16040730831) (lf 16040730831)) (node (lf 17249018089) (lf 6051198663690790535176) (lf 17249018089) (lf 17249018089))) (node (node (lf 9731940489) (lf 15436177510) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 136351522422836) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 1103492968507588616) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440925) (lf 999873890375893000) (lf 3440925) (lf 3440925))) (node (node (lf 10268893333) (lf 1117002668952191048) (lf 10268893333) (lf 10268893333)) (node (lf 3959873583) (lf 1008918479200059450) (lf 3959873583) (lf 3959873583)) (node (lf 1585320401457250336) (lf 1103469879971020826) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424597) (lf 693636811892932630) (lf 3424597) (lf 3424597))) (node (node (lf 106113677910169) (lf 1116998268757737500) (lf 106113677910169) (lf 106113677910169)) (node (lf 4899512329) (lf 125357211500608) (lf 4899512329) (lf 4899512329)) (node (lf 8523735087) (lf 1130525563669954602) (lf 8523735087) (lf 8523735087)) (node (lf 126454038847590) (lf 1044926379995103270) (lf 126454038847590) (lf 126454038847590))))) (node (node (node (node (lf 548875) (lf 15302230151) (lf 1071964470836396100) (lf 548875)) (node (lf 12013838499) (lf 125358956036124) (lf 12013838499) (lf 12013838499)) (node (lf 127557309112516) (lf 8265123239698251857992) (lf 127557309112516) (lf 127557309112516)) (node (lf 974931) (lf 1130525565414785092) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 117661435486294) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 8043618184630142189620) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 123159932829786) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3187075) (lf 7231817306008113594376) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 136349643374620) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 9150449851752004452406) (lf 3691307031) (lf 3691307031)) (node (lf 9224371956933029675162) (lf 1130494775330652172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309867) (lf 7231817308207136849932) (lf 3309867) (lf 3309867))) (node (node (lf 102815008776339) (lf 1117012564556841050) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235326147) (lf 123157785346106) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1103478676466827296) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 792718202718519322) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 12080021515) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 837769597792239670) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981896882577490058) (lf 14362968150) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 1103509466014089296) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 1008923973335646294) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 7896107282434980642868) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 15033417824) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 8560027915313891016712) (lf 3293449) (lf 3293449))) (node (node (lf 117110136316053) (lf 900819991233364022) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953493657) (lf 1026943872557383734) (lf 12953493657) (lf 12953493657)) (node (lf 69825364451415) (lf 1103472078591655956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277119) (lf 1044912086343942156) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 119858310889500) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 1026930679088742464) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608643239) (lf 1130500274499485732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3219847) (lf 8781442900588476366880) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 12214951990) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 119860459044954) (lf 11208532105) (lf 11208532105)) (node (lf 5436465227) (lf 117661971955796) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 5534653800828964536328) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 1035951068658057312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1071953480082866342) (lf 8265123228703135580212) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5839151127) (lf 1103466580228128776) (lf 5839151127) (lf 5839151127)) (node (lf 3211543) (lf 7453367386077380771848) (lf 3211543) (lf 3211543))) (node (node (lf 100615985504407) (lf 981890282084319296) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559227) (lf 1026926280639512634) (lf 12953559227) (lf 12953559227)) (node (lf 8265145767599913156766) (lf 1130491477466808342) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3342663) (lf 7674593213570546450452) (lf 3342663) (lf 3342663))) (node (node (lf 14966579351) (lf 900822184887795740) (lf 14966579351) (lf 14966579351)) (node (lf 6912925769) (lf 963875881829974080) (lf 6912925769) (lf 6912925769)) (node (lf 128108608659657) (lf 1130517866820010022) (lf 128108608659657) (lf 128108608659657)) (node (lf 100065759780918) (lf 8781532974780047196196) (lf 100065759780918) (lf 100065759780918)))) (node (node (node (lf 1188989885118226436) (lf 963875882433953856) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1908873) (lf 136354744074360) (lf 1908873) (lf 1908873)) (node (lf 1071978771065200842) (lf 14228111444) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2105595) (lf 7453151213295266594824) (lf 2105595) (lf 2105595))) (node (node (lf 10805715081) (lf 16644137080) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 7822257256844736544822) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 134699301928968) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 8781695088973470040072) (lf 3211553) (lf 3211553))) (node (node (lf 88520954912905) (lf 963886878691082324) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732696719620319854622) (lf 7896161328929044070458) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 123710025113761) (lf 1103473178505953306) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277145) (lf 738672808166719510) (lf 3277145) (lf 3277145))) (node (node (lf 123708011454617) (lf 1008916274136809500) (lf 123708011454617) (lf 123708011454617)) (node (lf 7047159881) (lf 12885934144) (lf 7047159881) (lf 7047159881)) (node (lf 16040902830) (lf 1103489672657010736) (lf 16040902830) (lf 16040902830)) (node (lf 10201653374) (lf 8781695105466144456742) (lf 10201653374) (lf 10201653374))))) (node (node (node (node (lf 9518817198302440800260) (lf 11543830654) (lf 1071967769371279434) (lf 9518817198302440800260)) (node (lf 15235113123) (lf 123153758814236) (lf 15235113123) (lf 15235113123)) (node (lf 127557309112456) (lf 1008916276150272072) (lf 127557309112456) (lf 127557309112456)) (node (lf 2023669) (lf 1103496271471706186) (lf 2023669) (lf 2023669))) (node (node (lf 9887580933094851559428) (lf 1671307) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 837768495193604148) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1117018066544164954) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 6051252706886319079432) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 123156846280800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 125358017265718) (lf 12282388631) (lf 12282388631)) (node (lf 14832853205) (lf 1103489670241091596) (lf 14832853205) (lf 14832853205)) (node (lf 3260721) (lf 7231844329804901122060) (lf 3260721) (lf 3260721))) (node (node (lf 981871590588432522) (lf 15033630816) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 1117018064396681274) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1103492970118201376) (lf 128108474179749) (lf 128108474179749)) (node (lf 3482023) (lf 1044919782925336602) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 98964502642699) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1324114369164140578) (lf 100067101884470) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 114912724082829) (lf 125359359623264) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 134705073340504) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 1117010364392734806) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 9150485879449511854132) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 126459139047526) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 7231871349203642138632) (lf 3244301) (lf 3244301))) (node (node (lf 954862087250813074) (lf 12215058486) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2040001) (lf 15302311990) (lf 2040001) (lf 2040001)) (node (lf 105784551419033653416149022) (lf 1130496974890811412) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440961) (lf 5903651739295679725588) (lf 3440961) (lf 3440961))) (node (node (lf 6375612447) (lf 819754091852234780) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 1008918479602712640) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365787996386) (lf 1103496268921569316) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3441023) (lf 8560199065293870940192) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000375941) (lf 864793392096739386) (lf 10000375941) (lf 10000375941)) (node (lf 15637815463) (lf 13691617406) (lf 15637815463) (lf 15637815463)) (node (lf 647243) (lf 119860995244116) (lf 647243) (lf 647243)) (node (lf 16577781943) (lf 7231754255613330292744) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 123154363039840) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 1026943872423166004) (lf 11879702701) (lf 11879702701)) (node (lf 122060220809366) (lf 1103472077786349576) (lf 122060220809366) (lf 122060220809366)) (node (lf 3326231) (lf 8560172030501967134728) (lf 3326231) (lf 3326231))) (node (node (lf 118209782210711) (lf 1116998270905679936) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 864793391492759610) (lf 12685058221) (lf 12685058221)) (node (lf 1004422578034032798) (lf 1130500273559961622) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244363) (lf 792714904183635988) (lf 3244363) (lf 3244363))) (node (node (lf 35736342732817) (lf 125356808290332) (lf 35736342732817) (lf 35736342732817)) (node (lf 1468229558850879554) (lf 9150566950839874437184) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 136904835899593) (lf 1103509463195516966) (lf 136904835899593) (lf 136904835899593)) (node (lf 105563317952576) (lf 1071946878650351652) (lf 105563317952576) (lf 105563317952576)))) (node (node (node (lf 10268778629) (lf 12885426187) (lf 10268778629) (lf 10268778629)) (node (lf 1342097980609806346) (lf 1409150) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5436416017) (lf 9150566962934502342742) (lf 5436416017) (lf 5436416017)) (node (lf 2105565) (lf 8559955857719852957704) (lf 2105565) (lf 2105565))) (node (node (lf 14027071633) (lf 136348502573176) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 8486340043499488362550) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495457864) (lf 1103509461182251016) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195173) (lf 6051198665889813790732) (lf 3195173) (lf 3195173))) (node (node (lf 720660063086346376) (lf 1035944472729141332) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926222913568) (lf 9150539925943575281722) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564942032) (lf 1103489671180615706) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440987) (lf 909809594007109654) (lf 3440987) (lf 3440987))) (node (node (lf 1008911880453079184) (lf 123158993305628) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120437257) (lf 7896161336625625464904) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 1130517867491098672) (lf 131407076245678) (lf 131407076245678)) (node (lf 100064618266652) (lf 1044928579018358826) (lf 100064618266652) (lf 100064618266652))))) (node (node (node (node (lf 1335429) (lf 864790088797028363) (lf 8781695128555888640080) (lf 1335429)) (node (lf 11611185315) (lf 15301853212) (lf 11611185315) (lf 11611185315)) (node (lf 1486230763019452426) (lf 125357748371528) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007219) (lf 1103503968053215306) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 1008922873824018516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511117) (lf 8043645206227906461748) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 136354072559706) (lf 14698586323) (lf 14698586323)) (node (lf 3326211) (lf 7674566185375712411656) (lf 3326211) (lf 3326211))) (node (node (lf 46731190509573) (lf 864790094702706740) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107986125593821334) (lf 954863185017077814) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832804045) (lf 1130517865075179532) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 738667310608580620) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 1867928) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342723) (lf 136351925076026) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099004218327990436) (lf 1103503965234642976) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375481) (lf 8560027928508030550048) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483101701) (lf 954863185621057590) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 981886984891613242) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301325) (lf 1867980) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 138004682096728) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 1008926172627337306) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 112162266660916) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364932) (lf 136354877866086) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162383) (lf 8781397851398063046664) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 112162669527098) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 12214845494) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 1130517865612050452) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178821) (lf 6051252713483388846100) (lf 3178821) (lf 3178821))) (node (node (lf 253975) (lf 12080021532) (lf 253975) (lf 253975)) (node (lf 8412670172896167502018) (lf 7896161332227578953792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365787996326) (lf 1130534359360454692) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 11543830539) (lf 999887084515426336) (lf 11543830539) (lf 11543830539)))) (node (node (node (lf 13221666949) (lf 125356808921146) (lf 13221666949) (lf 13221666949)) (node (lf 1450149) (lf 1117009267364134996) (lf 1450149) (lf 1450149)) (node (lf 909391) (lf 9150593983432754987092) (lf 909391) (lf 909391)) (node (lf 206716307161192) (lf 8559919828922833928200) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5435957257) (lf 136354743771256) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 15302295604) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1103478674856214536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277083) (lf 8560199052099731406856) (lf 3277083) (lf 3277083))) (node (node (lf 7896026205551489900678) (lf 981894680130830408) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362526767) (lf 8265042167208377647162) (lf 4362526767) (lf 4362526767)) (node (lf 53332689952801) (lf 134700241453078) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 8560226080294565445652) (lf 3244369) (lf 3244369))) (node (node (lf 10625756950164884652048) (lf 112163071459356) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646665) (lf 9150593972437638709312) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1130511270018580522) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 117657945825366) (lf 882796792335859750) (lf 117657945825366) (lf 117657945825366)))) (node (node (node (lf 7379382255801213173892) (lf 105561572507659) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 8043600170231632674868) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573321) (lf 9150593984532266614870) (lf 123709085573321) (lf 123709085573321)) (node (lf 1810621) (lf 6493929528659879837704) (lf 1810621) (lf 1810621))) (node (node (lf 1543675923) (lf 102264782405660) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 7379562420672666271798) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275482) (lf 1103463281961631756) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 7231790286609372577804) (lf 3227943) (lf 3227943))) (node (node (lf 32437539397651) (lf 1008923974476496982) (lf 32437539397651) (lf 32437539397651)) (node (lf 1153027620096835744) (lf 963872583295090746) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1153045214564843680) (lf 1130525562596212762) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3318163) (lf 1044917583902081046) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 1008922871206674460) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 9150539933640156676168) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944145) (lf 1103509463866605616) (lf 7449944145) (lf 7449944145)) (node (lf 136348502523932) (lf 999895880608448560) (lf 136348502523932) (lf 136348502523932)))))) (node (node (node (node (node (lf 548869) (lf 105564660097088) (lf 8560226106682844512324) (lf 548869)) (node (lf 6644129827) (lf 125358687567900) (lf 6644129827) (lf 6644129827)) (node (lf 114912455598217) (lf 117661166649416) (lf 114912455598217) (lf 114912455598217)) (node (lf 663601) (lf 1130517868833275972) (lf 663601) (lf 663601))) (node (node (lf 614411) (lf 13422911560) (lf 614411) (lf 614411)) (node (lf 837765199746654346) (lf 7084387492795500675124) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1008921229322191048) (lf 1117010363788755030) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17248821441) (lf 8191029983444245594120) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 15302066204) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1026926280371077174) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 1130491476795719692) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 8559955859918876213260) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 1008926173499752538) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 614467) (lf 9150566947541339553850) (lf 614467) (lf 614467)) (node (lf 15369789635) (lf 1103473178908606496) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 738675007189975066) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 125356406267956) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 125356406571060) (lf 15369281669) (lf 15369281669)) (node (lf 8043708269824413548682) (lf 125358554316884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 134704133767248) (lf 2056419) (lf 2056419))) (node (node (lf 385041) (lf 116557293273172) (lf 385041) (lf 385041)) (node (lf 846771849111306380) (lf 9150449850652492824628) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 125359358984288) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 7453223270889304653832) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283283) (lf 98966248079412) (lf 117110136283283) (lf 117110136283283)) (node (lf 2039991) (lf 1026940574022451254) (lf 2039991) (lf 2039991)) (node (lf 53332690034719) (lf 1103464382010146836) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162431) (lf 909804096448970764) (lf 3162431) (lf 3162431))) (node (node (lf 1279039888305635340) (lf 126454038773862) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377182403) (lf 7896107289032050409536) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047274535) (lf 1130494776941264932) (lf 7047274535) (lf 7047274535)) (node (lf 3506553) (lf 7674638256163890004000) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483200005) (lf 1035927978913873974) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1035937877001551944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 136353133084792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 1103512766159634536) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 119855223881739) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1026938374864945204) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1130484879457419272) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 792708307113869320) (lf 3326223) (lf 3326223))) (node (node (lf 10256777044239291965458) (lf 1116994972370796602) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1126003273486385306) (lf 7896071256936496496698) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245099727) (lf 1130534358286712852) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227975) (lf 8560009907512451268628) (lf 3227975) (lf 3227975))) (node (node (lf 14966595743) (lf 12214255644) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167501956) (lf 9150539929242110165056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755017) (lf 1130511269750145062) (lf 66527500755017) (lf 66527500755017)) (node (lf 11543969927) (lf 8781397866791225835556) (lf 11543969927) (lf 11543969927)))) (node (node (node (lf 1368199) (lf 900825487650652224) (lf 1368199) (lf 1368199)) (node (lf 1450121) (lf 125359359361120) (lf 1450121) (lf 1450121)) (node (lf 14966972619) (lf 126458065109076) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315284712) (lf 6124985639985762959368) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805715085) (lf 1117019160485757030) (lf 10805715085) (lf 10805715085)) (node (lf 3959840803) (lf 12080627764) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769431) (lf 1130514566271811592) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490077) (lf 1044909887320686600) (lf 3490077) (lf 3490077))) (node (node (lf 88520954929289) (lf 109961364357192) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523309111) (lf 125358017298490) (lf 8523309111) (lf 8523309111)) (node (lf 1585320401054597152) (lf 1130491477735243802) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490133) (lf 6493974572352735019030) (lf 3490133) (lf 3490133))) (node (node (lf 123705863954585) (lf 105561572507676) (lf 123705863954585) (lf 123705863954585)) (node (lf 5973352521) (lf 126456722931776) (lf 5973352521) (lf 5973352521)) (node (lf 69826438291535) (lf 1103509463463952426) (lf 69826438291535) (lf 69826438291535)) (node (lf 1245319) (lf 1071947978161979430) (lf 1245319) (lf 1245319))))) (node (node (node (node (lf 286739) (lf 1409035) (lf 8781695121958818873412) (lf 286739)) (node (lf 15235063971) (lf 14630469660) (lf 15235063971) (lf 15235063971)) (node (lf 114362699776136) (lf 981894678385999944) (lf 114362699776136) (lf 114362699776136)) (node (lf 974899) (lf 1103509465208782916) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 123158993305611) (lf 1663115) (lf 1663115)) (node (lf 103915728511147) (lf 8264979113515059462196) (lf 103915728511147) (lf 103915728511147)) (node (lf 1008921229322158224) (lf 9150593986731289870426) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195139) (lf 7674539163777948139528) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 10201579548) (lf 14161207443) (lf 14161207443)) (node (lf 7986405415) (lf 864791192469504054) (lf 7986405415) (lf 7986405415)) (node (lf 9224371956933029609626) (lf 1130496974353940492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178801) (lf 7453178237092054122508) (lf 3178801) (lf 3178801))) (node (node (lf 120409073901723) (lf 119856969007194) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 9150593969139103825978) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 1130500274231050272) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309935) (lf 909811793030365210) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335443) (lf 12080734260) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 981884785868357686) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 125358956970074) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 1130531063778312272) (lf 1859763) (lf 1859763))) (node (node (lf 9961593105864873607178) (lf 1008923970718318603) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3288719399) (lf 8265042163909842763828) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1117015861346893920) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 8781388844198808289288) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283269) (lf 954863186761908278) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482905) (lf 123157516910646) (lf 1482905) (lf 1482905)) (node (lf 69825364451407) (lf 1130493676355878932) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309887) (lf 6493929535256949604372) (lf 3309887) (lf 3309887))) (node (node (lf 2214846491) (lf 15302230044) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 109964048269376) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 1103489671851704356) (lf 131407277777063) (lf 131407277777063)) (node (lf 3416479) (lf 882793493800976416) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 1116992772206690358) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 15302492332) (lf 15637733541) (lf 15637733541)) (node (lf 663631) (lf 9150548947436481200212) (lf 663631) (lf 663631)) (node (lf 16712130775) (lf 5682227753418909384712) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1026940573888233524) (lf 1450033) (lf 1450033)) (node (lf 6376054807) (lf 1130488177992351752) (lf 6376054807) (lf 6376054807)) (node (lf 3227927) (lf 7674728314962298044424) (lf 3227927) (lf 3227927))) (node (node (lf 118208171548823) (lf 125357211713600) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 8486367067296275890234) (lf 12685107381) (lf 12685107381)) (node (lf 1008928926708973726) (lf 1130494776001740822) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3457353) (lf 747678907909849108) (lf 3457353) (lf 3457353))) (node (node (lf 999887088878043286) (lf 112162668757020) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6912925763) (lf 8265123235300205346880) (lf 6912925763) (lf 6912925763)) (node (lf 15638257893) (lf 134701315194918) (lf 15638257893) (lf 15638257893)) (node (lf 100065759813686) (lf 936838888352776228) (lf 100065759813686) (lf 100065759813686)))) (node (node (node (lf 1188989885118226436) (lf 1008911876090232843) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1044931881714614408) (lf 15302230142) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1712209) (lf 1117009264277127252) (lf 1712209) (lf 1712209)) (node (lf 2056413) (lf 7674512142180183867400) (lf 2056413) (lf 2056413))) (node (node (lf 11879456905) (lf 1106046) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 7896044233139708969014) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865737) (lf 137997836812296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 5534689831825006821388) (lf 3244321) (lf 3244321))) (node (node (lf 10805780629) (lf 981901277200597076) (lf 10805780629) (lf 10805780629)) (node (lf 11732696716321784971294) (lf 8265096210403906191418) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 141302345490593) (lf 1130494776270176282) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342681) (lf 747680007421476886) (lf 3342681) (lf 3342681))) (node (node (lf 864779649745617040) (lf 125357747929116) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5973286921) (lf 1116998269160849472) (lf 5973286921) (lf 5973286921)) (node (lf 131407076245678) (lf 1103492971191943216) (lf 131407076245678) (lf 131407076245678)) (node (lf 10201579531) (lf 792726998811541546) (lf 10201579531) (lf 10201579531))))) (node (node (node (node (lf 1106053) (lf 819754097288069172) (lf 999913472794493008) (lf 1106053)) (node (lf 8338730055520019054755) (lf 126459138850844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249731208) (lf 1035953272043389000) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056437) (lf 1130517869235929162) (lf 2056437) (lf 2056437))) (node (node (lf 1206973497100812292) (lf 136353133158520) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915460059277) (lf 7379562419573154644020) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 125358956331098) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 6493974564656153624584) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 15302230168) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 13691699254) (lf 12282290327) (lf 12282290327)) (node (lf 14832853197) (lf 1103492968776024076) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 7674566187574735667212) (lf 3309873) (lf 3309873))) (node (node (lf 981886983952621706) (lf 1117015863091724384) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 46734143692867) (lf 125356808847418) (lf 46734143692867) (lf 46734143692867)) (node (lf 1099005867797004484) (lf 1130514567882424352) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3359091) (lf 1071941381092212762) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1089541) (lf 864791193073483830) (lf 1089541) (lf 1089541)) (node (lf 1324114369164197927) (lf 864793394579767354) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 112713566560397) (lf 15034056800) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 134705744511064) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 117656804900950) (lf 1433745) (lf 1433745)) (node (lf 385067) (lf 1008918478797406260) (lf 385067) (lf 385067)) (node (lf 1531272257522401300) (lf 16644866168) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260685) (lf 7674593206973476683784) (lf 3260685) (lf 3260685))) (node (node (lf 7822230218758660702340) (lf 100065759707190) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711688345) (lf 125356540411958) (lf 16711688345) (lf 16711688345)) (node (lf 105785658228184424664121374) (lf 1103478675661520916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506497) (lf 7231817312605183361044) (lf 3506497) (lf 3506497))) (node (node (lf 2080595991) (lf 837768490630152220) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 125358017347648) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 134701180977188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506559) (lf 936836689329520672) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074117765) (lf 864793392365174842) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 981901278542774356) (lf 1368201) (lf 1368201)) (node (lf 6375989323) (lf 981901275455766612) (lf 6375989323) (lf 6375989323)) (node (lf 16577650871) (lf 7453115184498247565320) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957261) (lf 123153758814219) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 123157382692916) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553951382) (lf 1103473177297993736) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162395) (lf 8781532959386884407304) (lf 3162395) (lf 3162395))) (node (node (lf 6715326495144419672198) (lf 105563317846080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362559543) (lf 7822320309438543102010) (lf 4362559543) (lf 4362559543)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297)) (node (lf 3260747) (lf 882786896731209748) (lf 3260747) (lf 3260747))) (node (node (lf 53328528777233) (lf 12482723868) (lf 53328528777233) (lf 53328528777233)) (node (lf 1468229559387750466) (lf 981890280339488832) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 16712016101) (lf 1103512761730449446) (lf 16712016101) (lf 16712016101)) (node (lf 109961364430920) (lf 765703202024013862) (lf 109961364430920) (lf 109961364430920)))) (node (node (node (lf 10268844169) (lf 12886040640) (lf 10268844169) (lf 10268844169)) (node (lf 1342104577880973322) (lf 6863008549512073887796) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12396644407632502259728) (lf 981902374967394390) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105533) (lf 5682272789415183171592) (lf 2105533) (lf 2105533))) (node (node (lf 14027202705) (lf 11543969820) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 102266795671606) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 1130531058946473992) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 6124985642184786214924) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 14228324436) (lf 1269787) (lf 1269787)) (node (lf 12953559217) (lf 954865384040333370) (lf 12953559217) (lf 12953559217)) (node (lf 1013431976714698912) (lf 1103492969715548186) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3539291) (lf 936831191771381782) (lf 3539291) (lf 3539291))) (node (node (lf 8265006124671624741008) (lf 1671196) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57730333745221) (lf 8265096218100487585864) (lf 57730333745221) (lf 57730333745221)) (node (lf 909417) (lf 134701986283568) (lf 909417) (lf 909417)) (node (lf 117656804573212) (lf 882802289893998640) (lf 117656804573212) (lf 117656804573212))))) (node (node (node (node (lf 1597573) (lf 963869285364187188) (lf 1044957166320730200) (lf 1597573)) (node (lf 15369281699) (lf 15435874332) (lf 15369281699) (lf 15369281699)) (node (lf 12175256455500754599946) (lf 126457259802696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439))) (node (node (lf 918813498284261508) (lf 1035944471588290644) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460010125) (lf 8265006135112823734324) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 14630764634) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 720650713075810312) (lf 3482023) (lf 3482023))) (node (node (lf 46732801187861) (lf 125356406407220) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499317) (lf 1026938374999162934) (lf 1499317) (lf 1499317)) (node (lf 1826911) (lf 134699570364428) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 6272640659568023879692) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236557) (lf 136354743910520) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 12483280954) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099005867796758692) (lf 1130525562998865952) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408249) (lf 7674593220167616217120) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630585349) (lf 963870384875814966) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 12483657786) (lf 12282355879) (lf 12282355879)) (node (lf 121509793800333) (lf 136354744336504) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 1103509466953613406) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 125358956437594) (lf 1695883) (lf 1695883)) (node (lf 909359) (lf 8265096207105371308084) (lf 909359) (lf 909359)) (node (lf 1098999269653364884) (lf 15436071014) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211535) (lf 765686709349597192) (lf 3211535) (lf 3211535))) (node (node (lf 47832447049751) (lf 954865385785163834) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959775259) (lf 1116992771602710582) (lf 3959775259) (lf 3959775259)) (node (lf 123710025195727) (lf 134700107235348) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195205) (lf 6125039689778361270292) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 837769590141796380) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 8043735284817523802176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 1130496976098770982) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 105562176487435) (lf 1044923081460219936) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 13221798021) (lf 13221798021)) (node (lf 15637815461) (lf 125358956707930) (lf 15637815461) (lf 15637815461)) (node (lf 7449862223) (lf 1035953272848695380) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 5534689829625983565832) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288604689) (lf 15301927038) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1117018063994028084) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1130500272620437512) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293467) (lf 936823495189987336) (lf 3293467) (lf 3293467))) (node (node (lf 7896026205551422750854) (lf 1008916277895102536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523358263) (lf 9150485882748046737466) (lf 8523358263) (lf 8523358263)) (node (lf 53332287299617) (lf 1130525562327777302) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342673) (lf 999880487445659668) (lf 3342673) (lf 3342673))) (node (node (lf 10625756967207516225564) (lf 981890277923356700) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5436416069) (lf 1035953271506518080) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 1130514568553513002) (lf 1957999) (lf 1957999)) (node (lf 119856969080922) (lf 8781532975879558823974) (lf 119856969080922) (lf 119856969080922)))) (node (node (node (lf 1138699) (lf 963880280480464968) (lf 1138699) (lf 1138699)) (node (lf 102815948431523) (lf 8264961099116549947444) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085556937) (lf 15302574166) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058959936684220) (lf 7231799291609604079624) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1812111379) (lf 105563317338140) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 7822284278442500816950) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224209946) (lf 1130484879725854732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 7453151215494289850380) (lf 3260711) (lf 3260711))) (node (node (lf 50029725442067) (lf 125358688108630) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 8265123232001670463546) (lf 1597507) (lf 1597507)) (node (lf 1153045214430625952) (lf 1103512760925143066) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3342687) (lf 1071939182068957206) (lf 3342687) (lf 3342687))) (node (node (lf 2885984291) (lf 125358553333788) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 954873080621727816) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944113) (lf 1130531061630828592) (lf 7449944113) (lf 7449944113)) (node (lf 9060728860) (lf 1044931877553242160) (lf 9060728860) (lf 9060728860)))))))
set_option maxRecDepth 524288 in
private def p30956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22415288108bcf19a40e281c703d235246be830d167a2ca42928b2e8a6345146b982b10cd2179c42f8849167a212c59491570df21eac38782d3019e038c0668d7b0a6240f46c086811af9217e2f391450ce219ac1b3830d14ea23bc6a48157005e0a2c15082251971179e8a286710cd628fc42f8af7061a35240ab802f05160a841128b9286b335bc8a28d73056219c433591530bce359c1ac9045147e218c4308b5106be2bdc8ab86fd064a1e6c38482771ae20a2c10582a908a7039c0f743598bce359c8a9915500ca35bc8a28d7322960c941ac80cf03dd0d668a58309056245641ad835911e6455c380877d0d8a114c47880ae88a7112c06685f101ea36042298d7aa2af19ac8ab51598cd621dc16987130f361bf48abd08b046243d46b845e79ade45146b982b10cd606cc1b980df16a221d45f682d321120d9c389844b0f361bf411b85f10bce36028a9d15522a607146b351559ade18ac30f866b1a920c74186914b15ed454e0d691451ae60ac4334862b0c3e19ac1b980df16a221d45e98bed2296422418e852f039a35f28a8d0bd228f092c1505145a28a451c1ad86170c4e097413485991971453e53a83671465452e8a58357229b0d9c5f6514b967a45261ad8b0aa28f189c30b825d04d216645f082d714d5451630b86270cd6097413485991725450e1af8af6a28309e4384879b0dfa43cc89fc5a10bd5065e1be81c3032d066e0e4819aa27b039c863513b88ca17c281cd039199d14c6225846908ca11ac298908901c638ac70b84f91af514c60c185311af944e623280cca26f0ab41578dbea26b36fc11b82310b4e07f46f482651b5144ce2d085eca2630e1c00a512f81ca440a3c9c0b501761e4a896c0c90be144ae3d58704a25300e404a5127840216a411c51258f361bf2891c6ef0d531e6c3545121815e435c0a3511f81c602ba88ec6010bfe38ba88dc3ef1c351a461008690a233037c06d8cd2a22f17845f65115a0f619726d1c26d1b4505b6027816ca22700ec035507da0fa1972888c5a91b911ace3d686b2a21f0c24845510d8f5a1c1a86ad0d50df9442e04480eb013944260d7819f015e0254883c6bd0f561ac2882c3ef1bc5440e044804d0139425e3358b988d37118484b468d8df21c04346869b0d4a1d2c86646958d2a440636080aea1ff18046f050fd815e1af4360868d0d2a1a943a390cda19a01ba87dc79b0e8d43e614a8286a1ef1c043be874a9b4717fc6d150f583f60a2a879c201046543c6231845d0cd2425c6f890ef8aaa131c876c5a9070e0f6a84bc0890cd2425a875c387099e0f6a874c5e1193d1a4611886fb0d221c1c13a419b8116066a873c5a907b14396334845308be378481e8de4a1c701ac0018140a1c3024c86fc2d30d661c463d68710a1bb023c23080cca1b7435c05750d3a1a602ba86cc79b0d9d435e36790d58f361b02869c6c320a60502868c60119d51c5e34d8716a19f18046bd50cd800e0f52865c083010a35c2864c0e301b633aa863c0890f2543163d586caa18700f406c90c180d6421e05790870d4942fe3c686dca17b19ac108828aa137426c37c508f8cd242148448e3308b6423a85dc1b7028142e63d586f8a16f1eb436c50b5855242ce105828aa16319a421b84351c2638cc227838107be42b472284670aa215542ab84c7208542be3d58742a15b113c0dd80af0d7a1b0434686950eb61d1c23b852107a542ae3d686be8eaf1b743c68756a12b425436250a980ae0272853c10302ad4296001806aa14708c4850c6d10f1a1bfa84fc14100d64276365909b8f561a9284cc4d302b9425e21a842aa0a3023c82850958462424e34d8700a1231c04057869b0d89066e33586690335423e81e8e44a11b022c0cb508b840208c20cdc10b0335422616980af0e1e421e3d586bca10b038c169870f0d1a1af422780ae8f27015404e469f8d3e1e4a819d0330cb5418e27884730b92418a3d8c6390752147425e46a18d421e9a351c6a30f61420e0c081a4a1031d9c17086a10e3e0bea83fc11702e941f617d907b8f3e1c6e3d7871a8d471a8c3ce865e8c23184417d50798c7e197a83bc765096541d624b84fca0e70b7c17d507180f610523b2c7a30ec91dc63b887b30dc141be3b0906d8f661dc23b5c7b30ed541ae372871d8f461c72834c02f0062163a833c21505920a12832c2c70509418e32d90618ac212463d087a30f09121e24380b90921165e31b8596a0bf125425843018602041c098505d82c2040c098505ba0b60fa476f505b87ce0fb477150598f561c3a1a4c66b06911c9e3d58726a0af0d4c33f416d80c603b40b6807ca0ab1d24829c78d0da1083e05f80c500690836106820f0c654146233842ea09f03b40e2816703dd413628d84449e673d7c2658f328ef31eac3bc504b8a3611220fcc0b3018207d20f9c1f9016a07ca522ca4506a22d4a824c56d08c6123a823c0c703e941163358b9ea0870f4c23b87430f561d6a26dc4db0c461352820c5730ae219fa81fc56b0ad219fa81ccce709f233ca2a7c08f071240e22a5c54f0192152a81ec1c70ada118c2a8503b80c603c4203807ca07310c42308426a06f18a430d90358a3619fa23ec47d090a0332819c79d20631ecc3d8502f82260652816c6450cbd40ae24f84a1006940a610882c7048d409e2909025893213ea61cc4731871) (ReplayFast.packedGroup 6 0x423c6f2833f15ed423e0d680c9018e02ec334866b051600cc217908908b2387a368c2bb061a036c8948b91010606b4368908f0d02117c8bc5157a2ee02ba5c8c2bb22e606b406480c701762e448ab86fd0f361cac1b686810be236028bdc0c70f720cfc859837b0f2606044e047b98cd219ac3dc8af0a22f0af406d80af0d821e6c37e9117046544a606480c70be11e663d787990c251b460d686d0a15304f4315861f063a14c282cc0830576031c05d866b067e06046f2828b052207ec690823101a200e404990590e01369e18682bb035a071c368d14b0da21e3437f917e972335f40e38d668f73147c09e861f0cd618a457d852d09ae2bba0f2c30b027a45cc06480c7017619a4315861f0cd618a46b78d89038e0c746e981e50d9e13e46e4842f09ba00cc267828b1b7e0cfc577835f16f91b3e334866b22f60d5c1af8b8883cb031c06481e50d9d1e4e334866b16062f5c1b38b4883cb0c2c6c481c71ba645cc6b7866b0d021e4c6df833f16aa07944a44793861636240e38dd3018e1a0415f845b22e635bc04181ad019202ec334866b051600cc2178dc909f22f5c1bd8dc301b64222367c5f11bb11b2e15782d2861706b418586cb01b20aec84f46cb861645cc36580d9035a031c6b78101229644a485486cf1a1a06743cd8d330e561e4c6d38dbf056e0c4619f83688617074409e9173039e147c36580d9018e0c346b78311061644a46868b91033a34cc3c98da7231245cc6b78dbf067e0adc6998083035a19c4336866b1b860df41508305150e0bec390873b0f7219ac5aa908908ba1a0a6d3c291052a370c6d382b1231b00f4169806b0d521c4a5c8d1291a1a45cc6b786cb01b206b406381db17221bc41b2833f0f1a36fc38a829105a6370a894d1731ade020c36580d9035a067c0ed86f10f1a1adc8945189810606b406480c705220a6c6df8da7056e0cfc0ff82730be21c1c6ec90e38f5a11748ad4b918202020c87181868d971b2c1868b90a26f421c03950e38cd21b6c36c879b0f5a1b3c376814303ba35ae26385570a952e46365835706be45cc6b781d1016a02ec337866d0cd627640ce819f03b234cc6868b9100aa027c6e8857f087611fc6e383f916c11b2e06c9173035a35ac6b7808322961b2c36887ab0f1a1a9436190e3015e44dc8c3cda7230b00f4035513781b202d405d806b006e00e4686829b013a370c14a9136a2bf00e48c650e386e6457c6e14d6b81b245cc0d69193230a35cc8718d6b051a461c6b850e381b245cc0d680c9018e07f484f90e3057a1df46c08701232146160d69193230a03648a586cb0f561a948c48d13232b00e4035519381b20abc84f5189835a452c368878d0dfe1b2c3d586a501b203240639189213e01ac15e8005007a462c8c8c235231f16842fa518d833e024a8c5cdeb051a36f28c4c1ad01b2461e15a909ea30b06b48c2914b0d961eac35286d10f1a1bfc06c81ad0192031c84f806b055e0ad415e8005007a42cc11a82910b4217d46f5518581b245cc0d680c7213e0abc15a8d73052235c28c1c2bf1bd546061f283d4a2ff031c05d866b211608c487a8d8aa13f438c3be87010462003c002909ea1c71ab436990e2a1ab435411b517d8be236928bdc6690cd62cac1ad8af0a2f302bc1b691778d861e3439651759b160a346c2517382ee065a8b8c5f11ac545be1488d00a2db115c057516b820206dc042833f061a061c8a59169a1b21b6a855c015015e42ac347470d8efa1c32859c66b1b5a376c04690b2a2cb45946c0428d84160a328b3c74707a5459619f8dea8e831e6c3a05163858236fa8b0c7310e990a46044866b05220a1a8afc44b08ba37648aec2c50be1441e88380aea2b71afc0575159867e376a8aac08d1485454e6bd8374851b19ac046828d0511454689181da9a73189c30f85ba9a5f00e401d8d2f19fe0a6c69c514f8d521ad28a5c1010281451e19f8272a287126429084fca19f021413950bd85820a2a521c66b14851c8e3d78722a15303640d881db0282436437746bb8e621aea82cc77d0d710a6e04480e9053642a26bdc5e70e69290e10882c70515217e491884992ee047c48547a38e1a005434cc77d0d311e866af86811ac51a8635087668ee712442b147638c7e1972382c7af0ee5179e3d187a086b31b14057423f8f5e1d8a0cdc2e105f5065e8a283590336212433886690cda19ac382823f032e1a4211fc8490ce218ac30f831d047e42f412583210542179a382c8490ce218ac30f83710bce14c418e823f22a114c61b8866b0e090d66335853106b20dc4382d14b228641121acc53110be45146b982b10ce20d646b890cb1af60a846b782610402333c13a80db0e0a23be82c82d286b319b433891450a621a441be833306b235cc1648d81135619a452146918cd623ba298c359228a35cc1588309047e35bc19083250a620b246c086911ace06cc1b980df10ea117484446919b0235cc33490cf0d22290c5f650cf9b0235cc334904514871a046be903d219d1a461ad89aa8bcf19ac51f8a7506b6290a298cd7121961a421acd1450ce219b48a38d6f06b214c41be83210bcd451e424866b217a35ec8a38a3f14ea0d6c1908a42a28f19c48a34d7b8ce2451c42f48efa2962d4242fc66b229e28fa298d145109219c4336822f06b20dc41be8321066614c2424c671011a)) (q (ReplayFast.packedGroup 6 0x359e33582ab0562033414580e91bb535363358d971bbe385c06c808d14860b2414dc28b07d6372410582bb1b6609e6057803d222d073e0cb829b038e07140e791550cd219ac894827922e223ba680ce45099e358a477c6290c3e13743348d511bca37ac267868118ed09e689486290536071c30f81c509ba23bc06e80d101b6073c8aa87a31a020cfc6b38d4d09f209e46fd4d679ab2359c6c2cd210d3638aa6b3c66b1acd3566692869b1c6535367128e1f0d0242a213cc1cf22aa23bc06880dd0536071c3d1833f038a340408080a722e6432c1c384f904f209246dc4d019ab2340434d8d5a8f4737946878de109f21a6c6ef429b91de03640688d0701ba366434d8d97039e45546c5866b05360cfc1c18d9308762da214dc8ef01b2034468380dd1b321a6c0e791551b16036c6c780a722e6432c14d833f1b3e07346a6810104f209246c24279807a07fc3d18278a2e30cfc5c246c78d8e02ba8b7c0af0d7e1eb43838d5ea08b1a048224d5f867e09da6accd5f09f235623d0d0cb0cd219ac8b78b89031604043d0516fa2ca0cfc6a88de50d02133c29d515f815e445e35e87ab21cb1a940374d359b16067469a50e3867e062c0078272a15318a428f861f09ba19a43358b8916fa13e42678d58a11f0adc8c150598d7a1eac3528da9807e0f9403748ef839e09444774d73885e377a477c8ef0192031c6b9845d0be2380a6bec19f139935ce0e7915511de376c15b91731ae60cfc86581ad1af9369e00982789acf133c3408b7c91df032406385f111dd355e1f890fc91df359c1588d571b4e11748b981cf22aa432c15881ad015e359c4774da7a2e6073c8aa90cb035a36940e38e4508b64222477c8ef0d79359e0e791550562355c8b990cb035a032405d86691ace36046d29165038a071c6b18e450202116c05786bf0d821eb43cd86d90e8e062c27c8e25085e0dfc1c484cf07a60f947094d67a2e6073c6ab91550562432c0d681970a620c246d38d8b21ca07140e38d511bca04046b34da7835a0cfc13b90e30e0d35f605786bf0f5a1c1c13b4d67899e44826abc373039e032406385f10cda19c40e8837d22aa0ac48b9866b1aae45945a84d57a2e6073c8aa90cb035a42245f6c5e317d9352622e84551c4934a635e80ae993f00140374a3786e60cfc51b41cf8192031c2f881ce86db0cfc5bf41cf839e079615f82bb1bb1073e1b681e522e606b406380bb0cd6073c6ec8d811c8a116c04180af0d7a1eac3528c9f1bd60a2c10591851b79327e8b98d81010606b422d828d815e1afc3d6870703d1073e1b681e522e6073c6e98d7d051a379419f845d051a379410091731afa020c0d687b9815e14de35f87ad0e0e09e2146d1731afa020c0d680c9018e02ec334866b051600cc0fd842f1c3e116468541cf86da073c0e281ad0ce219a4336845f051a0df429b8c9f010602bc360879b0e8e1ee46948d891b92370c3408d489a5334a43368671038a0df406380bb0cd219ac0fd81fd051642cc3408d8b1bbe35261b984f917ad34a622f81ad0106342e2d486d0993f19b433881cf038a0df422f9173035a031c05d866b1ade359c6b98d710d020dcc145887d03f6445a29bc66d0ce2073c0e2828d06fa117c8b981ad010a1d0c6b78d671ae608041b99116851b065c22f836d039e07140d68083015e1af43d586a50e860a348c29174851b117c1b681ad010602bc360879b0e8e1d0c3dc86c30f1a1dec35e87ab0d4a1ac40638681051a13e46ef829122be3462146c36d035a14dc2ad8de3018e19a4148828d1422067c8c28d0a972319a46ef868109f2326a3dcc0c9018e02ec334866b085e00cc1bf8389051637746df85a923011d0e3358681067e2e7a14dc6690cd60a6a1b6c1cf038a07948b980c70cd219ac06c80db01a203746b38d9f1b1e341c6cc82910d36362c14dcd97067e13e45c241cf83ca073c8b981ad018e35246a78d5f01060a6c22d836d1aa244a46b182bd0b521b4406d80d122de3552368d09104650db60e780c9018e45c40e78d4f056a07946af845b22e63524334836d1ab21ae627c85338d02327a1b6c29b22e6352404181ad019202ec334842f0062007c1bf83890b52355c01f83e507aa1d0c3a287470f561eb43cd873d0d1e1b041cc8015015e12b407f80d91a523534185c16f026507960e6862b0c3e0c7429881cf039a353c14d82bb0192031c0f282330b4217d42d48d628537031c05d866b03f608041458d5083cb07340e3862b0c3e0c74338866d03ca0df434841e5839a073c8b98d490106353c15d87010efa1bf43cd87090d7207946a881e98402451a0f2d173039a352404181c71a9a0364063829122be34020e7c62b0c3e04f418581e521520c3418e8b910da214cc0688da7061a04f48b981cf20b2040418682bb018e02ec33587b9067e07a411881fb03fa0a2c8598da90536343a0f4c1ad0cd21c0437e877d0f361b4c395814706da14a4296879303d22c92299c30d1722040404182bb027a45cc0d6908f039e41648bd81fd04621c0437e877d0f361b14369872b015e051c299836ca11f06b418682bb1722020c06480c7038e45fc380877d0d8a02bc22e917ca0b345cc33581cf1bf60dec3c9905915d11b4618581e521520c3409e862b0c3e0c745c880db22521b446d3908f1c89369e1868da71721423e04182bb0cd6) (ReplayFast.packedGroup 6 0x34846c28b989b4f0c3484f4d8588aa113c6ef90a91c2d348615882bb1b852e660dc8083015e1b043cd87470cd2073c2358555098e17ec1c383db07a616841f785f50592378a2fdcddf21520a6a15cc46b22b9060e080830d2241008601081830bf6348413cc2b9010606e419f82788573034406e8d8484f3391415c845d015e1af43d586b1173237ec3008e2b0d3609e25cccb991c8a117415c80af0d7a1eac35286c10f361d1c6d486bf0f5a1c1c0e782c31ae638ac6d386950b4609547204da78572369a6d4ce4508ba374c2d490cc9abf001c0364d218042060c72285fb08ba023c0418de51486374c15e85a91abe06e46904d5f830637942fd80db22820b046fd4d21a1fa2e6633483e507d638342a78e2a8bf700840c18e450c4e187c33585fb01b603446fd8d210522379419f82690b6a39042d18b988e5b16fc362c5a917310a4616082908bf7060c70f80210306391422c808303720afc05786bf0f5a1c1c2fd91551abe37922fdc0210306391422c808303720afc05786bf0f5a1c1c6e985fb03d237922fdc1830042391422c808303720afc05786c50bf637ea362c6bd0f561ac40c1808305820a4413cd0b11a41060e010818304f236a40dd8083067e1b1416190590d8a0b0c39646c580ce023c0e786c5019e036c06880dd019a356423086811bea392406e81cf011e019c06780cd08c2036c6fa90458b4638be12a8e2e9c93189c30f866b173609542da46c5856e1b14396d04508b60adc05786bd0f561ac4701872d0c120964724472da1623562362d045039e35cc22d80af0d861e3439686bd0f561d6c35280671c661b141f5836f0612432c2d08247041236f48bac03d00dd432e1f590fc9ae7023c3348d729b5300840c182790376020c335833f1b521a045cf4da99b52034406e8d589b53376410082b708b61ee26b9c46101ee35cc21746c587d6149423b42798306023c22d81bb010619a413c80cb055610bc1c486c522aa0b0c6ee8ddb007e0f9406d915e8d8b060c13c80cb05561b141608da920b3036c06e91310d3637d26d4c0210cd2060c047842f0712116c0dd8083015e1af43d586a5197e1a0433590ca997f36a470946c5804232fc6f542798306008422d81bb010619a48a0827922aa423c05786c50a9e41646ee46c5a2aa378422d80830376423c05786c50efa1e3c6f586810bd2168c6f48255228f18046ed5141811e073c33580cf01b6034406e87a30516009406684611bea0a4468e4279804207940c1845b0376020c33580af0d7a1eac35882790d02432e5118181173d42c601c80969b7316a487e4cbf8d02008430f86270b7e36fc2d48cbe84f3023c04181cf0cd219ac6f5828b0066082c2168dbd216200f404b8d24830713e413c8ddf0042060a6c9c4c702b909e6010827909f20b046f885fb1c4909e601084f904f2060c6ef4279804213e4712845b0376020c13c80db01a237c41488d188e8718046f844518106451a13cc66b011a290c1458dc903f60af488886d083071d0c7124021810619a4010818304f2023c2349117085e37941c48e0d007e0f942288e2b0d363484068917705560b2c6e9820104e601bc354870888a3020c06e844f0be20aac0dc915e84f3060c010808304f211946c982ab05960b246e984511bc9364e89d82789a9b036c22a8d5684f3060c70f80831c560374226827901960aac16582c91ba6379410081b91a9909e613c85f09acf11341c3869587d60f5213cc1831c3e38ac0c183eb070e02fc22680dd010606e40c28de5056e02bc360879b0e8e44cc1ea41858cd6290c1458dd304160aec13c8db88307060c237818505920b2c16282ab019602f427c81bb0042020c3348d6708561a6c218842f06fe364c89885eb0b42116c34a90caa263036c0688d12a1971d1c37e83d507ca43cc6e34d938376020c3d18ddd01a200e422d8d929acf0b2416582ab0196377c6e48451840245020c1c18505960b1415580cb017a13e40dd80830cd2060c228842f06fe0e2489f8d669b270f948af4d678376020c6c98df51c0e036c22d83e521f9114670b8dc901ba11441008d4da27e1b420c2d13b0309327e335808d051600946a64185a2ee060c15b84f9037600840418e1701ba114405786bd0d7e1eac3d686a50e0e385c06e8c9e830713e40dd80830cd2060c0c2808f08d2009c2174d4d8ce219ac0468287051603341059174993f0fac64f8272830b06ec6b38d4c8307385c228829a8043060c0c28021226135ce01380cc804313e4334866b067e432c0128021004e030c062828b1ae544c6041866b067e37940468a430592445c1458dd31c3e07ec10582bb1b7200f4898913b1c5544c606e844d015e1afc3d6868f226145de23485f0a12b4254057517581d60aa288bc66b011a0b2414580330cd211a421750cb867e13e40c081830106073c22d8d4d1ace11bc07a84652152377c3d1808f01a200e406680950556441a6b3c45b09f2020c0e7866f0cd20a6c0478469085610bc019837f071211246b380e71b2603341648de0853719ac6ef8e17011a290c16480dd0535353622d80831a9a11bc23290a91b161e8c06c8039221242b615585f0a15311946d9c2c90be1353622d84f90106073c33786690cd635340478469085610bc019837f071211240488d671b261e8c164828a9b27020c06e83eb2159))) (q (q (ReplayFast.packedGroup 6 0x2bc361878d0ef60084313861f0b7e34d46e98dd91a8f37441b64d358372020c05786c10f361bf406580bf004219a43358d350b522e0c64d833f06ce1a046f290f5047134d60dc8083015e34ce01086690cd645c46d44d2f819606e40c2808308d2119470b8dcd070e0aec05786c10f361d1c89983d507de38a2686c6690c4e187c3a6475b8e8a10be3d68752830b113c0c2842f22ba07943ad4d01811a0b04066475b8cd2073c2aa84c722ba020c0dc80af0d821e6c3a3875a9487023c215475b87d63262217c1b9030a020c235846703ca02bc35e86c10f561e6c3ad8747085e37241c38a42885f0fac2358083037202bc35f87ad0db21af43d586a5004210bc19f853b8316000c036442f810606e40578db91b510f3e05786bd0f561a9403780050da10db6340853a830b06148ae81e507d6113c010808302ee073c33481b9015e1afc36086c30f5a1e6c3c686d90e8e1dec64c84c706da03cc1e7808f085e009c01880cd05821e840b48158879f1b043cd87470d7e1eb43a9861f0c4e16fc227802101060f3c34a8d011a5d0a466df82911a1934be72284c91c790f3e3348387079e387c712868119350db6227915d0d821e6c3a386bf0f5a1d4c35e87ab0d4a0084334836d1a5e023c217837f21d21a52697c3eb089e00840418d5f0d2a340620f911086db11bc336866f0af60084334866b1c8a36946d4855d06d932661e983d906fe0e1c6ad91111c491d362df86bb8b5232620c2c3eb089e0b3c04181cf03721aec0f280af0d7a1afc36087ab0f5a1e6c352875b0db21d1c82284c7030a34043a6816100da001c01d86951a8e16a4699474d8e9a155c23b4d01818a00840e78d3502b20594036803d1a5d061604181b9015e1b0c3c6877b0d7e1eb436c80cb017e00840bb866b0f4234040c2828b099e07ec6858d4ea08b1b043cd87470d7a1eac35283eb089e35f235dc1b9089e020c35d9045015e0aec6e98dd1899237423a6c0b906f607da35dc46903720fac2278083212e02bc15b82bb0bf636fc1c3829107a634343a686bb2161425e35f86c10f5a1e6c36c87471c5e0f4a822c4690196113c821c6bf0d821eb43cd86d90e8e38bc89986949a6b06e406580bf010619ac01780fb02060a2c0c58189067e34d2717c1b90042020c008838703160cfc2fd4e13815e435c0a14e07815e1af436087ab0f361a943a38d7d9abe0f4a683c45d0cd2073c2aa84c71a0e0dfc1c38d5b2222446c1ec4d5b8cd23566047842e9a0f117433481cf0aaa131c1e983db07de16a46e84743870e410a37cc6c10f361d1c6b385a90c02370a362c6c521f21d0a362c2b3057a370a15cd111212d008601082b901b2034406e8d070112036c69e8d25067e033c0e786f90d8a347603382c301991be601084670df1341e3348d1d207a341a362c6690c4e187c335915d0b7e1a6c81e8da50d8a362234dc69b1c6534f63348d8f207a37d2692c669147240f46c582911a0d28e668e82911bc11cb66f582911a491be615c80dd01a2036c054802108c611ac6b58e171bea34741c382911bc20cfc34d82770f5a1d1437c904507a91be606d80dd1bea0fc4717469b8c4e187c335872d1b990ae688280212276119c15c833f08ba113c6ac8b99011e19a4233842f07120dfc0188027039e1544215833f04e219c4335915d0df21a6c23f82a51c1628e237cc2b70106073c6e68e07040200fc1f2806f0d4a1eac34586f9002a422c07f8101061234f46ad816502ad356604786690042119c2178389039e1544215866b1c26356471983e5207a11fc6be8da49c170fbc1f28e0aa277008489d9104a2830dcc5a8513b8cd2073c22585510aae06e422a844f1a92446c70b903d2276365c1628df106e601cc89181e2830706e40418182a20b0ae415b8083037245ba865c6bf0f5a09de383833f056e020c13b509f88d62e626b5c46308d638ca521c66907d60f4c6b58476857306e401080830cd20ae40478467085e0e245218dc7222e11742278e131ab232fc01f914f012d371e047866908ce10bc1c481cf0aa210ac338866d1bba117422783e51bd6378434d9177207a11fc68782c51b160df40cf8ddb06e6276a521c669039e119c2aa84c7011e10bc1c4837f213e290c88b81e5015e1af436087ab0f361a943a38cbf07a60f6c1f285a91b8d427e3348467011e10bc1bf91050e8e1e6c36080af055645dc84742b980420ae46a4909f057e06e40108083015e1b043cd8747219645546ef9155070e44142319141228f451c6f05105839e19a42aa84c7220a0f4a8a0d15508c637846b385a304aa37a2865d09f0042432c15f8083037202bc360879b0dfa1af43d586a521f237248888233000a01aa87cc083015e1b043cd8747039e19a41c390f922f2032c2aa84c722820f4a8bcc08d0d7a1eac352866b0516082c8c3514187de374287cc387011a02bc360879b0e8e073c334866b0b520f6c263855501960a2c0fd86d0a1970afc04181b9015e1b043cd87471bbe36fc0e78669070e16a41ed8d67098e37842318554a13f008415c8e251a9237ac0468a4303ca06e404180af0d7a1b043d5879b0d4a1d1c7065059898e4482706c3871c1a39261f78e3c9c1b02340e786690cd60f4c03784c7007200f42aa8d251b7a032c87c4da98d7a1eac352918523150ae623582b917330b2c2f842b98572) (ReplayFast.packedGroup 6 0xa944a08a39867e28fa4a0c46b0cd215542638d210372020c6ed8d0f1bc2378c06a844d015e1b043cd838707ce459a477cd21037223bc19f8201147238ac2268940947319bc30f866d0c5213e4269857516f125060418dfb01c61ee2477cddb1bc209b43048de890b7451469086710cde19a4336837d0e5a14de0dc80830f260cfc10085370f431e846fa8d991c56037c8b647a1889a02bc07180e11b1d1e4e336866f0af619a46ed8d8b1bca37843a9c37309f215745e7428d9a4206e4041802119b233ac66d8cdf01c61134146472d88d615fc2a846d9842e00d214dc4f91a5e0a6a362c0f70d77118c06643cf8c3e189c2df80210cd2336467d9039079e33ca299d107012d09e6334861f0c5209e215cc62b0c3e0c7401086690cd6336466590390d890a6e722866f0cda15ec71986690cd60cfc6978b7f0aba36920f4c707004207a466c42919a7217b213cc4d90aa9073e0429120804300840cb406fa15e1a92010c29b004201bc06d80dd04f2036433481cf1a7a0ae470141cf839e008403780db01a2037413c853301b2189c30f872d1a4a0a448aa82c31bca35cc12a8de90b6a168c5c8429180de034414882790e5a008413c8d0c8a6719a43358df522e228e213cc06f01ba036c01081cf0cd219ac35d846522ba09e419f86d90a651be685b87448db3073c35d846522ba01bc06e80db04f20cfc33580210cd2033c898808910b6033416580d91b1e18ac30f831d06421b3e0b481ee8d7701bc06e80d101b600846fa8a39067e094416286690c4e187c3359133170609a42dd406f804219a4335917100dd17ee1b98b488a670614199894083cb07bc2bc41858d9e1e4a037c1e5030a0084299845b0a7601bc22e85fa8d2b0dcc3c945fb8ce219a43368e45207a0df46d283730f260c944a6406f83ca01bc22e8e328a771174701453383ca0afc22d8d851b8e379215fc44b1b6509e66fa8ddb0592327a0f2c29b0a7607948aa806f1bc214cc6f581b901060afc0c282b1015e1b0c3c6877b0d7e1eb43a986d900ce00840bb81cf0ce219a433685fb0d9e1e4c1be903d0f4209e40b48d9306d917ee8aa80830cd20c2418b88ef1aa2155408090588a7707948aa806f1bc206e404182bf056202bc35f87ad0ea600842308b5b1bbd14ce03781b901060afc0f282b1015e1afc3d687070db214cc010808321c514ce16591551bc211942fa85a10b5e355c6f4441b815e1af43d5870f0e9a0c2436782d283cb079414dc33f004219a43358b8483cb008414d81b90106079405786c30f1a1dec360879b0e8e106c6ec8dbf0a66341c6a38dd28a67032c8bc441b853606e40f2861f0c4e16fc01086690d760084037841b010602bc35f87ad0ea61af43d586a50cd232fc2a78b5b1c49106e30f86270b7e19a46e686bb1c650a6e0dc829b056e008404180af0d7e1eb436c870721c50a6e01080830cd214cc23290a9215a06e4057829b0d7e0f943d68ddd0db21d4c2a78e2f083617ea299c2bf00de19ac6e68de105760234164828b037207ec299446d8b6e326a15fc1850372020c2368e03057e02bc360879b0e8e01bc010869522aa14ea34ace031bea1a542318d0688db01bc0c28df508ca0084334866b1b6611b229dcddb0a760fbc6fc406f889e01ba362c33f061a2bc2299c083015e1b043cd86fd0042422411883090d9d0ae62998dfa80df06e403786c522aa061415c46c580de020c0f286c5037202ba362c3eb0d7a1eac35280728d2b187c31385bf0cd2370c7018dfb079f1a042d48c9a80df01bc5cc81b907d6020c1e782b7226d14ee0418185056e02bc35f87ad0db21af43d586a504e200848ac853a879f0614690806f07d6020c057829b222e0b248c786948537020c6df913f079d01be0dc818500de455414d82b9a11e0fac04180af0d7a1afc3d587ad0d4a1b6415c833f0042020c29d446da2b22e1215ccddb0c0237aa14dc1b908d2032c0418d3508d201bc8aa80cb030a020c6ed82b11a6501be0dc8185053607942368271010602bc30f86270b7e0fac362806f1ba63764233833f0df20ae2362c27103ca00840378d2f1bb101be04180af0d7e1eb436c86bd0f561a940108177079e01bc2d4800322ca062a236c671030a032c05f866b08de0a6c6a482870516082c1548033010602bc35e86c10f561e6c35287471932353c23686c51c1a38926a7c669085a10dc3008cbe9a93451c6f54c999b8642cc70181fd1a150a6e0dc84691a9211bc0c280210106348464c829a9a9311a406580831a6b0adc699d043015d34be334866b067e1a045c44c99815e2d6c21786be84f300840418de504f22d6c70f4b798cd219ac5c48b7f0a522de25adc3870835061612881848d2b1b043cd87470d7e1eb436c8e2f0d291d3686a80ae88570ad48454185830a1d342258c9922ba19a422581cf0aa200840bb866b08ba3524719808f085635cc2a7847f0582382c8b28b5a9933326422d845d1c893266225915c8e9b34bc0c2874d0372020c8ae81e5015e1b043cd87471a0e19a40e78555098e392464c474d804219a4313861f08c611ac6b5874d1b9934be0c28021039e19a43358d2f22ba34cc6e98dcd1bb21a0407b8b89118a2324066833f22c534ce0dc80831a5e45740f28d33015d340607b8d009a67008433486270c3e16fc35d8d329a5f34bc0f281b90106)) (q (ReplayFast.packedGroup 6 0x451405780a103f607a41e7826d041609ce2ff8e40841719a435c41fb8042185c334862719f63764722817304c213e413683210b322c9c1868d63038a008467d80630c3e18a484c41e99c0637ec27c86810042337c7018dc30cd2189c30f826d0b5211b2057c0a1228a3484338862b0c3e19b41be80af03d237c46cb837301be07ec70f81cd054907a6057866d0ce245141be862b0c3e07a40e6831d0a621a420f4c66d0ce245141be80a1004209cc66f8e03041637ea057c66d0ce245141be80a11a4206e4041866903d237c47128d9706e6037c0fd8e1f04ee154414a86f10f1a1b0c5f680ae84ef112c84441fb9b2e38940dc80830cd219ac22d8681015e2f5c5aa86bd03021eac37581e10ab6386a0f4c66d0ce245141be80a11a4219a40f481fb04e60a446c48da505120ae42aa84c705a209da15cc4630c023662152c31d0d210a266d282891b1109de22e81b9010609da148cd2101be0dcc0dc808305221164844429181be0dcc0dc80830cd20a442a8829505371bc43c686c308aa02ba14ac55703c50a468428d6a84ef02bc360879b0e8e43b2139c66d0ce245141be80a104e60a4413b8dd90416374a148cda31b4909de336867106fa09dc336867106fa0dcc144c6270c3e16fc2d48be684ef037c69081b90106391422d84f9015e1a5436083090f361bf4130823103fa36f2139c0210cd233ec669903919e60dcc3408bd683f719b4338837d1a4206e404180210cde19a466f8dc31b1e14ec701820b1bf609cc13b85510afe07ec2d490f1050f43dc11941fb811a19ac0fd81fd05120a546d642779b1e023433580cb08c60a2c6fa81fb01c2342a139c1b9010619a468980d3015e1b043cd874704e6032c8774273811a19c433590b5050d082e334862b0c3e13e43408185063a05ac4c741e98cda19c48a2837d014234840dc8083059a082c0f481d500c609cc04480e5019a118c13b833f0d36432c5c84277a1fe37aa139c66d0ce245141be872c83ab00843358cdb03aa334a0f4d145014219b4338837d03d217ec69085370536374a105cd210cd6370c6ed91591c062e7c5a8835f04ee1eb437d91268143082c05082c92259082e338914501420234164866b050e0a2c10582a904e6039c0128d210372020c15f80cd08ca11ac14882a504da0b240108cd920724324899841a854b00841368cde84e702848a28d210372020c1398df11b2e0dcc06f82bf211109ce8a280a1059244b4338808d059219ac143828b04160aa40fd80251a4206e40418021057e09cc23580cd01ca0a9466f42738cda19c41be8d210372020c337866904e60a9407280cd08ca15ec15c8dcd1b121d4c6e942b9810606e469087a10d821e6c37e913304650a960108cd322320a361b9908884e7008433786690cda19ac66f8d8f1bf6039427c80cd08ca15ec6fa855d179e2dfc1ad8c90814344a405041e98cda19c48a2837d0bf61e4a050d1451a4206e404180210ce202846738dc91bbe080419f81e91476377c6f886710cde19a433582a51a32035451e827314821c1c3d686bf015e14bc70f903d11dd07a66ef833f1be219c4336866b06fa45046cb40a1a28a189c30f828d08ca028407a86d910b607a4031804d02e61e8a0f4c669207a451469080830042336415c9039040207a40b487ad0df61ca436e910f03091b76032833f0372020c1b883110612055c07d818b0dba1e34385827290b70cfc8a286710cd60a9451f47b9854228f236cc0f50cd240f42328d2103720084313861f19b6376c6f2806308ae13e40b986d9009a1e8e03e840b17051b660108cdb02e619a481e8de501ea020c68780d5015e1b0c3c6877b03e2155c29a84c91bc502868a286710cda19ac1be80a11b7e370c6c481d5867e4502050c66d0ce245141be828d1a42020c33585fb0e5a1b6419f8201014207543dc82730e121e6c37e823106be2bc452041d5804219ac8a08cd28143451414685fb1a4219b4338837d08ca19a42a8872d0db20cfc07580890042337c6c78063009a11543d187b903aa45ac6aa816b00fa098423f82a101411ee63358b508f47080419f81b901061ee236cc66908ca15442ab85550cda19c41be8d21004219ac66d8ddb1b160dcc06f86d90f462d4236cc04d00c6022431586270c3e18a40c2831d02a6054481d839304c21b623d1c1b9010606040f086f10f1a1b0c6c280ae8e5b19c433582a51472376c6878d8b033e0dcc4f145fb8cda19c48a2837d0cd617ec39687a3067e250442d84f92282367a42dc04d0cda19c41be86170cd218ac313861f0cd6216a4a0c04d0c2e19a431586270c3e19ac6fd84f910b7061418e816b207609842ce8b808f470244336867106fa11bc69081b90106376c6c58de50f46037c34a8457015e0c24360879b0dfa44d2396c6710cd60a94396833f10b6250427c8a371b3d2506334866b1479216e334866b1b1e344c6fd819f09f2274a396c6691bb6343c6c58de5033e0dcc27c89de8bf70084334866b19b6337c6699039067e17ea146d1450ce20a3442d8dbf067e1cb44a08a3b95e22e124a0c6710cde19ac15288ef888a28ea396c85b1b7e0cfc8a28dc30ce219bc334866d0cd60df46c48373169213e43968dd290b74514146885b11de25045bc8b849723113488f4b8581da440a5c1c5bb0bd52de63388af184c20a824a0c6710cd6) (ReplayFast.packedGroup 6 0x126c2604dc9875e13126e3c49b097d370e1da859c9b7f195c0a884d69b7b0ebc2cb4db98b1200d26d6c52509fd36a603d84169b4b41dc3ba4da38f061e1411f85e70966183432f4d9f8b12161c01a4d998c6e19fa6cbc3510cfd364e08f81a89b1f0b841a04d899b121b926c5c083010207640d34d898bce197a6c2c4970a0135ce3a590fb2126440400582329ad7022407380cc9ac719f42204d5f8a2e14426aac059013d290e5218d590712412a51bc0f5146d35461c383f11a791aee0e380f50d75353e267878720aa051a6a6c2b106e60da26a4c2b106e60d641e783689a8f01142994d3d87aa34e6037806c9a6b0f941f78ff69a67042c30b4d2f8a8e128c2854d298392042c0c945078a0e1c1a692c0b9016e17c22bec57d0cea15da690c16502ad1a6e1b981b30d353466192815e9a2706f418681409a1f04140e181929a1b41040f94d0781060aec0dc90948e13080415a833f219e1c248928d069a17163c3194d07861a10aa67dc0c703dd33de879833f19e71bec677d10d219d33ae84d823299cf0c34851852e85230c341484ce3893612f266fc1fd230a426c1184cdb83fa00f48c28cd98d4e334e34e821a999f15b40fb4ccb82ca04c2663c1cd02ad0a4614886d3212610aa105c065041532fe06887ad80721eb264fc0d123293266065848897db147433f4be7867e06e40c34b9989361ec25c8c1dd012a1acc3764b8587fa157c039912303b91eb63d6806a854b0a9435a4b838a3a12fa5bfd0a104712de6829869696b707440ba4af180660f0251fc4cf028d28f6354806c947718ec31a833a94730e041ea4a378ada07d24e9c1090f61015e02b80e7053e02722cac59507852506354806a91df03d40f8485b88b613241e9457b808607fc2bd82748f730e341c586328f671d9c2b047af81aa010c3ca47ad8d4e1acc04a47ab81aa0abc0fe823121721c3c1698371209d1e8e35687170a6d1e8685c870f0a6d1e6e11b8797a1ee0f521b7c1c106dd1e5604090e08a670204299479381a644223c7c0871a991e360d890c28f13021c5ad436d88be0db20c1c2bb03051e1e22b90ea8eff170482d429183620a423bec1b102851dee0d891928edf0204858476d804240e20c3c083030d025e040809684eb021413a4189810606220c5c08303151076043841c812b020404a441f810e107a2fdc6350bf50a260b482888dc71ebc37146938f361a4a364c79b0d911d463d58d288d171eac345473b8f561d4239cc73b0e711c9639d87248e431cec39046e98e761ba23b3c7890f0d1d7e3c487668dcf1e24373474f8f2a1d3a309c7b30c251cc6398877e8eb31cc43b747538e621d7a3a3c77d0f1d1cfe3c6877a8e5f1e343b646f18f1a1bc2347c7ad0d1d1bd63d6873e8d3b1eb437a46138f2e184a00ac69d00291a5e34b80148d271a4c00a468f8d1e0052345c68b00291a6e06c869a8e5b040485d4695835e1a52395c08d20cd1ca604690648603016c180471181ea4122213c08f084d166631b8598860f18ec1834429811e10a2216c08f0859091e0338246851702341454283811a0a0a142c08d05090d1633583448ccf18d433344bf8c7212fa286c6690a19143e334850e8a2319a4288450b8cd2142a0abc06502ad0576032815c82bf01940af407d80c601f204fc089013d0276044809c81470224051415b80ca056a0acc06502b1167e31b859e8b3718dc2cd459d8c6e1672262c6390989130631c84c0897b18e425e44c38c72130a1a5c66b06950d1e3358346868719ac1a14707811640ba0cac08b0329064e04581928333022c0cc4701883202820fdc08d03f51bf603390288def008467746dd804233aa36cc02119cd1b5e0108ce28d87008466946c18042332a35fc021198d1af60108cf68d7301940e2816902ad1a6e8a8806a8d3307140328161214d1a5604180ff033a061a348c43b091519b606d91128c2f01940e2816702ad17ee32786668af70a9438445378562037c29b453b8e221c1a297c1b9061a452a1b7c53b2242051c29786d3079e0dba29dc52d0a56455c1b7453786e60b4a298d0d90e5511b62a885530946144220dc0f509150f3e3be872e86230aec0dc831121161bf43cd872a857f1cc43ac42b98f561b5a049c08101aa010c04942a58f361bdc10d4295802a1a64380429181fa050213bc031078909ce04581cb0d8907ee33590bc83ab15e42474185820a00d2050d173004202840c28257199d0616050825704e60cfc0c281d5014245540fd8277049619c4334866b0f710a2603381c5062e055a13bc021213e40e20fdc02119be19a467d81fb051109ce05091550042095c66d420b838a03320f4c0330789075605081850cda19c41be825722aa00840ea8cde830b0944050c0a1032d02be029903a8143451433480a1015e061481e81e91be238943008e1683d3451405080af0cd2061481e81e9038e082c13941fba07a07ea139c02119f603b40b981ee83d319a481e8d210372020c0f4820b841607ec136911c841707440108cdf1a7a09b42fe8dfe83f7008486841e986e219a481e8e031c6611340719088830b02848a2802104ee07ec05780a1228a00840c281e9041633cc13682728513008466d90391a5e33ca0c2c0210c56187c67d8e4509f20614827831c83f702848a2802103f609de6738df11c4a09b42ff8e2283f7)))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c46985ab0b52196c3ce8dfb11a939ce88d87d711a60f7406280b300c6227427791871ce63b441ef917a9ce7446c3eb88d3113a13bc031918707ba0e54887877f1ce5461e88d87d711a6227427783e507e22274739ce730cc1210e06080b302de07c2411d11b0fae234c73684e90fc222b409691351046235432b8763108646063cf871b20e539ce3cf823f096d39b673683f107de3d8473683dd1ce6443c88cc3ef07d63d6a739c3dd1cda0f941f783eb1ce63d7c7ad80c501820194031856d1eae05d488c91811bb615528c0c027002e173c1e15145818a02cc24547ad833e1eb2739cf5f214e14f47ad806300ca009c00b856d1eae3d140ba83bf087645047818f39033e1f12736d11b00c639cc8a28e6d23020f74887917ca3030194031918102e939b6031918907ce0fb41f08e6f1cea39ac8c387e100c60f7401380170a7a429c8c0854f0b2a0efc7318e6d1cca10ec8a0808708aa392c3c98e60a313018c7385145a28a018c0328e5f230639c28c3c06300ce399c15782691cd1081610282030c25460e26587dca30315b48bece7107ce39ba8a2c0631ce6019472f911b16b6398c73883e7099639bc2b688ac96b7018c0328b5aa2370f7406280b300c6155c23991452236123c737511b8aae11cc3eb917d09e2446c3f5833322e145f6239914522f945fe1f18ecea2fb0f7406280b300c645ee2478edea23713c427584e50fd6229445a812d226a20c432b884f0aca446c83951798b0a16623c9c0430f2545de316862109b145c63fe81d910f145be1e58232a2db0aec6d3516384d23fea8a2c3ef22c611cc1ee80c50166019c2478fe104c63f3c1348ffb01b60abc8a28cdea2d3178434151678ca644d28b2c32f0271458e1f783f108e60f7406280b3091e40622dec71b05fd16e62de86210b71457628e8dc6a2b30f748874595804e005c2ca5157801a0f6a8a8c63f0d05380e18682bb1c05452e2ee826904c616847608ea5221b07f488651418182008c0ca4e4f9c9e39440d08e8a9c9f068c0ce8e4e9a7b004c0028d3c9ef31bd435347d7a2823de43eb912d00c60fac77247d79ef211bc8a583390fad45067bc846f0672452c8a0864f227d452e03185db0829451e32791349103220426f84eb10fd220644084e111594516032830d1eed3de68968f78a2831f8489f87d7226a13ac3ed5127818a03040328553224e154289fc7e10fae13943ee513580ca08527bcc0671ef23f8c0328f7b06720c9c18687cc9ef344d4032913f1ef20ce489d83ef0fae1f8426f87db018a02cc03185db08260ea4246513f899644d289dc06500c63b942658e86a26b019426d913386721f72898c06509b60314059848f202e3de41f784cb10fd44b606280c100ca154c2a8864f224f128c26c50238046005c0994feb847242840a34fe9a0463fa42d18feaa047169c2d49022a24717c42de47b38f661eda88fc71b05f54476167826ea2371c743c251198fca1f5c1e687dca22716142dd51118bae0f0a887c0c50166123a6bec6ab0e920fac6be4d4d83663532886c2af0da11a363468232a21318b43188216a20f0a2c14282ef220b0d441a2510387020f841e950ff83fa28f615e82328ebb0f5405682328eab11dc51e875c809b0134072807c8e831d043aa50f9886e0e2421350f789f2062a87ac1b70202051a878c1bf06b143be05980b10712017401a416182c20562876c2b5047143ae02e8415078143a627b833d0302423474750e3837a051a211c517084634ba870c3bb00b6167286dc0f50af1247e48f8907023e25ca86bc06500c607b40ba47cb8f8a1f6c08f87ca8ee301940ac80290199069e3b881a6a1ab19ac1a6867ea1a3190432d50cb8936432632b8632a0af1a1c82b50998c1a183c84c50c3893a15b42868d0f1bb542ee31f865a8767161485d43a187420ecc01a4277803609da85ec089011a08a41534ceb875e104a3b5cceb00d913463b584d0a17717342cb5095817e02c40478089212942d623f857ea167174c20950b183a20692856c2fb0e421ea432f50a98ca61362853c5191b8d428e24b84b291e7023c045851511e5426625982fb212f1c843b448f3893a1442431c089011a0a9a426c863109a0d9c4794d5188aa354284ac48f0889423e29284fca117128c2885085807201b483bd14f0edd419e0d08f18a0cb42740a0505b82a2085624d84d88427084c10a8632a0b31c143c18562a093021415683588eb71d6c20f504583fa1a2a821c45921d940ee0808e12a0730aec0e09100a05f035406f8e50a05303cc78fc1c701990146028807c9c93019426d4e459a720f4a00ac2bf0029390607a80e71e0138f622783eb1a720f62719c2ad055e3c7a717c6850cfd38ae06e844d1c2538a607e81011de138961c1868f0d4d388e07e81a1030f06dc0c391690285387e02f80349c37162c70bc6550c6514ee15682d30a76433a13ac2ad03fe09d2706c45d0b460f52705c1c90216057a701c1b121b605126ffc71d0e6937ee81886829bf3146425e4df58946143209dc105032504d609d801b026937c61ca84b09bd712f46f4c62d0b2d379624e87b09bc7127425e4de181d612321e3c5d70ccd0ef61de801f078d377e02c843707120efa6eec5250ac5376e28a849d097d140e29685029bb3125411f84b09ba7127426144dd8cae13726e8c3af1b9b) (ReplayFast.packedGroup 6 0xfc41f782691ec10dde88c806322f9075613c856b03aa0dda2d5c55b1d39075633b851f07ba0314059881503a915ae2b583768607018c181456b84f216ac1ee80c5016609a4247848b04ba1a142b985c7100e0fc41f7843b1f7e3f4c2b58f2c8b8f09e428f8e4900ca018c36c8e851dce133c2e346d984f2019403184c907da22d445b8e890ec6460c3cf832f064a1c6c40f9073107d171e2e488b48ad703642b545ab8a3e0f7406280b30b561b64466816f0f2615e424785c6900f0f941f883ef2015171e1f583e507de40122d5c5c70cfd0a0e1f782828ad3147c724806500c63a7c76f8e850aba133c456437780c609a4181c30307ce0fb41f78ee286070a0c031877f1dcd0a0e1f583f1203109e61ee911b1cda16ac13c83eb07ca0fbc2b4830307ba0fac1f283ef0ad239741f88283004219fc40a80c3018202cc032837704ba09a47e98fbf1efa00f406c81b100d61aac37881dd05b60d4414e813b1e5a067c7ca478d84d2402a2b4c807201215a4802430384f239b42d582831cae0c0c40a857e860739b42d582791cae0fbc1f2806700ca20541818faf1ee63f743df8d34860739b42d5827907de395c40a83f100ce01941818fbf1fca3df43df8ffe860739b42d5827907de395c40a83f100ce019401180170f1a3da47b88f6f0606098c1578f6d102601941f780671ede07f406c80c106a204ec7b28083035e461435290b922de1d423c6ce6d04f20fbc40a80670f1a3f647d4826301b2336c7e4478d9cda09e41f788152236019c06d878d1f42098c0d88fc5007a01ac35587bd8de20dcc0f1478d84f20fbc3de843108761e344a080871e4d1e3615783ef0862250478c8f2704c611543c68f1c9283036c01c809712821ad272bc3dd07ca0fbc72e82831cad39764668e089caf008433f4e53856a43ca719c65720b537ee27484e1114915ae83b918485070a0c1f583f107de208c2b591632031208e80f82691ff90a0e1ee80c50166019c03280db07d60f941f883ef0506208c80490171ef6407c131857309163f447de843b007a06c43e38f2a904701942b7856b1f6e3ddc3dfc30d0ef50a0e7f1856b1fc109e62d58e6d0506018c3bf882304f20f747198ced1dbe3b9c1ef844f1da2201c1318eab1bf6019c0318eb903fa3b9c0328e850d0e15bc1348e9f1d8e038415781b1061a0dcc11887bf212138ce031877f104609e41ee806700ca0f9c1f08eb71d063b8c76784cb1c661a1c342856f04d23a747628e571ca60dcc43c4e5786e621ea729c0df0c7e1d8c3ce90310d0611741b987bf1c0538ce403806319d237ee2bf867f102b05bc0118017060604c2403c027002e12ec402c51b077d0a0e1ee80c501660a0c24547bd87ba451214dc063051b0f8476a42838b5639b4411856d00ce0194031828305361ef47428eb91d3e3aac76881b100960f8c77382691d8e0abc06f87c71cb610d476d808708aa0a323e3c2af03fa14cc04b83cb0d6a449411947bd9cda16ac41182830f260a6c13c80c100ce019403183e107da3ad473f8ea51daa07f41348ec1055e40fc3de83510276339c74647bd8f8e0ccc1928815100e0d7c402479380c633b41f08ce08537018c131829b19ea0c161f68cec853715b413c903f04c60c1406080630046005c01281391bf218b42838597045a0a4c14f829b07c20fb476a429b80ce01940318792850716ac73688230ada09e41ee80c10046005c0128431087623346fd903f06060a0c12e829b02720ed4116829306a204ec031902f00ce01943de87939d0a3ae474f8e5b1d22397475f4283a23639b42d58823086210ec1ee88cd1bf60a0c13c903f0ada03047198e530276019c0318e571d723a7c76d8e5b1d561e4c7484e5d833e45aa72bc06700c60fb475d8ea31dba39747568e930f270aec3c9429b80c60a6a729c0c301660d4416d8e529c6737ec033806322391e4e04384550f251ef6033806500c60fb47448ebb1d463b7474984cb055e06c4043845520750a0e2b6856b0ad243543de8e33050509e606280c100ca09e2719c3050046005c19981308f7b018c2e3903f06ee0a6e76483ed1d8d0a0e1b882cf05060d4c154428380c640bc0618065004a0a0c3de8e331cae3ac473d8e951d4e06c414d8e7c9d63010c86f80969cfb06c40f14e5780ce018c15782ad1d6138ce031902f00ce01947288e571c9a38cc0d88455211137ee73685c107ba233421885ab1046008c00b80a1207e0c0c6fd8351102704c44018339064a204c4028e738c8a44548394e5380ce01940318eb31d8e3a5c73e8ec31ca6132c043845501a6380a6fdce6d07ba23342d588230862028481f8303018204ec0628dfb09720ed46af855522ce451c2ee4dfb8046005c09c48cd804e005c31c86370785208e1ee80c50166018c7728e4922760f9c1f683e11dc23bac7698263119a208c33b82690916356e21d82a9101523360138017087212ec1df4823a27639242bc870182de1f7236cc023002e18ec31c81368b8f031403180271ab61c0436c45aba2360f7406280c11ce6171c1f583f107de16ac46691670aa644c22d5c3dd00ce16ac8878fe08b8f39cc88d87d711a6018c6fd917b119a171c4118ee6a2f71f5c46983dd018a02cc0319167115a13a4773848f0efd37ee739911b018a030403380630b82208c7728eb90b5623348b385528b57)) (q (ReplayFast.packedGroup 6 0x14d429c87a90e720dd41af836106b6036c1b747d987e2075401d83ef00ce407c7f18f2b2022208c04083870cda1a9482282631fa11f3626788048dbb20143ee46c98ade0fbc0ea83eb01fa019c8ac83031fc209a47fd85958cda1a948628d128ae3019426d80c501821b722b7c1d5022e018c3e683e707c2132c2b88ecf0ade1b2445684f10b291b261ee80c501820194013801709b61b241df86dd9bb615422cac3dd100a44fa2b7c7cd07c20f9c03185711d9e0c0c0ea84cb022e0f742ca856f2266009c00b90a7222115be36c80630dba33a408b80c100ca1fac45a817509b6429c29e856f0ffa2294461867f21d2047c432834f106116561ee87cd07c20f9c03185711d9e1b640338eb70606075426581170182008c27786f70fb2429c3ed8595114e435c754886b032a07f41b08ce71d1d1f6608b80c5018202cc03280630046005c3ee889b115605d425f87f7032a43a474788591c46396487c809d013e3b641a884f9206e15bc770457183aa1f34265811700ce01943ec87e511a615c42b690d71c9221b419c88b509de226c25f86230c620c7441f8cdb86be22da469c3dd018a02cc24486c9115a13c4402c33911691b2603284db22ba147c3eb86c909d613bc46947e580ca1f7426d851f0ada336a3ecc4cb07c203f408b83dd00ca018c0ba87dd09b6147c66d853d100a3a640d881430d9a1b5486c86b322c21bbc3ec87e4900b1a448a0880499b71f843eb84f10fd520160318e4f0f891f961f083dd018a030c03380631d6a20143f285a90be63b5a402c0c50166018c2d083db0916001c1c387931d9a10d472a47d980ca136c1f083dd0182019c0318027002e02a41e587e522ce194c3ed84d909d613bc31681dd0fd616ec0ce85cb0a0e0f0c74647cd83aa03f408b83dd00ca018c4028e9f02ea06c43e6844f0792115476f81431db61b3440986b31da201243ec8793086a396a3e6c06303aa045c032880502ea3a7c0338eb9061a1f32466c1a30f891f363dd81b100c603f41ee87cd119a434c07080d301be3b7c72d8ec70d223b441f182691dcd233603380631d720abc76382691dce0c9c2e487ea900b075403188cd06063b7c1ef844f1da2336c6fd8d5b037a03f403190d30102021c72d8edb086e20126fdc06300ce0c3475c4cdb80ce018c75c82af19b5356e03180e319b709a476348cd83aa0f7406280b3119a123a4a0c3750ace1d9c39b48cd81fa030405980630046005c2ab856d1c923b940df845b099e210c36a87310fee14d427b81951d22068427c8e5b1db610d404f48818c4618c418e4691818a02cc3484843837e133c0a14813804e005c218854f1bb60efa402c0b3002e027a3e3c1bd22d91eb633682af210d1e4e0d180d301291c0672488b48def01946ed889b09b6147c29e87d70d93227427888a48243048436486da8db3009c00b851910091afe2cb85c78c5a130a2bbc51d0936130a2b4c0670ca616ea1bbc3e922fd0c2e2c2859685370c243a6427983fa08c20eac1d504f2147c72483dd004e008c00b829b0a3614641df830b06ee04e41978132865b190c32f430b8046005c185813902660cc46fd889b09de22d2185c06307de0f84735429b8536075413c851f1c920f7406280b300ca018c24484390a3a0cb41bb913f061605d419b81f886ef018c73883e51ead0cb60ea83dd0536031405984890a3a10e423782790a3e392403280630046005c811813906620cb41858377099e3a141f28f7286ef22b444d87f7116a21b46d181d90acd0c2e1ee88811bf6226a168c0d90f590a6e0ea827906ee147c14d88431c920f7403182d111020fbc1f384c907c2226c25d8ece85a30c0c28f8e4900ce01942b483eb1fc23ddc16891628537008c00b857d0a320c2a0eac2790a3e3924033806500c6075414d83770b8e116c18185771d8e3b7c7428eb901c60abc26787c104c643c4755909303fa16ae18682308aef147c72483dd00c60f9c2648577227e22b40b785aa8aef392438085768b8f147c724806700ca0fbc1f58fe11eee0b447fd429b83aa09e428f83dd018a02cc032829b004245641f283f107de39742e386d91e623dc47b98f7d0d7e036c13190411eda122c7b4803d087606d43e38f0a8db30f7413c81d5053645641f283f107de171c28f8e490db20b447ff46d984f20f740ea829b22b20f941f883ef0b8e147c72486d905a23d5236cc4cf07ba147c72480c501661afc24588130daf0b4469a45c78a3e392406280b300ce01947a78f6f1fba3f9435f84cf1026122a168c45b037e133c3e080db055e1d4470986a521490a6e8ac85c703aa09e428f806500c61afc14d8ec71d0a133c724806319da1bdc1bc904110da0dcc74f429b84f2147c2e386bf03aa39241ee806305a20a6c46683ed0d7a19fc34286d885370fb414d42d181660f74062848b0a3e1afc724806700ca018c22d84c907c21f0440987931d821b5c33286870ae622d44368e9909de0b4444d82631bf239fc75a81b122962056316859c8daf018c36b867e9027098c6ad46bf8cee20542bc45c783aa09e428f8e4907ba0314059806700ca018c35f8e69198a397c7338e7108b606fc26782af07da0f8473a8e6b0ad621b4245843b05a2392c2998263008639922b5c0c50166123c1bcc6870cfe0de42bc41d580c607542b58e7107da09a473a456b83aa) (ReplayFast.packedGroup 6 0xd3a843c6e7216141ee16f82f8a0ef138c2768c78a0cf0d341778344a0b713b482bc11f1d0d41262768e86a07f11842ba503b848616ea743d0991d0d40ce1c8858ea05f047c30884b49903329426f8c809d1f3a3c5735023844a0a8263dc4e318f5405e28e843108c212f424f849d1ab1365e3358d96a02311842475009817235627fec19b05f60b7c5794fd383b226427e8c6530b7d399e1a98e669f7b07647de45bd8b7a197a7e2d07b0cc13dde6ac846108913cae0ec890a830b023c25e84bf07120612772c52918e13b8608281309a1f343c2bc4ed988e6159a769c4f109d231ea444c02111113b360108866910700844414ec98986045c6be448189020332717c6351c5d3b168a9865e9d87054426d4ec18722356275dc65309a53ad60cd907b0ec539562e18e7f0f6b39543da4eb38b864342758c5c90cb53ab61d583b29d4f0e542cb4ea583923a5608581949d1f0d7c5414e8da0c62aca744c5c10cc13a1e32f8d3d8f3e1c6c11f8d3c9d0703d42474d899b1235f2740c5d71bf50c2e2e5830a9cfb1d7c73e4d8185ae360273fc64722d139f627584b29cf7193c2694e798bc2319a73bc11f121d39d627384f117e916f62de879e8e53129c319470d8e521c32736c11f11fd37fe08f90731bfe0dd26bdc3751af6197239cc7a70f521d9c39c85670c0e0dd2735c35b1729399e16b82a89ccb0eac2ce4e5f8b9e166272ed181205939661dc8e578456167272ac5e70ec5393e0e180cc9c9b1c748394e3d8b4e1a42711c2250b3937ee112859e9b3b08942cc4d81844a0aa26bec1d9034935e62e985b89ae301ec0ba4d6f84220b1c1454d5b816e02d4145802f0325302627584ed09be30226a7c4e712d934d616c82a88ab334d42ac855f1b3934f630884b29a6b366c2ae8e349a4313ac2768ab48eab03743aa4b9181a62e425c2c0dd17091e5606a879499cf03746be4c1b894636fa60bc0dd1c792ac60df8d4e947b0aec673472b8c5e1caa51bc043012d0dde1f8837693df06ec87b48d38a32430a466c639219522b622e90e6830f04040c345038932140a228c2b708a1227e22a878886db07041b645eb839617aa1b7c1cb06dd15c685385708f2701043c94161838a058244ec0db205d20a60e38a368edf03443b747e18106021c6bc80851ae245546b791171b02189c30f87e090470d5485e45078396141a409c5a90d191f9623582c901991f862d485bf11c51f7e7038001001a3912395c34506960d4439547d99a7a08d234dc03b0d351f461c083d6814703ac05147cd88d20b242f7468d9a7a1a323e0c20121d91eee3ec90671f051eb628c84be8f1b17142e48cb28eff30942f08c1e8e530a0c3bf470d85063b8c1f38ee68def2ac45fc811f13dd1b6660d85c3182d058e0fe82bb046104ce027810302c604ca36bc49d0a191b260e5813a8d8318cc3dc86a38b1a00d2348c63f20661a0a347c0f1081601f22f6c2110e5117ae23385090aa1165608183151a4115ae104824686f317ac06585ec85cf07c482b81ee83ab075444e84e71135075627684e3115904fe3f0806509be13b43ee87eb225a136a08dc5a91479008603283dd03aa008409f83ef07d63ddc88780650042075409f83ef07ba0fac7bb83e51ee60fc47be82691ee21a44785803b02363dec2b68f6903461a6a08dc3dd00ca04fc1f783e51ee6018c1f58f770d223c2c08b811b02ea23347b4411b87ba04fc1f7806507ca3dcc36c8d5d00c61b0428f8379018202cc0f7806500ce04fc1f78f6f07e23df41f28f7304c63db40fe851f1c920f741f58f7704d23dc415786911e16034408b88131eea0e1c22a8087007619b43528751023606ec6ed91411ec904fe03280630d82045c1ee80c10166332474283e707c23a0c73f88130d223a0472691590db204fc724856b1d0e132417388b50d0a15e419c81ee85cf01940318e850182008c27786f7115613e40ca8e76827f019403181170ada05d44668e78823742e411985a1079a0b9c3e0868b065e046c09f456f8a3a130a258c49709610f26351868286df14240ca434f8362037c70942dba19e1c3482440c3818602cc19982da860718dc82b42e791360f3444f413f903e0f3441440218ade0fac1f78021060607548b180671fc203f42ca40218d9207542b783e500760fbc07e811700ce0194031836f02ea1eec36b87cd00421f74853853d0fb61fb43ef849709621d8483684fb09fa11541c381b702861b3436a90b70d1e45841ed86470b0608143098fa105ce1a52010c1d50ade018c08b806506de05d43dd83f107ca0fbc03383c900423f743c68faf1a6a03640d887ac80430f241e686c903aa03f42b78063022e01941b781750dae1f343dd83dd07de0f9472e83f10042019c348903f069e3c647df8fa101a209a47d4866d055e1a9485c8751027e08da1a7c063022e01940ba87e52282376c41187d1069e1f2a411c0c10046201619e81928fcb018c08b806502ea1f143ecc1a3033a3c423e6c3dd07de0f940ea81172012204c34887d88daf147c2678e490fb90dbe36483dd0ade075407e81170ada392436b88130d220dbc3ee84cf0fb11b5e364856d1c9215bc1f883e507de019c7ee90090f1a1b5a1b7c1d5022e1b2486b856d1c9207442ab83dd0ade0fbc1f880fd10261a443ec81bf08b6133c42187cd0f8221b436a87310cc2))) (q (q (ReplayFast.packedGroup 6 0x2e6443447b7919e1c0439c84e723da47d40fc88cf0e021ce427884ed0046005c32b87b7026215c43ed47b780ca018c011801702ea04e43db835f10722e6441d47b791162e6444c4739a3ea233c8b891f50fa61c040fc8879116a233c06280c100ca47842a984cb1ed51c0643d91f50e721c0406284c70182154c3eb88f5119e1f4c03380651fc63dec47387b70ece43cc3fe487ba3ea1ce43e987010fae22d443cc657109e20de1af88f48e0347d439c87d3119e147c41b87010ca2193c66d91de906f1ce446784c723c20ce446784c723c91f4e46788790fae193c41b4739a3ea1ce43e9851f119e392441bc86d0a5221ea3e2d05f23ce159a39cc739119e07643e288cf0fa620dc31e873903b247ec16f90ad022e2d6a8ffc06500c605d28fdc8cf0a3e47ec29487fea3f747ec8fec06509b620fa8fdc6570fed1ce631e88cf0e72197a88dc7a70ece41fe3038566906f1f4c419851f119e019429484db103d1f4e3e98325106e41fc419835f102d41fe41b88cf0c7a197c3d3876721e61f4c8fa806500c607e43fa817505be446a41bc7d323ea18f40328063103620dc16f81f920fe42b28fcc86d06be20fa3e9c8cf23ea18f43e9865f0f4e1d9c87987c4a3ef11740fe8796a3eb0ccc3f351f380ce01947f1830d1ef547c608f9072a3df0084446887ea3db008443f862303aa22363d8888ca3d70ea444651e98fee047c08b8ddb113538f62d48e3c89a30c34268832ca3cf0e54237840e91cf18f4341830d0b52213c32a88e6918b0f9480348ab919e23142948525115547963f685290fb9478e43f85291115478647a85291169477e41f852910a1477628e84bca3b704e40ba50df89da437a8ecc06509b1439601e904521c937666ec879ea20f0b241099106852b07f414a81629b030d4c6c04ce7889e339a8c1c5d3230528de06a8a36a36f144c8db4161820605826a4c1b31a911e5e2d487970235391667383eb20a61df400880031c89475e28c857ea3ab013c03e51d38b2e432c1d051d1823e066a8e7c3550cfd473607a9138a397420c835d06b033547267488f8922da3d928e3c089011e111a8e2c08b011e14428e1c8071da20f8c77351c182a613628dfc4570f1313e43c442eda34e0bb28dec6230c4a0452852c585214946ee2c383a70b2d34be69780cca373094418e423b8b12087c11d82168b6716cc31951ad86b624a2874c5890442166209bc05d026d235687488d5191d2e9e8d68bee894b195c2524ba5974a138c2778ba6a36f14f46fa4349811602341a44b5d811e2d72516c35f06b628b28dac4630aa546ce1ab8a84a363188c2dd50c989464322236c46d0a1d45a605a916896df07240ac4b5d871200d2394c72916ba13bc5b7472989da1ca28d7c0fd0285464e05a91929fcb3e341b98f828ef73efc7738fff1efa1dec7f251ad974246ae1ab8b3ea3533f041b9900088b3021c22c9090a33b19548d3863296a746745a94aeb86b62baa394c4f116ad0bb632b872885d70bac1768034a34f0bc417980349feb2564276895e98eb3fd419f8f94879318fc1e44b5396a62c361b38b0c91ab14a463a48c591aa231429088b6a34b0e848d1c657094e0bcc3194aef86b60d7c5774b5989de2d628d0c3571291467e5a2836715fd46761af835b15f1466e0aa84dca3332f542928bdc820f041c084863283ef02e406481f68f6b1ed48a84027802e009c03183c50825290e4bb84e3130525964b2897888434134521842120a125b6277896c977b2ef427784e3180d2ef65fd84e918992e965d284e9177925964b284e11309465e26c8cc709a5465631184bca32702e42aa447b890611ec066519189ce25fa8c5c4e718951a8e32986330b17162c3514e178b1a385a8c4c3a30985461e54c8b99152d1346268879ca3071954121858b0b75460603d8412a2ff41b483a517d8e761ac216dc2ad05b525f6271897ca11f423c38c448188f212028bdc5db0bf545be2908562a2d702e42a95169819212228b3c5d50bf5458e087815aa2b303d40fb915581921232252c4a50c65423e83684fca0c3119c2144e75a062454270bc23d0b751a2e345873d07353486830865e877f007401983be98fb18dc2c28e169827125c8474ad9844e167a561c3a50b392abe27684ef12bd1a6634c84d495572aac55a8ad909d62b0a555caaf1a4213c45554aaf955e13bc55f4c09932e2594275897889cb304c6048e7509c9312617b83428503009410b82810199304e6248c7d182531266248c5d09d22fda63ec4e309de300a609cc1309c231f2272cc4f09ca2ff28a9c63f0c8a190459c514b8b12087c2ce51478b7616d412085f0a28b172455951418b922aba1a3c345068e023417b513f811602341a342f785ea0bdc01a4e2b810e38aa7bbcf77088d44ce1c48428a263183428046118c2213f23d9c52909ce1ecc8a8512d8c46199a88ec5c11bd5446e08b90aca23314a42738690a22f0ebc1d946c18cd600d417a86c09bc714546f15111871210b2887c49b1cf543e62e48c18a1ef3f1417f50f383b2158a878c4e709e2301a772c5251dc943b612985b8a1d314b42928c7c9af707646bd50e78a5a31e286fc7730cbd435e1c490cf80ba0f02865c589043e1662861c515093a017c02d84c2a17b418485d50b18c2a18642da4db98b3e16641dc8db8a14b195481d509181fa) (ReplayFast.packedGroup 6 0xf7401d80710d4e2b1c3598cb313fe12bc65f8d231a2a341420281af170a346a659cd650f26340a4ffc6370c7227fa625c4cd06fe0e241e9844f1c292ff60de91ae940f18dc31c8bfd140e312a5fec6150c3605a426c4a078c6e281a0f3c1e70a8a15e24f9c6350c7218ec5fe8ab5023e27ca62fc3e107de09b46704adb9d2a0d12563cac715be317c2e48ada98bf18dc31c863b09de1bda56dc6370c722fe2563cac70b822b6c62f899b19653c5631b86350c72318a4cdc6370b86266a659c6370c6a267a62fcf150c6e186430a86390c3616d42dd84d909a6090c16581cd08d6055c786801b0062033403c8415082612041e24adb8b82186430a8f3715b609042dd4adb9e762b6c31a863719652b6e31b863b18be2b6c08f8a169e77170c56f4f37958e3cdc56f4c5f8c6e18e42e18c5e9e6f170403d8f150c2a186c26c841502a2053c786847d066618dc31c8f371e762c645e1835f18c93cee31b863b09da047c56a4f378c6e18e44ff84ed14253cce30a861b09a6118c20a4adf8c6e18d431c863b18c62b7c08f8a1a9e1b187433d8f0c9e2b185430d91d89e1b0d244264ac78c6e3c34503c63b158e047c5034f0d8c6e18e4625465581d6039420a45058caa0c721c7c38f0a0a3562754c6c90a15397e1f78ea895e300745784e4981b6461271ec1171b8d378628e83b509790bb617680349bb3072c1a24d8981b6037c0718e9c8f5f0dcc15887ae99b7054426c4cd38a4a45423a0c383083a1d041cd4ccb867e25125f4c49b1b8e12f402e886c96ff126c6df4b79a14e14645b7c05d09792d6e66986fa9613023416491cc947f0aec11b479b8b4e0aec3cd48f597d22d3c1b38b089027117440948e981a201b2473c1b301c21b1a461c51d098922de86d8574834306846b281a31a0506860d0819d1a0922d645a81a1033a3c5245acf0d03463e02455cf031e72067c7a248a79e6e067c7a0479788ba0e041f08796914b3d1c783819f1e75226e0d181a11f090a9602182a5146d07860f087158de21c5244cc3cb0ea1225e0178130911b04040a1488b820e04c2444c5190af121fe27b819490f721ec1f783ed1d2521ee74883f11f2921e615d875090db040c665486b870e11541ea4867816a0324245486588c244ca418c01b106121660e58192907307340ae453b83fe14ea418c03107811c267778ef11dee1c2477c48218862122a40dc38708aa107240cc6850afd205e0858b6e8ffb35cc1ea87f3801a1fb600986d08fd7255c4cc81d9121d1f762c28e5e8bd3117c2f4415b8206056a3edc53f207e142a350d05f0d420cb2116c05f04591f4e34285fa872318b42868511072241823e1c51d08911ede25384d88f034144269473980be2d7236ec4351bc11b5e34286668d2f138c6ec90788b7b070c0c980231ad514c61c1804b0d2d14be22d910289a3023416380cc899b11541c383d2831303fc0d781888923042c1b7436988c210d404f801f08510b8e0df8a3e840b0e041f084af073107e60758461086a027c00f842683ab145436b413f81b601b207ec065099e3da2062c1f9018a03042a988cf00ce0194171813f0c7e075483c879d06d214a47f18f7b1e6647cc15d84cd1c7a03f40de8141040a2dfa1b4c13f05c607540fc80c50182154c40f83691156376c44d91e91d0d0da6010806700ca3f8c7bd8f5f079238f422e83d901fa06f43a4905302850756171813f0c7e233c01081f900ca018c27381d510fe376c3ee88ab02ea07448f583238826103c2e0846f0cba12442b2413f919e0b8c0fc806500c60c8c09f852909be1f5c3f588a5111205d46ed81d1118613442b287830e0a450c0bb8369098213143fe86310cfa06041a2886489a3137c452806308de103c1b4c3a9112d04fe19181f9116a1f5c4558ddb11360ce409f432385c607e406280c10aa61b74467806700ca018c29486490fae44ec7f18f7b1e661f0c01d84cd01fa1fac0ba81d1064622946ed88c30ac61e0c3c08705040a409c8a1838716f214ba191c4cd0c9214a42b187830f0208fc102905f07022de468942e383f2019403187ed02ea0744171833911e90b8e010888b116e233c03184e7065a1e7c3d3823f0ece158c4558ddb0f8a229a0fcc7010046005c0fc8833026222dc171811700ce019419c88f50c8642b416e82df063a2142171c8cf09ce23d426487d683f3008c00b81390e0207e417191f906661f72171c06700ca0c74177885906b621b419187dc83f30b8c45580c50182154c0fc87d711d107e60fc8649119e045c060806700ca008c2738fe31ef6133426881951f261cb4369909302c616f20fcc6490fae233c03388311042139c24c8fe309a2205c3f98821119e030401181951f26060440c906703f10b8e46780c50182154c03380650046005c39c87d70f6e1924171883109ce3f8c7bd84cd09a2205c09887f3064607e60fc8fbd10350b8e24e8701119e0b8c3eb88890f62225a171c649093a14542868177022e030403380650046139c7f18f7b099a13443e98d8903260cf485682e3057606f4689853106d11f4e033849d0a2a143406080650046064c3fa82ef06391ede24e91ee8e73233c294849d004222348f147018e0247d432787d7119e019403181f90e7205d48f247398e02008c00b833902611c0638091f5119e1ce427384ed09e21edc436886b10ce)) (q (ReplayFast.packedGroup 6 0x4c08d4d0381c60af41f5881290cb10c44324ccd84c2392a3b5c00100161daa659cda71ddd12460dc81bd1de2124477748999df622642fe8f0691330acc07183eb1026096477b470f91321c3a62fc16b1813392c5f2c3ef1e052e6e0d98ef30d722ce608581b91de1078629b837303660782583cb071da20fac8024b0787be0f9476f4aaf98123fd455784f112e12bd67358be291eb23d45cd835716712bce59b8be506ae2e5a520ca41160e0d9c5a64a4186be0d6c5794a3591ea0d7c1ad8af4945b28b451a8357148124de49591a112ad24ae4958936974f2d4c5d34c4b86a20d0a61ac37319b9305e2768a9f09da047c4f04bf9978e279408f8aa6940f281c4bd4bf7a0a614c25fac1b1028b132c0a24bcd9c8e16a46ea4b8581a242125bec05502712b1e02c86370c722b1a575c05d02712b1e1c48d0283d318dc31c801d03d12ab62d385a31bad24ae8d6892a940f39dc49349f3892e369427d40bf8aa202fc06649eb81e247524f4c35f15d5239658e8b7706ae2f22455cb7d16460d5c5e6485987d60f7c76a4811803a00cc1e147f183b2420a0bec17d11b51f5668c817482fb204411287dd02fa170c47247bb8f7622aa3e7c51d076a471a3d5c3af19c51e5e28c8dc888db023c0448444817f19a405f80bb011e022c23647878112023433b82a68eb3189431785b482fb23b419c87f1064e0cd43e7835f0fa905e60bc817d21551d562d38fda8e87067c0ee473d8cea17ea37cc7870df227ba2e3c51d076a171c6e1472f806212a46af88590a151bce1a886f304fe3122379c03503220d1a297c3bb1cad03a615380e9013d13d62c482211b8513ce67a83eb1c590e4e8a7876e86ff03b402843698b7e177217cc6190c2a40ea140c0dd01b637ca101c1fd04060be211ac1fd04690816322911520f506866fe8dbb1a461eac6ea40498092025631b86390c76247a024cac70092025403a81a10c7218dc1e1838904da099c0b9825702d638846fe8da11baa35840438455055e42420d0c049158e068413681db87c2383a0d0c049158e06841368e0e8343025431b8639095e2fe2051c2bd055e3802024c0950146068402486370c6a076c03886a50d4e42bc85c86f5040a177412c85a105010c8e0fe8287855e08ca140c7d107b20f5c6e280ad002608ca102cac7040a383a0edcc5f100d068602481a103b60fbc14041db87de18e431b83bd087610c403886a50d4e42bc3598cb30f2634520d0c6390c6e0ef40ed83fd050206846ef87551ac9068633c81a108890a0630a86390c76186c0b484d917ea2ab408f89ea8343045c33c86150ce618d431c863b0c3605d42bf8aab09ca27cc14384d309da12440d089e883b7012414086a70d661a9431c8637077a2b1c71683ef04c609a40ed8db51be61d0c187ca371a350a1e5fb811f13d90a061f7807083b742e485786370c6a17742d08c17099a0f641eb80ad08b61174009823303b638c42d78dca83b718e431b83bd08621c4470e40a3812a076c0518cd50c6e18d45638cf50bba168412c826919ae337415781fd04661c0c8b08ce118be1f42051c1db19aa025431b8635158e33d42ee85a104b209a466b8cdd055e07f411986fb0e061acc8b08a371986016405141db958e098c67a40a38c6e18e405183e107ce3384674843b0779028e31b86390fa20f5c670837f0785012656386370c6a18e4002803b008201240238cf519c2330c66a85dd077a377c127825f0b4210ec6728cd719ba33a422a82af07ce0a1c1ec409580f602545c28263014600ec0238cd4814701ec5038095170a096413182690146076c20786370c7201641ee8743078a3594140855f189633a2140c07b140e02545c2825904c609a405181db081e0f743a186790ce615fc31b8c3483b70f7420282810092076a140cce11b221a6c6f641db895e03ac1c081db086a0e64666873d00e242bc2668ce483b70a040388cd119ae335466e81fd0f2e037c67c8465091a06cc1b9855703b613cc3ac86f285031a9435590af0e5e440c279844b0aae1232051c07b022e281c04a8b8504d2098c12c85d3064a05d41ee8d89080a028c6c88d8d1b0e33446c184af0092036c1578cdf00e21a9435590af0e5e14bc27984f5061e0c8a051c0eb1e1a01941ee86190c3a186c0ce80a308f210d41c98369039234a40858281006a00dc666807119c2339410284cd215e1cf2666c6a50d4e42bc37a8205099a38121b4cd75199a01241028f7900e1028e0758f0d0cf219ec051809f054200dc1b48d751ada35a40fe8d2f00e23332697c6a5215e13346bb87cd0f2e35fa1b4c0eb00ca07247058d291d2a0da413e8d2e9b1301ec5038095170a174c131826904b20f7431b8639081e01643a18d55078a02dc05c837f1b1200ec625c0710d4a42bc6254d8999ae33548fb85f319f11d0e6b284370eaa33746748ce51b12157c22787428eab00ec03886a5215e133470a855f089e1d526b2c0590c6e18e4668803b00e21a9485784cd18963654681c43707892e1603d86558826105432a89ff8876355204ac3dd158e01ec5038b85007601c435386b30d4a42bc4ff80951a06068c68ac4cd1b29025601d8d0301a20252681c3dd1967133468b4b858cf618dc67a8cd11986098c13481a3055226ba4ffca07022e01ec19281750c2a186c4ff8e0b0922134a4ffca070342) (ReplayFast.packedGroup 6 0x16cc2348eff070e11ac78284651e021d4c05680fb0062006c011802919fe33f42d085af1e0e0fa41ea8745216e17bc19e82f713de16c40898ef08bdf0aac017828b0abd16ce3a982ab004600a40178143019a16cc1458ef90bde382c70f45b380520aac01187530062006c67f8cfd05ee17d42f785b18b6216ca2fac031067a0aac07d8143021e12ac08984a71dde35647788eff0bea168437c85551e091d4e15d8ef68abf0adc77c455d8c123c1a23bc5a704da3c1a135cef703fa046c381912522c209ac6bb81831ada3c02135c45d057a16a41ed83d9001a09ac78281831a363c02135c2711de606d488080df1df63c0c13583ed1e0d0d761629138849b036403642378e0642e48b086a507aa001c03841c984d643b20c1cf0301e2118c1388ef300c6050c1368f0702fa0fb406682671df6037c0c182cb05923bdc77c81b306e6169c72986ff0de2078c2ab848e83073c1c78485a300c603c40a1817d019a0aac0c184d1049a09041518a4683073c1c78485a308ba09c47798efb01be3bdc2dc87fd12c206c40b58eee82bb424c3e040e181ba03841ae4143828608dc780815d1dde071477981cd1e0a1574781857d07ce13244af814f1805050e11b8f01089e057477781c91de2020c0d681431dee071477980e10576440487d81cd1e0a032406383dd1e0613241ec88ad0b4217cc784415d9e0608dc780844f02863bdc26584771de605740e18e4b1de203740c14477846e3c041f3844f01c2157c3de86d50ea611da3dec1431dee0c345fa4237846e3bec51e82671c9508de7148f07147a392c1388ef302863bdc0d682af01be1ef41ee84071e063bf42d383810ffa08dc22d87031e0a45840e683d709963bba3deca3d1c9638a478380c9016a123c2ab85ff1e121ef473b4f3b861a058a73bc1431dee0abc0a18ef70192031c1308ef503fa463c11947bd84e23bcc06f81ad0f7a1bfa714ca3d04da392a51eca3d1e0e39dc7148eef038a3bcc06c81cd1e0a06b41b98f3b03c6156c7814f3b9c523bbc0e28ef301b207247788083039a3c140a18ef7057606b4375845b0ea138a60a18ef7061a0aec51e8f071e763d0477980d90f7e337c7144f3b8da6424c0a18ef7061a28f478381ad22da058c06d8e299dea097c77d4a3d82863bdc71480d91de607140e18eef1de20c347a08a3d20a600143558f5e9c5338a40a18ef7035a169c1f882bb0ff93c36109828a9c5302a4714845b1e0938a60a18ef7035a07348b68eee846f02b40a18ef70b4e116c11b8f05039a35961868eee82873b540a1852b81be036c1aecef304e2392a15cc5371de5050e12b82b11c963dac35687171e763c143548f0d057243146b28ef305a606b40e281c31e823bbc7788e2906ba0d5c0a18083031614ac8804f0d8d4a3c347b5cf6b1e0e09541278efb1c923bd27b5ced501b60fc40394f5f87e201c27a0c1c503863bbc3968ef09e77071c6b28ef28fa31f4477e473f8e7e1d2279bc4cf07b13c3612b8e4a9dbf17fc7834ed584a23bea74ac2591e0d3596128879b9df6392c1b982b101b21c26125918d1de90c46079820a84a7094c3008efa84e3095c0aecf031d2a3bdc1368f0702fa03b40318ed51dfa0fdc6b28f0108ca0e040ae8ef905921aec1058f051dde116c186879a82bb3bdc1368f070b4e3a546b28f011daa3bf41fb817d01da018c13880c702e61c247298eef0e0645843e884c70992057440b8f0506123bc4667837106211c26186842b0e06458426587d084e309c42328709239935961368d651e0d1c2610581c30e113b560b9826d1e0e02bc6b28f009d2b3c241368f070bfe357a73bc2691df508e63008f08801f06f41868e7722024484892800f047139de004800b1fd539ae15582c31dee08041868239214243d2705c5af1e0e02e405a80b7016239ac72580f11c1635a47804e6b8b5e3c1c067803d07e201b4352912b1cd609d477d4e6b81ee3c0422780f31de6033c04282b703661d4272bd09b00d9341e26384cf1a0d369e6d38e4a9c630fc47834e1f84963bd270ec2611de90046008801302864284119474b8e921d2c82990930286003c11947d987d6463c3ec4e0b80c603bc0664e059e0a34647828c5f215e052406783d3001a001c03683170d5240e477b47d5810a0adc880414982d205240a6c44f1e0105260a88149029a381407887d49c0b053403283091e0605ac72583171dee02a4056844b07de115422e8eff1e12023c06682c91df208046ebc2311b93426c0394dc5862e3bda6d2c7b91c3d34ce0e6815882cf07f4157844f01c611ac2348f051dfe021c0b38ef3036a440487d8d1b1b49059e043844f1a36059c3a590fb2126440411881bf03760c247778d331de1059e1c3816707aa169c7834da79a363bec071803d00da1a9485788991e1211ac2348f051dfe369668c84cc9b1303b47208e4b1a3600f46ba4d7f807a3542683c15f1ddd1dc6007823082cf0e1c22a84cd07aa059c78485a904b63bda0b3c4c71afe1a3c77781c502cd1a3e2658f0282cf03b40b38159102e05743b8801b1de20c2416282c905961a3c77d8ef91dee3c0407182011a0d35fe2358d779a323c126bac0dd00d935b63008d5e9ad3182477d4d658c12357e1338efa9a5f169c1194d1b87ce3c0a68cc4c91e050e3e233838e999b340c6664d158b52117487d912507aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec1648ef9037a0c340e7418b84ca392a088c10b1dde1a3c08882c31df614ac0858eef037a0b1c77c80850636062a088c00d1e0a043c77881130222042c777831b01f600bc67f8cfd037e09ac1248f090b620f6c1238309037a4482124c24904a6392c128889884d7042c3478eee8493003478281bf02163bbc011802902863c0435d84631de603340d880f11c961a3c0068f05021e3bc40858eef063603ec70987df010e0f9477f8efd0a12153a0dfc0230052050c06780e1019a118c780400d857e03ec0858eef05c61b548b082491dee06fc267831b04a209ac77d83d30a56003489042bf84923bdc0858eef037e133c18d830904a23bec2958257049609ac7258ef5007a01b435785e922be45842d0915684d7096412b8f0707e2392a124c6cf1df6092478485a9057e042c77785f504d50afe0858eef01f60b0477c830d057e0b8a124c6cf1df6042c77781bf099e0c6c07d82c50492384c1edc10f1de200c40178085010e3be41ed8efe8db716a408a46cf8a5609ae0858eef037e133c0878ef1063600c401781150b523c241358085010e3be477f82c907b711a414581911ab109ae0858eef063606fc267818b81f6384a08acd730fe60f6a087c18b1df6045477b810b1dde0c34087418b84d63c2408a8ef702163bbc0db8083063603ec011802902860b14124818b019a03dc780844f061a434a0c5c26b1e12042c77781b701060c6c225846908d611943638eff1e0a3c048b08387099e346c1e9410f821e14ac08a8ef70db6042c77780230052050c225844f019a3c040788e411c961efc779410f8a5609ac78481151dee042c0bb91bd1dde06dc18d80fb0286032c1648ef9061a0cfc08786db0316116c27b8f050f6e1552135c1151dee042c777826b1df614ac18686ce84d709ac08a8ef70b52042c77782c11df21a3c735426b822a3bdc2d4810b1dde09ac2fac30d0be909ae22e81151dee042c77781b701060c6c1ac90930df23bec135811b1c96001600290c08df3042c77781151dee11740db831b01060d6484985a904ba43fc77a46cf88ba042c77781b70636020c08a8ef70b521d322fac10b1dde03ec01180290286033c07080cd1e02118c2308f0515623bfa08ac10b1dde03ec0118029005e050c2fa8115019e03842958f011df60b0c68e835d0d8a091c2308f091e0a0c2412a8eff1e0e168c558411582ee17d408a810b1dde06dc041831b0d9e3c2412c82571e0e392c2d18d568d9f020c0858eef036e0c6c0bb85f5022a03ec01782cb048e0c2436741158216008c014802f0286112c22e845b1e123c141658247019a0bcc08a84ab094e464a2fac5f51d291b6e0858eef010606dc07d831b0d9f1a3c89045f582ee042c0118029028617042fa82cb0d9e112c22780cd1e02390407b80f10f363bca367c10b02ee17042fa82cb049216840858eef036e020c18d82571aae392a2fad1bd0eb216d431681148bdf042c7778029028603dc68e830d1ded17a618d86fd1df202148af45b380da0014118436d8ed61d3215fd0a10f8108be1288ef6821f1b6c89282010b55042e087822f1e120b2c77b82bf05923be4100831b058a3bec11985a71e0e10ac184810b1de20cfc295810d0696098c77a82a3145a14ea15fc10f045e3c241658ef702163bc41648ef9067e080418d8cf2845f0afc37d810f045e3bec1618ef705823be4100811a857f042c778810f045e3bec1608ef9067e0b0c77b8201063633ba117c22f1dee042c778810f058e3be419f80b702860afc1b883730d9e3bca15fc52b0a7617fc2d9426b8a5616a48868e1c845f1174117852b057e392c2ff86011e0e3c04132840b04d63bd215fcb3902163bc4041831b22022f9468a429b97ca204a0e4cd1b1026392a087c10b1de2020c18d81b903920924087844b08d611a43638f051dfe0afc3c4410f82163bc40878ef7021a00bc14d85a106da06ec77c436d8636080467b429b8be60722124c0230052050c06780e1019a119478041c982163bc40878ef7004600a40a18f090392033c07080cd1e02118c2308f051dfe13e468c90430e7e0db20e4cf0902163bc40dc810f1dee020c18d845d220243ec0e484c70b521fb41ed41c982163bc4041831b0372043c77b845d06b21d1c0e48f050b521a0418d85e8839311740878ef70b52042c7788083063606e488086a921f6072441c816b18be433472541c9821e3bdc2d4810b1de2020c18d81b9053506ee14591050509043e18b8cfd19fe043c086802f048e16c478485a102163bc418d824904ae392c2fa85ef03763c1423384631dfe3c040e488988beb117407080db1e023bec230846304aa3bfc7828f07070e13e41f8875b07a917be67e8cff0b62095c7258f0908ba168404185ee849333f467f810f021a00bc12385b11e12008c0148143019a0924725825301e23c02124c0290046050c06680cf19fa33fc087810d005e091c2d88f0908ba16840858ef101060c6c12485efa1fa43041f8803d0b673c1c2afc24f1de909260148023028603340dd81af1e0a3bcc72090291131072612382490b42072412a8ef51c9635fc783431b8ea60c6c78482b31da90c6e3a982ab01f600bc2d9846508d611a47808f051dfe17bc12383091a360c6c77784cf05c64154266431b805e1d4c15585ef048e33fc67e810b021e0c6c883855e8bdf) (ReplayFast.packedGroup 6 0x3714008800d0286057c0ac8003019e02e40da8e4b014e001c78080f907d607ac03986a50aa63812053c0111df60abc0da8e4b001a050c0af81590292000c0678c5f0d190046001800d0286057c0ac81490612033c0da8e4b00223bdc15d8cdf1dea02ac2d380a68157000c06781b51c960aec0798ef3036603dc78083eb06d9029e12f8f06802300340a1831702bd001601f83f51ae9000e0068143002202ac0018005098e05640a4815e8023060c77b81471e02001c00882af036a392c2958be50d19001e2d48006800b000c03280a708aa001477f40a7828e3c0400881831dee0abc29581150db6001e2d380a71e1100160a38f01036a392c0a190dd17ca051c780801103063bdc15781b51c9614ac4098f09014e0b242d38ef91ca61c0c85c91610d4a0f5c003813e8007051c780801103063bdc0da8e4b1dde00142d081671e12029c1f8868f061a28fc37f90b920a61a948718003027d059e0da8e4b0022060c77b82af0a560a6a002c01103063bdc15781b51c9614ac0b38f090b52117447180050da1059e0a38f010022060c77b82af036a392c29580a70b4e0fc43c78eff0f9a3be46e48e52828f00440c18ef7055e06d4725852b0286340c0b383eb089e3c2434685a1039e3be404682c9019a019477781bd028e44da0e7c1831dee0804042844f036a392c1f58011055e14ac89b81b51c960fac00881831dee0abc2958dd7037a3bbc1848b9a839300f403686a5225609d20c1c18305963c2400882591dbd060e033814303923c0486e8eff03923c040338143039e3c1423180cd02fa029c7848f0708c600440da8e4b17ca060c2af41cf836a392c5f28455010e07247808067002214ac0da8e4b039e3c1c0538f09056607048af803d0abd073e00881b51c96050c0be80cd08ca3c242d182b303821e3a0e4c011014b0b3c12c8d691e0d004677d80110149057639d841c821707f401e8cd91ae9004611785a70021038612e8ef480e308d401e8e56802301c40da8e4b00ce3bdc0328011057606fa038c22f01c23c240be81b51c96050c15e8071019a057422e810a80e30af40da8e4b089601c4085c3f10d1901c60da8e4b00e20042070c17d036a392c0a1810b058a3c0406680e107fe11a477f8d6722c21abc0da80731c9506d60da8d5e828b05140c941b5836a3c04078826d1e0e05f41388ef300c6050c0e481cf1e12119406682cb05923bdc77c87a11ca5073e1368ede839303c41368f0702fa018c0a185a70b463bdc78482cb227106d6136855c8317113c1ef8a3882cf3bdc0c58ef502ce08e20c5c2af01c2112c0068143199a3c24234846b1dfe3c1404383871a3606d43fe83590ea244042d390930d4a43ec78383d31a0e0c242d9818a836b06d477982711a32392c0e484cc82cf0b3c0b38da6828b0cf46a641118d5a1c5c00681451dde0c5c144811103663bca0a2c6a50d5a1c5c86281bd02220c240a24111819e02dc088844f1c820ae20dfceef037a32ca0c1c03d056614ac409806d1dee1a94033912b02860acc13a88131df2134477b41478f9a021c77f40a79e0e029477d80a71de614ac13682631c963bd43d19184814f3c0c07a852b08ca051c0df8ef90d4a44ac0c180a71ded06fe1388e4b03630fbc0394183801a42e421583090d7235920a3c2711c9603d42328143011a0b24584820b00423bbc78184cb00e601bc2668eff0f9a02a62d088650fa1029e0a1806709a2093c77c82751de902961348f0680e30364779816902fa14ac77d80e11e02050c034815d07e2033c032835d1e12168c36280d91de60c442e0800d02b2055c0c181f70cae134c23e862d0b6a2582008ceef0d1e3bbc0be852b1df60384780814300d205741f880a9014a029c0388f050d8a019c77b85a700221d2c1ea40719dde01a40ae83f1015201c40a38f3700ce169c77b407187e21d248b090530d5e210c0018070830714ac77d80d906f63bca0aece4b0a563bec05482c505860b047848ef71df2169472983f1046d051e0a180cf01c23c040be852b1df60d7478480cd08c2043c1c38efe82231bf42b58ef91dea021415b803d2181043e1f88e0c821703dc1ae400f9c96003c05480ab00ce02b68b68ef6801f003c0a180ad058a1b12007c08f001d02b67798e4b1df61efc77b83731c9602a40568708801f115477f400d828600a4011803102163bbc0878ef1001a112c22e845b08aa113c7848f051dfe3c042848427207a17ac779847b08fe0b2c1628ef71df6060c3df8e4a801b043c778810b1dde0c6c07d80230052050c0068f0504d6003c0a38f0907b611ac06681111e0239041398ef3069e3bea088c00f001a3c140df826b02223bdc0858eef0636057477981b11c8a045423b8e4a82bb003c0068f05037e09c468d8e4b02ba07268b086af00e5057668d81471e12003478282711c960c6c135800f037e0f6c70384cd09223bfa0a3c00f001a3c14011810f1de2051c77d82731e02044477b85a9037e09ac0858eef063604540d88ef304e207220a3c1111dee16a40068f05001e06fc135810b1dde0c6c0118029022a06c477982710d76392c6818f00801f09ac0888ef702163bbc18d8147039e3c242d4800e828f032c13581111dee042c77780fb014a03842958f011df617bc16282c1028e3c2477c86d30b5205720e7c26b02223bdc0858eef0636)) (q (ReplayFast.packedGroup 6 0xdb6300837485d73ac47598ab305d62b8a0c5c923032e0db4263854b15ce0e5c559837b15ca065c56b84e7065a1e9c3b38561032e2b5c27383c90bca17842f1882d15763794560869721be239c8b0818a872f065c56b906315ca0dee19b8aa506523a3a1b7c5df0f690db65648ae7032e2b5c56e836315ca0db42e0836f15c61734746436f832e2b5c2f0869109da2b040538aba86db0d8c5728ae7032e2b5c415882f06da2b8c05485e10d2213c42768ab31582248c6e883af024a04ac6cf859686db194c2c29113213e16d21b5c33712450d8e19c8922829317640a44361873e12f20cbc19715750d761d583438bb237ea0cbc19715ba28a41a1822506ba097e2ec825e86bb2b7451486030bf22b9c3428ae50c7e1a1c5528557105a2acc1ae847108ea2b042778eb10d221e7c1b18e8f06b60d8411f87051526456c36382ef085e1cc4882817706d614d42588d85072e10721b5c00b079a2b8a1a1cadd032e2b9c3428ae506863ab423f8ae306f202a42f085d920390d0e1ae834315810d765148add06b308941a7cdc30c5a37821a1c1970d0a2b948a28ab314522b74573863f0d0e2a942778eb10f4a1a7c0058ae306f2178480d860b0ae60b3c8d44313862602a219fc63720690c6e8a280a905d73ab456e419785d60c6c0cb8aa486372b9c1758a2906b62a4c6cb863715b90c4628c8574832f065c188431995c60c4e56e800b14510c4656e830314510bae28d8aba85132dfc853849b0511053610f814c832f26f43358669032e2a4c0c08ad085c70d4c16b9022859322dc2458574858b1bf41a142c3823e0692160c5e119790afe232848e85731bec15ac6b3146d0ace5e4811f13cd0a6e14d84e912d90a6e4ac84e312b50a56192831f02690a2634c857884eb1364081919684e70b8417e41578936371c25e805d078200c41c6838909a613640e6816502ae165405088cc84e30b943cc426b978e0ca44a5426589ce0cb211ac0f70b1e41a400e8130831f0ee4115809b046a0d440c782a71a020aa212fc3ab0b3d094e7aa8f311ce23d143df8f4e8327064c0cc81cb0a15092605b8cfa847300bc01983bf1b720f0a11bc90912ea047c49042358892145c6ac844284670d5c1b38bb0845f037c1b9833f0a7508461f2820b9a7213320fbc5970b0e3dda0f3cea92115073e6cf82290b3906fe073809f80aa027a0dacaef160106c6292905909f9060e46a8cae82cf1e3436c414d9b3e166a0a4d1d32196367c1d08ad8828f0d541758306828b0edc2b741438cea11220a0c2431af1045633b867d03cd044631f8c970c7e190464d86451656090c31e85cf222503de018801f0261038604784671e3d02b623f904a815702ac4cb897909be2612055c0ab12fa25c2055c4ed1a9d02a62e18ae2814f126c6f040a5823e420425b406b8c76473a007c3a9118500363108dbc801708943ee4009886e4442003c92b126e0d7c1b38938800b068c3d74003861a0a52000c001014e3bdc1588ed4800300040038eef000606d4227845d08b63c047208f09001e3c12000c0071dde000c06781b51c9606f40568ed50006033c0da8e4b000e3bbc0de80ad000a001c77781bd036a392c00180cf00021d4435280091dfa002c01b803d1dea082400180b7016606d4725800d048e16845ae8eff049e1e3c783400b800e3bbc0de81b51c96000c0678001218100260da8e4b007e01aa000c0071dde000400580091dea01ac35290b90b56092c77b406b8006033c0da806b1c9500260038003019e06d47258009037e3bda004c00300123bcc0528e40801306d472580831de2021c77f8009000e3bbc0de8003019e00340a18373230a1a94355819306de1c9c86286f1067a3c143be81e30a520daa002c0a71dee00140548efd001a021477c8211010e3bfc00180b30e723bd40048309000e3bbc0de80cf036a392c0a0909d230902a6002800900020c240038eef037a000c06781b51c9602a477d80f71e020fd4832806c815300140418ef100120c240038eef037a000c0068143014a390477981410da60f3c0a240058612001c77781bd0006033c0da8e4b0ea2440435290d9015602a40028efc8157001c7778003019e00340a18f011c8203dc7798efb0e5a35244028ef08153001c77781bd036a000c06787510d4a02cc058800d19fe33f4237825101f20c4c18c80a91b123bd2054c2091b49029e0038eef037a000c06781b522da392a008d0b90461001e05580a72172000c00380f71e02033c05c80b7036a392c008830901523bdc07082bd0fb23c22070c0a91dee00441848003000e033c0da8e4b19be0382055c003000e03dc0a640a9862e0046003822f014e42bc001800701ee3c0400884c7019e06d472583eb089e22b426683d91e123bfc2d087cd1df20ad45cd87de814f1a94001800701ee3c0406781b51c963c0c1fe8072800f3bec0538ef7055e004426380a90d4a42bc85c80ab0222001c119801307ad044600884c701521a9485780ab1df6029c77b82af036a000c85c800d1e0203e422783d3002608c418486b8815706d460440a9836a392c00180cf03623c0a053c00d0286029c18b8156814f000c06781b51c96029c35291851dea093c7188072814f004477d84c70006033c0da8e4b001a42bc1448c5f049603e42668f031dea3bfc8c280a902210046006814302be) (ReplayFast.packedGroup 6 0x18c03387cb04a5157e1a9867d0cee157c2a3c5790a8e07922afc52b004a131c1aa83510cfa19dc2a2908d0abe15fc2c185b3131e06042da85cf026a281c79c45cf893637e22dac0af07fa3a443dd8f1100ba04c407d81031eca1df436686b30edd16ce2c1855f06a200942a2908d0a563e0c0c0898e8b070d444a4455f804a0d442a2855f0a560d541a9867d0cf619c417380e70b0625222d8c1a50dca1b8438e906d0c21160e2b6895703a2160c50391cb18ae02941ca904b1865160e0e8841d214e4174853811706ae472c59585738cae08522afc355124d079645b81e48abb0d4c4f1452b86a20d4c295433b8b36085432b833a8a9319dc338867b0cfa22dc2bc82e70a8f071426d452b91fa108e211890e89bb126c2cd44cd864e23ea211c35b11fd0f5e84090a2879725e4486811f12490f268d98a9487232a1c1b38a78862b1c745fc819b154d025e069809685770d6c1ab89c88313276c27589e081f303e47d385ff1f7503e630485fd1f59009607c832709ba14f41a8802506aa0d4c0c482bb0ae60e4418a8bb309da2ed21c8cb6309da2d9215dc5730b060e4415d8bb30b622d8a1c8cbb5062a2d9215dc58320b60aea18ac5b10ab906260c484dd0a7a00941aa835d09210b365118cad20b631b20c4c0f90cae128c66d835501f2137429e80250cfa06241938aaf059a0a7c18a908b1bbe0e44295431586a203e432b84a308450b361a9835106aa009407c84dd03120c9c29e8aaf057607cc09a86570946108c3dd42bb939e27744dd89fb13f20b842da418989ba14f41aa802501f2062400583270921062633e835109ba14f41aa80f9099a15242a3855f06a607cc01281350a3e195c25191c509ee19ec26c8d2902a6422c1938315062e2abc1eb81890f760a5c04c809b0b9e02fc6cf82cd0bbe0aec3f583c90b662ad215dc6f71e89062655789010b9e07cc09a81891e8a3e0c7d48f19046e0f2c15881b900820354299418983e624240c48f551e9e3ce406f8537057606cc041870e8313178c0c48f8d1e223f9415880410f29178e36f90bf0e2e1adc3c985371e49173e02684351bbe0c622dac63f06b642b45b1811f139d16ce2d98b9d0336047c63545b38e3e1d9c65590f317d516c61ad85ab987627ec82d8c2a8b072a642aeca8906b62af21c8c67d07221672295c91f187e309c7438ab889bb03e425183510cfa37d469484dc8a2741ac161448b823e252a212c5d71b39079e4ec8b7720b62e8207cc35106a603e421281e716a109ee13d80a883cf0d7c0f3442581f20d4c8a6835701f10f1e1aa80a881f30d540548351004a03e4212867709162bb44df905b078e2be2245c351004a03e4212867709162c744e4905b078e2cfa245c3532291109633e8b2f0a7a14aa07cc35106a603e2211cd2909b109ee4eb811f16e5079e5cf8357167903e665c8be106b62e4a012c4a30cfa0d542cd85830a26108c33e8351084a128c8e2835506a619dc19d8dc70aba12f42458be903ce05c40b78025043a10dc21884d50a92157c07c82a304f603322d3c09b0261169614582a284ab09546b782a28b070d542c145138a260d445b38353176e0d6c620459b8c9e16565f484d88b07376c25186571c66136408183968ae72dac5dd835b188d144e33e8de3076a144c6e345619ab60a8a238c1fd057211c22afc2d505b202fa2aec4a3238a371c24584750a771c0489a453583162652295c4a31bea34a426a4513894619f425e83a706a2079c1aa8be920c21352284c62509b10f1e32783c689bf0e5405244d194822bca266c701224d124650c80a9194632dc82d8c60891746dc29e8d0e88fb2a445b88b8b13aa416c5ca41938326144223dc6450c7e2c8a23bc8d5194111d6092812b00690e860d783a0851314641444471857616aa235c3e910b10be62e982f8884b10943974469838e333a233c5130fb5112e31691b0885f14748c4442b807223a2213c4610db906260ce8188883b126c5bc43fd81d627fa1edc51909890f6606d8d5087af19a4864429b853625921e9c51b21690f3e6008c0f0a5230321d0c0d30e850e5e098813500ba378a1bdc1b711190dae0b889ea86c7436489287711a250cde02c8389086e0f0218dc46110410c6658383ef07ce0f8476743138a321a142ba41978a3611fc1d5844083173cac4a940a98632065c56b818b154a0c6c0cb8ad703162a941b18ae501522b04276831321a21e9c3b385670c82181c762431386c60c4c57240a986c62b9419b80a9228a445c56e4337866e2b2455d80a715b90cde1b18ae50c86065c56b84e70cb61e7c37187a70ece26f40cb8ad706c62b94273818b154a0764879856722de147c2398ad103aa2aec559849d0a2a05dc1d48ec8863707644de418b832e2b5c0c58ac90636139c1b5431b832e2b5c0c58ac915ce14a419a8ae515760c6c34882eb8bf242f20c7c5830d15062e0c5837b1566063c5608b991575063e0c5819715ae13b41b5418b95ce062c340818b0bc2178c2f2819715ae131c416833515ca18fc1cb90630ac2158c473916107b1062e491833715ca2aec31f818b032e2b5c415882f05d61e748188cd314522b442518517084637d4285842515ba063c549836718362a0a0c7c18f0de50e5e3c285e7062642ea196c77306590dee0cb8ad709e20dae1b58ae48317147c573863f0315))) (q (q (ReplayFast.packedGroup 6 0xd4428f835506a604f419c803a82f7060424b8101a11e066a01dc35106aa0d4c01d810106ce2c0c0bd8afe80770d541a88353148a272c5748a87168a18fc16f811f007641f20bdc497030213f43ba87770e3a1ba439283911b1e0b8408f8d93056e15ec17e413d961e279c5aa8aa917ae2f241598497030213f472687748127147c012835506a20d4c33e86770afe074409e867706a60c94001867d0afe024c19c8b0d148905e657491f1150d024e1a9863f02e605e4080835306a20d5428f919f06ce024c53c417986aa0d441a989cb15d22a1c5a282df09de047c83e8b410b82105209ec9e716aa2aa45eb82b3030216c2067c09b075a02b2049c11f03363ad438c90310bee4542034c26b154e2f545fc83d68007000c19280ce8007033c33e8677000615fc0f585750a86147c1a88025022a4234263835506a605bc0b48173214e01a404981791e7239c4798813d1eb505e60bb835f14ee26fc08f8aec82ef2a544ec811f16ed024e049835b06ae03aa09ec37b20a6339a075ca851392047c58e40939e7204041ad835703022caa034c09300d20d9c4e08a7916062bfc08f83d6812742345a289cb10aa215c5438b49023e033479c8e711e623d6c4f982ab02fe05ec715406997ae2aa45e482b307ad00ee1a883530b8613440058a3480070d4401280cf022a4234001803b053a3c4414c8f870086155c0348f8303662e4406987bb02ca05c412891c880d3033c1a980688077033c1a88025022a42340018f8d0aae0d4c01d8fe500d320a4020403b898e0ac401d8f8302de05a40b98f391eca3a44336909d17f900ee0d9803a808f087411180348007033c33b867d000615e4020c16909b500ee06f82d30e2a078a001c0410ada150c2a2808302f2033c2ab802506aa000c01d80471e323d140fc8297053e0a745be83fd1f663e947cd8fa901f63ebc0ff803d1c4a3922023c557019e15142a1856d0082000c01d84c7035e036402380691e160dec86c90530dde1aac0f183731e4a0a648c28f1c80d315b4067800300d201042ab85450a8600ec023817502f200942638355011207e414b829f053a2df41fe80eb004603ec06682ab0126020c7f78fc91ff23fdc7b881ff17ee0dea049c0d9035e0dcc0f1918d0dde3db486c837a808f05940008297053e0a74117403b80d200941a88353022e03fc01d817500ca05444268093033a011c37690b70d2a040615d825313cd024e04181b91e3207e414b829f053a0ff407580cd05563ecc7d28f9b1f523ebc1c1845503fe036c8554047835e067406c81dc800701042b680cf0aae131c08080470006414c1bd8092808f155c067856d0082040407f8083004a131c37786ed0dd6436485b837b027a0674023816b1cb60a5c5f38ebe808f3a1478581f9053e0ff47ba8f6d1ee60e0c023904504ae3dba001c557019e15b402081010006024e09e81af033a077406f809302d63c2c14e8f70827b3a7c0b58f6880071c2c07f8117008215b404180cf0aae0094263813d036e05d40cf817703f20a7c1fe832504ae000c0c381df1f663e6c2988fae83bf0aec0ef417782ee3c643dd81dd01be3c9414784511e45067e0db811702ee155c0cf8f190f76077406f8f25051e0a6479181ff1e39067e08b813d02ea06dc2ab81f9052e0a7c14e83fd04ae000c0cf8f9b05b63f220cfc1ff03fa3f5a080c025098e0a441bd90d920a61bbc080819f02e2396c14b829f1d7e07fc755419f80020a5c14f8f5103fe3d2a080c19f052206dc080808305a205c47a282ad05b7037c0ee42d19cb607e414f83fd1db63aac2988ed0855b020c0bb87bb03f20a7c1fe8f591e9614c47ab419f812605c4000829d1ea9024e72d829d1d8d01060678557098e024c0cf81af07422e443778041007243641bd8291852205940b88e8485233cc40b58e70812715b42638557012205dc049837b1ed205ac0b28e9f0f7632fa049c09102ee1b3414886b302e2099c13087bb1f52024c7cd4179819e00941aa83510cfa2fa42e7854f0cee0a242b690a70aae05c40bc425386ce27020bcc3fd0936131c0bc90a91c66094c148837b1d0a0b447b44291a1b2414c37786ab0742327c74f425383723c647858f271cb60dec06c845521b21f1c3ea8f210dfa3c8a0bcc3fd0d923d947c18f8f1e223a440698039010e3a4426384551c06082c7c4825910f5033e1a98355019e19f4853841d0262040c24d833a819f157c295802506aa0d4433e8677026a15242a28543211a094c1488f390106033c2bf87bb1e8a07e414b829f053a0ff40d78f591ea23d2c7aa8f5708aa0e1c15681ff0096037c0bc82da819f0d448468f3900ca0d4c33e867b0ce209242b682e7209e35ac7ad80cf01e639c4000844f1eaa00e40dc82b10a650a461a8835506a61162129c351004a15242a2908d0a860d5409a855f0a560d4c33e867b0ce219dc129857f05ce033c07680e701e60a4422cc94506b6122c48e42919e723d547ad8e71000206e41588039089e14ca129c351004a42341aa8135098e40f43dd808903f20a5c14f829d07fa03ac12980cd05560a4416584591e72332c7a8445988b206746658fa488b33e0c7b28f8f1f1a11647cb42918b06000c7c18f651f160a447c440038106067407f8f691f663e6c7d78fa10706011c00145839e8a3ce4117cf4b1ea208bc7aa4253826a) (ReplayFast.packedGroup 6 0x66c38f875f02f6000c012867d13da282c3d589fd092e12d41ca8342833f0474001835b035e067c50a41af823a0d5c0018025164a0c944c3419f81d600ec08e819b06b61c7c373817b000606a40488c1501d600ec08e819b0e320b841ad906d0006009433e87ab0b5619f41d581f7088e170420c913120f905ee08e800306a62f641ad8ca6823b0d440018b8d033e0d4408e803b01d6000c0bd84ed0e5219641aa847d06ba2d8a0bdc3511d0e27440ec817a833f04741a880eb00760d4c8248b44823b0d4401d80eb0ce219f41a9811d033e215c42a81b9169e190485681af1272371c092812b1b3e2d320dcc35306a204740058b4c833f13c45a08b99168504761a880eb007604740cf84f1139a2e644e7419f91fa067c3cf871b05f60b7c71989be83632e6461e419fa0f2276208ec0eb0076076408e817b82f60dd476287330c1e447a0bdc60503b2446c330411d86a213c408e893b173224f208ec3511c6604740bbc9e916c1047633e835117321eac5b340eb8076000c012835506a20d4c08e819f01d62a3c5438a8d02ee2a2c7198a7706be2a520bbc1d909da368c0bb40eb800600941aa8659007603ac566817b157e06c43b090a315562adc1ae8ad4836319f41a88355004a000c01d8353023a067c0758a9f02f606c45668abf092e06048368d8509fa0d5c20c851f14fe06e43cf86e3035202442238ab6837306e46df84a7039506e632c8aab0371072e41288cf02922b520d8cacd157e125c0c08659072a12d43b0876920da1ba46c284fd0352106428f8091156e11140d881cb03323ce455584ef170a101c73041cb894e052c26a41b9a28219820d8caeb094e040c26a417b80060d540758353153e067c1ab8e3314fd03ae012835506a603ac54e835b15a503ae0cf811d06aa0d4c01d818101d607640bd81b1153613b4851906f20e906c61a98355007604740cf80eb03b238cc53c8367155105ee0ec81b881d7420c37286e90dce1d943c5873702f603ac54d81b10373149455441b18ac613c48c340eb86b60dd41ab80eb0a3e06c2075c0eb16fe2a120d8c6070ac9067e1aa835306a206c448d411382263cd20bdc4ed214504761aa8351136e0d4c4dc811d06ae26d208ec355064a23e2089c1990226067a01dc35502f600ec08e8353036324741ad892680770c9401d40eb86b62b1201dc17b01d60d544da803b14f6009453e8353000629e453f81d9023a0604276849703622a120cfd08d0396466a0c7c89b1e360674789417b822e19f46e3835302f603ac0c78aff064a252a0c7c35302f6047c4f141878b9a19ec33890e9076616148d2417b823a045c001867d1b8e0d6c166411d822e19f46e3811c82ef377454a411d86aa0d4413d40eb8cfa045c6e380eb06a20d4c1aa867d02ee046608b89cb150e047c6e38b4481d71914001802506aa0d4c1ab80eb182e05ec1ee865f0f3e08fc2ae8119023e047454e881d15422a6424b84b11d5a09c41c2818f154505ee1a9835500060d5c0758c17004a0b94322865f0f3e1e9c391823f0ece157408c811f023a2a7c54e881d152e060424b84b120c611cc1a08271070a148c293856706ca081c0eb90aa81d70d5c08b867d06a6371c5e2403b8cfa38f2001c17b00760d5c0bd83510cfa03ac01d8355030e06dc322800306be2a5416f907d033e17245b0419f8f562e5a001c03b02f60d441aa80eb06a6000c0c381b7004a067a0dbc35f1741067e322835f079223945c482df092e41cc83e87190e3e1704309875f0b0212d475384d0830f0d4401d817b06aa045c853817786be05da0bdc03b000605ec1a88af682f70d6c59e40eb800600941aa835106a619f433b817b030e2bec59589c9150a0604075819b033e1c7c843857881d7045c85380ea833f147c54289c9165606040cd871920da13f424984970b3623920c3c03b06ae05ec3e983510bae2e5a0bdc03b06be000c01d835106b60ce4494404181120a8a001c325000600941aa83530cfa19dc08a8187033e05ec02081e482f7147c487898f12f605ec493419f86aa281a0c3c00306b600ea08ac657083a429c09881030429000e19383250cfa195c1aa819f06a204544a38351127e0d44001867d0cee15fc277893b08fe24f208ac353030e20a40128351022a07ac07384211279067e24d8594822b04541a9832503dd061e08a83530cfa19dc19281e4822b1514020c15509b500ee338835306a200ec0208115035e19dc33d867d06aa009426e90a7022e10740c382fb0e421ea40db819f05f61c843d4871f0dce1c64836876313ce2f5c841818103a215e428f84fd0c1a41f20dbcb550ec629120d7c2dd05be0b844668ae8833f2fbc5a991a31c6604c20c3c35306a2061c4a7832509a1061e2e081151b3905fe088907c822b05fc01d8621226a173c1c686770ce219ec33e835306aa429c20e849b10ee061c2c782350426083408a8289042a41742bf83fd05460b5436241878c4244d46cf810322ed05fe1a9858517c101061aa835300762a640538aa080770d4c01d80408203060408f8512808319f433b85790082151a01dc02506aa0d441a9851f007625344a588ff020224e209ed17b1681040624b818109fa1dd438e91d11239024e0c0810080770d4c5e2803b0652024c0018353027a05fc2778bea82ff0d4c5d7413d86a611fc5dc403b804a)) (q (ReplayFast.packedGroup 6 0x194031811702de06940d58f6701fa3a5a104c4ad00ca018c0118017041108560fb864500ca018c01180171d8a08260e8916502e9081e0ff80c509c640b43cf823f092a07e4031820704d237c4209420780ce01947ec830d1ee107e619780c503fe12b400b802302720b3c32281f7018202cc032806302ea07d410381f90412170432e879f06be1c6c839883283f3081c32281f90b8219743cf871b20e6200a0fcc4ad002e008c09c806300ca05d420a841310520e5426d81f9101508260338063082a09bc23f8225004d081e0fb820706be1ffa103c1f7023e0d7c41941ff818a0ce441b81f683cf01940318f2f1cd206ac0d284cb01fb10ac84e837a818b07fc07e851f23fa031403181e683f3138c35040fd818a018c07e883f0672213c0f3c1e703f210520f3c6430b8219740f381f988fe20ea0f3c79f047e018c207839503ce20f41d4883a81fb21440ff806522ee077472a8846818b07e406288cf03ee1fd40ec8339109e139c07e832c83ff0ce442741f9818a07dc467806500c620fc8fe851f02ea1f5c08b884f03f220f42768da321e61fd20fcc12d0a750316467806503a205bc062883f23fa45dc2b8851f107a1f5c42790df09da19042b188470f0a15a42f38e88818b05bc0e888cf098e07e44278331018907e6031826509ce1e7c3d3823f0ece45bc4208ddb0f8a20f20fbcecd00c621cc2ec8413075621a20f3c4e320bd077e2678f7e83bb019c2b48fd10b820dba0ebc49d0e0d074e23588c51dc5072e1da851d0d7d06e62ea83af0cce19d46f541b78b1208242cc41b1941628142968a14835f022c727419f835e45740cf41afa2f20f0a0cfd1790781066e80583df2031062604080871e1d05ee32b84d922ee18a4318817a830f190c23d4181a056130a0bdc4a505d905e63348633027b12ac2548034810b02140438ff2823b15fc0e3857482330c3429b82b106c61c4a089c08d0fc9040605a80c9091d03ae8738ca681a714942908c0a812f18e45f6406980a60f12022c2c1198100ee6fc84c51b52128409840258942169a001c04500762884001803b004a011403483c706a2025c5c780d318ba0d5c5988e33132d034e6478181023e474438f86e701d5025e04b803b008a009464e409781a6025c03481d9007601141a88181020208fc3c1811316be13ac76c4113808a00ec1a88b6b008a00ec1a8835d17290406022803b06a2034c0c08097092e0f1c08f90a3096a13ac1ca8b5f06862e52069c3c7012e047c256806903b200ec012804506a20b0c37286e10e3a1d9483680d31826079c08e827281a747445c34097812e0d4401d804500d2034c5ba409780d200ec022809702020d6c8d54101812e01a401d8025008a0f1c33e8e33131a38f40bd409786a2011401d894706a2011401d80691c66061a022c069078e000c012835506a20d4c33e84dd008a025c08c833903e604d433b833922f60764080813d023e05e449d892d0302044a0bcc49703b213ac259823f0f063b6209ec339064e24ba080c1d905be04041ab893e8203125c08f810105f624ec73e871e82330d440348339099a0d5c47e4097804a025c19c8902812f19f41aa84dd004a025c19c896e812f19dc012917b067225741aa867d09ba0ce409a83c7023e011403481d906a6000c0f984eb1e890116012800306a20d5403483c7008a0ce44c340458cfa1374022833912850116022833912090116022833912e101160c084c7092e047c08091d103a61c6438f906d0dce1d7c6c284fd06b6364c25a8457008a025c29c87790d6101a61e3803b000600941aa835106a619f40348b4b179e27845ee818109ba2f048e8811f092e1c6438f906d0dce1d7c6c28d93096a10640488395088e2ed2034c02506a601a45e88069004a0d4c33b867d06a20d5401d8bd509ba2efc5a489df078e459c5d484eb09be3a02034c35300762fac03483530cfa0d5426e8bc480d3000c1a983c706a219dc03484eb0232193c333813d02f2176c0c44179830204048e8855b22fe1c6208cc4ad0076000c012835506a629144f28181033e41d418a877480d30f1c01d802506aa0d441a984ad0cfa04640bc832900d229120bcc1790ed21c84736819b127105e673690a2823312b408c83d7035e2fe208cc9cb023205e484b90a2835f047c19c88fe833f46645f74187836e2be20bdd06b0fe1047624b90a320ea361425a84eb0a46012c3a040eb86b635f465740d386b631ba01dc0d301d6047401d800302f6061c75a8cac830f1724069417b83361c843d484f10b921982069c0eb023a00ec012867d01a605ec1ab8187033e06bc3d581b0835f270c7198900833f066c38f86e706b61fc4607867d0f56325a0c3c0eb007604740bd819b0e3e1b9c0698025033e1fc40c3419f807603ac06990491401061e824835b18ad05ee06980eb00760d4c0bd9049175a2f0c5cc8353176d05ee1a980d301d600ec33e817b09361eac6f08ba282f741245e240d381d6047401d8003004a0d4c33e817b033e2eac5e789e10f5606045e08497030e2c140cd81010e321c7c83686e70ebe361427e81a9096a115c0e0836501a6351a0c3c3530006047443888cf01d600ec0c38bdb0c820b842e1907c833f05ec00188cf01d60474170803b004a067c0d78181181a22f4088907d06ae2c940c385c3191506be075803b023a) (ReplayFast.packedGroup 6 0x45c0948123039e12da0a3c22910460c1c0a3862f1cb11146096844f876a230a217cb5709d22db2210c3af102a130220bc41718f213c4602441789d20d7c60e43d78f9e13d415b8de087a71f3c1da8de122960ada0e7c395039d0bd617a827e878f24d44a9835f13550d2e09c863104ff09fc6254221844216720ddc1bb06950ece23f8df90cee358c1c78310875b17641d7841304c2167a1cec9071fa6253a03cc5d900f10636014818c847300ac11c4137897204da006c5d500190e3607a846885db161c176418981060622153c49f085d07ee33882a903f60a9a0abc64f02ad084601f82108473007411c41e181be0782173c2e713490e2e06d918c857b0af440941cf9046073a0ffd13f03fd026604c8d3486eb007c04d805d1eed0d9604d834185520a9c16a828a867701741e2432989d2260a161c4ef12f509ae1358c0b09c62ffa135c4e909de3142120d191132100ee01d8241065e2672120c5c306ea17041208ead22f2089452842418682310a03cc47f078d01a66f18de5093a119c0c9839f085100ee054832906ea01a42e0826b0a320b0c1b2803b075230f2034c0690b86268c13583750b8236a42e18375067632c2034c37500d23ab41d940698716247c1c683150716247c194826b06ea05f42e0829f081a10543298069073a014c03c8e17006a129c75d84d90a3e150c29e85451d4a451c06682410b72177c3958ffd134239d438c438d9d0e31821c5c5c106ea09ac83841ed8d0e07b41e9406984ee1054329838b00d10ca61c685c304d60dd41eb8329075a310a1ebc32906ea445c1c6432986ea0e3461e8b991946180c2fb8328871b02a42e1838d07ad0f1e1d58da8871b0f1c1ba8ead07190f1e2e183c718850f5e6338a1f20b632a21e3cc3d0767002c52843ad875e170428e844908220d74897432d822e009a135c3ad06ea0ecc756826b06590ece1358a50875b09ac535432999721ecc63f42cf8c86191458f426b84d60dd423f832907521704209807b059d0ca61ba835d076509ae19483c706ea0eb413582cf875214743d8800f1bca127c25085a71eed09ae23c817d001e1ec4092849f008e05f4135823d221236cc16743c9934224c41af894e878f002c1ba83c708fe30f21e3c00b0767196424843ad801630f21b0c4bf06c209aa1c5c38b232d0e8627684e7189906361a88031003607fc0e1827d031a03321c8ca3511e90b0683b82c0871b3184651905b14310dd62e483750b86307a0a5c14b22ed064e0c98dda84a718e4129438589361474059826b1b8d0dee64b852119050dd687c800b0b9229221b7c4a705f90d961d7851922390d8e2508226868f0ebc8c0433b8756310a18ac33b0b86310c18a85c305320d061ae8a7086770a642e090a4827b04f4285432d8b8629c2194c5c318850c562e185c9183d089e113821f006904de0848136861b02dc065848c8523205c14842fd8cae470217dc90903b2264a17bc3b51bd23782176c3a50b2d06ae2cf83a5035507d605c80c903e90a7e14f897e85cf25d4271898085cb41a48d142e1932213b44b940eb81d6322216ec23511150b6e8788c108327127428a8193020a1442169c0b522d50b4631c86330cde12fa167c5c10b710b36159803485870ec420b804f09890b068c58c58830b0acc0c24127825e049a15dc51d056e12fc25e83a304d50ade28e849f027209ac1db84c485672dbc25f4199820a0662156c15302f5049e0938034855704e413587ac853f138c4b9429d8c0618144a04299864a2672148c1030f750a3e30185f70f650a261e785250a5a300a119c11f20f905de0bb8afd02ee08cc5a0417782ee0d5c4f48b1281fb139c07e41a7834e1402129c49b04a509ee09c84be84e70b5416c80cc84e302dc8234181817203240f74017802e0602089c017022506be00b81ae82f7005c0bd4179802e05e209ec0170279011e00b804684d7005c23a4147802e051a0e7c017039d038600b80e08473005c11c4265802e162a129c0170d4508be00b90dc842b005c6d24209802e4672103c0171b3d02fe00b80be83ff005c6244149802e05220fcc01716b907de00b91a683cf005c24041dd802e0bda0e1c017068d06fe00b86c08357005c6dc4185802e06120d2c017205105d600b8d6a829b005c35d40cd802e033201ac017006904e600b902a81fb148419640c5802e0532061c1c303dd030600b808916fa00d481580b387464772033c1bf0262274c09a4017a3ea005a032c38123ed018e3188508804f14546e940238dae188c3d64021a1721a9409f40178fce0c9444180c50042005c01181f706be237a011c263044a20240318cea802f019c03280630046005c01380b3065e176413780c306860ebc8ed40b39122009c0328063065e02cc2e0817500c6008c00b81390752104a059c32f06720314059811711ba191432e879f0e3641cc41340b3a3fe009e06280c1016605bc0fa80271bb61eb43cb86310182008c0ca81f706ae2034882885c804f2284010c0c500ca07fc0fc820700421fdc26d91770a3e1ffc0ee8e550ff1008632281f7095a0194031821509da233c10483750e6a179c32e85c1082a11fc01380210186367419791771bfe207a010c063095a08540fb864504120dd439a85e70cba170420a87330dc6008403280fd02ea079c41484db023e0cbc40f40fd8042)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9a152c22504d218dc004859d0b6a000c6e185d706ba0a94192829a854b08946e1822904da096419282950b7e217c00082a51e9516fe2df8f1d03fa3c822dfc5bf03fa0e4c75545bf87263ae2152c2a51ea914ee7a58f5b1ce214ec7a745b58cfe10fc15440098c4e19a433882251b3a167405080090a4d0c6e112834085d710c42a7831b15e20ef441890ef1bb50a3e294828f05d516ce00e88968b6308a4054435786ae3a741f38e9e86af0fac1f78fb686970d5c1a545ab89ee152a1e0c3c11455169e27a852f1bc1133e26484cf1ef90ece1d983e71cbd12ae2e886d680330064255459b8cba1d8c3208c208b2b021c22a910084f30abc13c44b580be12d22c1c3e30b0510ce219867e8b173afc1f28ff08b070fc474c41778cd605da2c0cfaf07ca3a7a210c01b084115ee0c0841a8aeb02dc64c42b9855e0ae22b8c51d149d119623285f284bf097c2984569876a167a2b3c5c70a610ae615c82788abf445417f454d940e178411b40f981f23ee47e186011f55060e2a5818286cb08842978df88427081c2c983648307060c10945258a4a1532252c4a513d908862c482208a5f18b4297813885d7446427382ea855714641558139074e12f22aec04506f23d8a289c22b0a610d8e059834f06c637821e3ca1d078e2b82260c3a5077207da23ac5e119710f1e08f8c648783297408f89b286f711d424342a781ee0a9a18fc2d714d9084e1bc837a828f2e0c1e084c0811b084c07440758a3a0c7c1e3406180ea0182016c019005a0f0c8e34061813604ac1db806080830234020402584520ea43d8800f015a051c01244d180a60f0a221d14f08550e861d084d086c3144c4bd42b78a3a0adc1b0438f88fe146c1d483111bf20f6c2bf838f227a110a2adc9b10a72296a2a6c52914050d1e1148ab8837312fc15984bd106204c2062c01d018902ce24f80b2801b00340dc40c180aa030212ac5d9068d019e02a8066818b00ac062424f849e0952287c1ad0a9910be2778538811f265427389828117022c047850e83f310bc2718b58827b07e409e454982c234cc2bc4547985a138c614432f865e15fa16dced305b5045671981148a6314c44b5454386ce13bc3bf4531864a14c229ec3bb074e0c1a29dc3eb02150bf624d8dc705660bf40984539823e426469e865a8a6303f4199896a8a573f148f843938726327a0bbc1b502ee0f341c8452784d20aa2291c67d0551046e0fe82b90235144e276899885870b0c4b34509816a455227ec7b909b5137e5368a6709da29620f3c1e70829137628e800f212a04e226dc20d1a1500561c38015113d13566408c6289a331ec62d44cd994a286c0ec8be2896f07c41be44b580b20d02259c3cd130912ae058807c89171464245831089532bd465d44a588e627d224ac8b5114e0002248caf10f72163a246cf7700aa442c04e844101723b02245d19308ed0c7e885844084530c7c11444819d3e3ea47e08fa11f5e22741f282bc86570ea43e14229865608a223ec0fd135111a6234890c88f7112c25f445388a6396a23cc05300f911de08e81ef0afd07d60fa8e8288eb404422343679cf231b20dac8ab036a0d9c5778b468337066c1f683e107ce401a0cdc19b07c60fa480240e981d20a82235cc3917e5119e2338cba88d3265c0ec895481df03bc15442fb85f62542233c5c319690dee022902081d703ac772837a830723540c184770a42321a22cd1530cb9115e06d821084cb194c13285be88a70fac794445189f23b72146d1c307da0a32210c0310785105e8bb859c879f3b1c1f58ffa842f085c08985be878f147422343b39d560fac7e74377a08223ba1abc3ef07ce3ada144c2891d710d2e75c83eb1fc10d265de8c8518d61384611428987ca3f720f8c0b7018e07c2069c289079e034c60a41d386ee074a146c80705190cbe2318578865b0ed4243428783fa0ae41434307840e07dc4664233a32615f2104c11d08a5073e274897e828f01ec23f840e82530ea41d941239c36099410440fd8452051c4e380fd0152073c1e3823307a62c6c82b84ef00f22c4207ec147078e2cbc11981cf01fa114458d84ed007619843cf823f14660d54091812881fb073c11981471616271c59781d9078e00ec054905b1636029c1da822b1642086427380fd21ee0cb45944233828e2c5a115c7cf0b8e370c092812b040d073e59a8147878e0cbc0e781470c8a00ec05482df0456081483e8219022e171c4d8811f14b508ae0a38a5084530cbc1e341cf94d6051e1e3832f028e19141e3803b01520b7c0e783d7045241f4115811f06be31b2115c35f144508a61e381470152073c1eb82df0c8a00ec11489e2839f02a416f81470c8a00ec5f0907d039e286408f8c60839f191401d80a905be41f408b851d001e371c50c81cf0f5a230c1db822b06ae2e4a115c63106a20d241a541cf8c8a00ec32e87a70ece328c20b81ce845308cc5e24147878e0cbc1148645007619743cf871b028e02a2114c2290c8a2ee401d865d0f3e1c6c0549073022e14643d684c5187a0eec44a834b06ae2da2114c645007619743cf871b0152051c61e8645177200ec32e879f0e3602a48398117040a08643d38767084227dc61b8bf103b235ec278907e839f076483f8d7a828f27dc8f88c28802f171c1da84f50456005a094c229060e051c3178ac28247) (ReplayFast.packedGroup 6 0x7cc001848a813f0d4c0f9814901ce027a0a4c67706a609240c08175038e07cc04d814907fa0c420a4c6770ce219f40358294813f027c6aa83da824b06bc2de80f30ac1023e0a4808f024a31fc1e98c2c824b13a40928149011e0b5c60c8bf107ae292216bc025059b30f444a821714a100961d4802482930b34271814918c10b3663f8149977a049404780790a8d04961d0822900760b3408b82db024a139c16b8219046e328a092c08f024a22cc0a48c7e85af190c2af80a8859b0b5c1668c3685af13c42738c07001e30b2166c00f05b5023e047899d14860ca44b187e9042e2462012c3db004a050a162c521142109d624d827481bb23dc48881d91229035e16280dd01ae3942162ce9d01a23c5a156cf952026407c4f78757237d0a961da844f069e016c14a429b862a197214bc03b0cb90a5608484c4846f0d3c298410780ba03dc09890cf0b22041a118c583046d06ae00d81aa842f0ebc1b2417987f205e200bc7cf002d080e3e78362818b00bc062413d8b1a085a085c4dd1705040e08185488117022c09e40138e7a371a008cb1118320c9c0088c230026292400583b5072a0c542cd879f047e1c6c5fd902f13e1004e2988c228023306458882310b0a0c9c3bf83790022167c0858259002609b47578ed71d7a09e402582030df5004e06d80131fbe3f1c025806d0d4e080e37a83810735004e15780211f9a00fc009813e804300f401082788217170460c858504d209b412c8fcb1d963f6c08587910bce166c611410b8216182a008c58506f21dfc19382250b26004412e824b20060c543aa8cbc80230de43bf82610496292c18a859b201e3bb47f6879f007e04fc157871b0d4a080c008423198321674131859680271a9435390b90dea08c4009839a8523086408b856685130054298427d862a1d8a135c42f18b508ce1ad8b8c82870ea45cc847f1bf20e3c0a1849d218e44f411941a39ec23ffc7738f2d03463efa00bc51d002d093e2e28a168347068c34d424d99ea0f94707423b862a052c65e42379f620f94751422b9cce1a22113c1090c5a4382109c49d0a1a009c8618ee0840f1934255420181660b3204ecf77013a402403a41f980aa3b820f0c11f138907261928a30836f036c0e441ab805200bc156419da2fa107a090c4f71ab103fe07f819d02421a520c1c4f70a9d05e601f824c815701ec055414b8b86267a084c1350262042425e40e3845204c2069cd431a8219fa020c5cb0081029638c9072810b0bb411381aa8083194431a8669061616141dc84c10c6605e40db844a802b08a4005822506ba00546ce8621014a01043338569026a000c14d80c710be3d82020c225002a167c05286370012021419c835d00160102063c03b197a1714611404180060c9407e80411845029631b8009044a00542cf808507723674317856921d20d7400582290cfe0cfc04c85b5087210fc1a080a5026a01f40638327155e217c128853a818f08a416280c7026a07cc11b82fb1e7a3d0c79f8e631e8e0ffc08540c7826a07cc42f85351e8e3cf47a18f3f1cc6171408540a5844a00542cf8637001219fc28b8863067e021406383390149031e19280fc814b08942b4800b035636741ae80c6810b0d4c16b85b48083021465e4015802a175c0058cbd06ba002431b80410a2e029433f40418bae002c00a8cbd06ba0104052c003184602161e68c848083021411280410456005405285890bae0d740058009067e218c10980c7829613940c140858c6e365c28b800906a20cfc11280410456002c2eb8015014a1644317835d018e021427240c78306021620b814f15b501062eb8015014a16441ae8225001218dc0209035069e000c11481350796308c14d8f5704da0f9473840418bae002c00a8cbd06ba010400184b31845010600a85d706ba002c1148009012e04d41e58aaf0ab900560528589044a002400a8003067e218c0208213010a0dbc07e40858b120b5c171828b066612da020c225002a000c0048097067e18dc33f80a50b2216242eb835d001608a40208d8105c610f413e826d0642091c1998135155e217c7a78f4b1ce23d6c7ab83f50215010600a8003044a218c05280fd04d20aa404d836f040d0056112834f00160d7405285910bae002431b801506f201041a98d810cfe0cfc28b843d09ca152c80d900d20420f7c069404186f203f41148325052a0a6c42f8f62802b09a400580a506ba150c2ef85910b12188431782250452005415182a91b0219f41a880fd088e1124127828b08c20c9418e80b7018e09241368295091e15340ac82910902155c0f08f54802b0894020800b014a0d742a183670efe16442e08229001218dc04d820701f609b418c843d086a19fc1a9829701fa02142c586610f3e09641928295047e0a242a690a304023d2c7ac8f5700960052052c35d044a002c00486371cb2370c2ce83a504d201042da800306a60d441528297086e10ec05280fd03ee08ec01a80fb01c6150c12c822904da0c9414a854d0a75038e1bc80e304d62e941ad81f881c7021480d90011faa4054136825901c60e1c7748fe707d64392052c2250b3a18dc00482690b6a370c1ae800b072a175c0528003069102965108cbd06a2000c1148c23079a029462742a584d2175c15285be814b2dec0528aca8b7f089431b80090b3a16d41a8835301fa)) (q (ReplayFast.packedGroup 6 0x315c4c78c97044a144a06bc98f01ae0ce465040d7992e232427784f109d2315c6488c77046e107410f82aa811b08a45694087a02e10a2041c6730cf60df451d40819cca14c203fc34d068901660f8814c80830ed42cf859705da084c24640178082005c1b880fd00fe2364478827d0f3e1b8c1ad88610cd60bbc02c880f0452021c3fd88a31b16007c27a88d1116214bc10b8c7d110a0f3447140598a62010200bc01700820a5c020863f0c8a0164429401791b2203c2d8879f0dc6020c04087fb1b2606a408b88a3002e224a043c0830dc602040548d930ff5016619088748083010407787c8808301044758083010e020406b88c7100201644548d850eee1ba46c987ef066220d202cc8eb01d2035c46b868510020104463808d0106021c040851900b222e424c8501034e1ddc0e886e90352045c07140d781d2010406b8083010e1fec07b886f1176043462d81150dc241b428188af003e0d7c422411581d203dc3fd8083010201040d48117021a316c4658017111d043645d88eb0106021c0408d850eee1ba46c987e3066202a207bc8d911d61a1404680d710ea0d6c4308351067e224a074c7fb01ae01044758083010e020407488c710fa362c0ec86e1034e41b424b849909fe22a445c851f221d03a60208083010e03a46c586e120da36b44604041808223c2077c33911d503a606b88748083035c020886106b621d2020c89301ae21d44758517011a0d4471780410946234445885290c9203ba020c04101d2147c4758517011a0d4471780ee81d323ac28b808d06a238bc074804101df1fec46881d91b161b8437486e720621e2c39b868306da1592020c6470c96238c475807f1096010446c40e98a2e23ac04683511c5e23442948e7b1161038e28c91d707b61eb41fe854f0af2141c0c440d7866a23aa046d1730fc10166001809700b236640ab407184c6104a02cc05917320d0c61e405997320ebc61e401f8936195c0868137003e38cc02c805f00e2189c09282d080e300a40868137003e38cc02c839f00be195c24d8639041a13f48548153042a083c05e85f1028101666718dcd0cde016c4668059093604f48544029864238cc31c849b0cae043409b801f00520c9c03884fd0b9e2334106903304c207cc263825d04c6059c29a8fb51d463ec422b8faa80e308a408a81f304c2098c3618071062a11a2038c2610d7900a600f8223021a02340388029024501c604680710a3a04347198253212a038c853408d803e189c32b824b04c616ea00fce33003e2e64038c137187901661148234803f0c8407b801f064e15dc2988c44803f023400f85a1021a03dc85383270612126c31c80e90cde147470d81f30a62067c234805900a6090c243846b01ae3edc7dc8e9d1f323e7c200807081d3126c07b84be811b03dc09b80030936023433784c30a4e0cdc050408d8006218c00f810d119a16b424d8137064e03dc0468253028a04a2046c65702a60c7200fc137064e177400f849b01ee2e0a00fc003021a03dc8538137064e195c24d863902ea130c01385310cde306446682e5011a052400f857522d20ddc07780e9032a3c348338469046105d607b8137064e04340cc816702e9066632b8639092223320bac003093619bc35e84c300a603ba0a4c137021a195c31c88cd0922043446681370cae000c24d863903a603bc00f808c81ef03dc2b94123893618e41b7812281ef03dc09b83271bc604f4094851d06e904f60a980e2826f002419380030936089409b83bb083a04f46cc84c300aa08aa09ec3270cea14741448c44826f000c1128863021a0024466858706de0c1a092c22906de04c2046c58f09b60074046410d8c5e0494711810c825314c465b410d85d20bbc17882f3024a30f428e91c7021a0e140988576824b049417882f30252022401a83a30c5614f461e412985d2045417882f3025230f417882ef00060c6a094c49b1732147484a8200824b0bc4177800309690436001849b0136051402d834081df0134077807c81ef08a4079c13509760bf2073c653003a04f46928264813f131c0d885290589013e262804f052901ae28382b31dc212fa018c49b232e136408684a70062006c6e682d10b22051a034c1e11501015e04f867706a607cc33e80570f5a127c250806908ee02c4023406986a607cc33b867d0ada079405d804680af01a404f8353049206040f9800302c2015c2b680e70cee19c433e806b01ee35641a881990cee19f4338806b00b60a54112835303ca04dc18080f706a20a4c0018639225203cc103832709b615ac13182ac81e7098c02d813101f606bc12585b881cf04a416640578cee19f4338806b013e016c14a8353030201a407b8d5900ae07cc82682cd0cee19f4338806b01ee35648268225219d01a604f867706a607cc1a8806911a60dfc33b835100d2098c3868962813f19dc3388353049206040f983510cfa01ac092809f11e607542a081a502ea0a8c6ed828b005e0e5a04fc14901ce027c33b867106a609240f983510cfa01ac23b829501e600742d2414981ce19dc338835303e619f4035856d052a0f6c0f28375059a219a073c35303e6039c2b681490cee19f41a981e510ce0b5e1da899c855b188c31287ad026203ec1568327000d0ab623e8505035f059c254808f18ea0ab20a4c3af025230f2073c3530cee) (ReplayFast.packedGroup 6 0xfe00b85a1008e033431b8639002200fc0388e3719da37dc1f28e09077a10ec68f828704b2373a038c011019a18dc31c806519ba0ac41f08ce1077a10c421d8ce51986115402180d50a6606cc0e08cd10e2233c2032c3ef002100fe66a83ef1b6d00b60db8de680430fbc22d813c802f005c31b8c3c802f011c06686370cf618d401682a9087601c430a801706f2011c066861b07ba0244269802104b200fc06d80651c0102460668cf51bfa36ec71f8e4701b600f415881c108be04f2038c0110bba0932033c443146d01960668ded1b5601946e04059819a036c0688d10808b0334137403f87ba0de402386150c6a186c202803f09a601b435290af00b2011404782bd1b9d016671d8e111c860e0442d402d8c6e29aa010c3790c6a33b40cf8cf8802f19e431b86350c72118c00b80b1017602f405f802d0a6223b200bc047019a01c401f80171c1e33d46fe8dbb01b60084388856d07ba01b435386b30dea28dc69184271c420e0c1cc86790cf619cc31d8e37095e034c025c16f00cd008606680171bfa33d402380db00e2383c01f8da100961ab438b8020809701b40bc81568043033429b8dfc802f011c038803f0c6e18d42ee83dd00b2005c010847f0096036c03686a50d4e1ab4354873b0d661c5c04885371b05024606d8463146e0ac429b8d911a0a10d46ca8211113e165426384f70a1d012e31a80cd0c6e177423f804719a2335406f8c35056206cc0488cc3086a339422a81228043011c01f86370c6a17741ee801701b2012c051802119c2334466a838104b2335c0fe85370e26449409281631e7603ec1848cc902ca331a010c0cd0cf619cc1be86370042360c1b98bb6804318dc31a85dd07ba036c03686a52172033433d867306fa04dc12c8d8700423cec1848d4b02ca28ea09bc6370c6a17741ee80db00da1aac37880db0c6e18d431c81b306e6078c5e2855709da133206ccced029a366a025c0d91b6e33b40258d9a81b3033433d867306fa00fc31c813701b2338466884af186a2f1209bc0cd0cf619cc1be86391b5e04dc6c140d981b60124263814d1b22132c1c08d4b04b2073406c8d86829b036c3d1806c826f12bc1b98bc481b3008409b830901f6057a051cd2d1a563314025c2b106e60e2a00bc0cd0cf619cc1be83dd008e37b466e8df71b1a36ac1c080d902f206cc35290af217209646e081fd02c63cec3ae80170612354c1e88a3b0092059469b403f807e33840258cd480b315b40a68059066609c2048c6390c6a18dc2ee83dd019a19ec0488a3705521ad4354842b09be33b2038c6370c6a01c420285dc80e3011c0668cf51bfa36ec06d803d000a1c440a6856d07ba0c34036843b0d4e0ad4691400599ea00f40668dfd056219e431b867b0ce618e46d081b300e211547108ac7071210c4691833b000a034a038ccf5019a37f406d81990279011e131824b0c6a185430c85bb008e32f41bc805f955a2f32023c07104961854131861900be16ec0d18395019a18dc31c803b06f2388467a8dfd1baa391c0518455070e036c2d483670d1a0f742778047077a1e7c21d823f1a4612c40ce876e80e301c41318011049a05ec008819587f606520bdc263002233840bd8e08834718dc31c838908620f120cfc08f008906661f78e36832b0fdc676417b88020fe470741579c120fec71b403f807e00f46d741559a460fc4661414f85821352066c269019a18dc31a8cb7011e00ec71b40cd819a186430a826904a216ea066c2690c6e18d40bd831f02f6033431a8379008a391a066c63502f6055c31b86150c3a19ec30d816708ce03341338a3b1e660624139814f09ae37645a940cd832a0b5416c81570c2a18740cc80cd02aa46e20ccc6370c6a059c1338f32832b18dc31a817b14d9062631b863514d905fe31c863b026905ee01d83791c8e18dc658863708e9055e31b88da822b13cc008c011066a0452008c011184a2c441af8bae80230c2400885b0822b308c0ab8a490b6230645f88009022a03f20bac205052239ca0abca491832308c114888718222fc44f881570b4e2fea0abd05b0151054e054826b14250546130826d0b3100d62778034829308a4512402d8a3600b423f846c81cf404c80f84f91f29033e53484ed14b5027e26481de80c7027c0d885251411011e00184588013146c004830280070c54001808f0cc1000e001801f062a1d8c5378003014e000c00f83150ec6295201ac4f118b5000e0a4829b0c820c543308763000631a42778c2101c632d2001c3150cc21d8c00183250585000e8c1831502ae1d8c0a98149008e26840018863053618f40a88ec300c61edc2a280cf006a091407340cf819e14c2023c157062a1d8c0a482f9035623840234157801605220a9c3150cc21d8c192836082930c543b18a748283186431b8368802f005c43c413d802e457a09bc01721c9049600b86928247005c844411586120042044c089034504466298a0d021b047c0bf40f7991a283c82d8c5481d328bc4d68e73023e045c52b800f0a61038e112825e81af038c046c08d14ca00ec06b8c0f1192325c31b80e918ae14c41d58a11044214e408f905b09c639cc648898f18ee2cac067815102f503be08f82ff02224452074cc971866035c60788c9075e088429787b081af035c071cca10672263a06bca6501ae08a45698a1120ae))) (q (q (ReplayFast.packedGroup 6 0x1ec022840b216200fc0168005008a102c00b90b100f600e2022c00504da00b42068005005a102400b90b1004219e430a867b0ce618d431c861b00f6011401fc4c709b201240998d4501a6266c01f4045800a00b403d8409002e42c401cc0210c6a18e4173825700bd00b60108017000a185431a861b007200b402280af02d642c426c8257011e017c65e4045802e001431b86190c2a18d40168047008a059a023c01103b6008201cc017000a186430a802d0072011612b85b6804300840668df7002e38ec2ff8e36807f168c65e402d802e001430a8635005900e600b80cd0c6e18d40b38e471bfa1804716402d84b60502010c26d0009005e31a8021135200b400286790cf619cc008803902e209b400b8d3f07da034a00bc0211e2a00e400280cd04ae05ac01f8011002e366c6fb8d5d0232373a01cc0210072001201fc021000a05cc01cc261009a033433d82a90311008601f8039000a008413081730c6e18e431d80450096247c69f4045819a19ec1548637122d00fe002802104c205cc076801100fa013400d826d04ae00fc30b85c9019a348c6fe8dbb1baa11c46b0403f800a033430a861d06120c540d0831c807300e4002802102e618dc30a86390c36134c14f40398bbe147c01c803b0f6900e6066867b000a008413080ed038e044c150863714dd008631c85df0c76008428f8039008a1ed4503802d007d011601f8005019a0c5403d8082807f00442e48039002200fc002826d1c6d00fe2748048807300e400880050cf219ec339803f04da172406940398042147c31c85df000a19e433d8673007e34fc01c803b01a61ed4205857f06c100e601f80470009008601c86150c36008401f84d3008a00fc31c80050c6e18ec48f804782d635c2022c0050c6a18e40558d3e807f001431c863b02e204d2010c0390c72001433c86370c2a18ec30d8011006a008471a8e27007e15647048c5b0152014c21083c315d600cc2698d3f0116047c031403f8c7200d431b863b1c4e15641f981528043008400240398cf219cc2bc402d80f60012010c0f1057d005e2708048800b0084023802d02d205bc192803f002e001431b86390c7600e41e3835f00d22c6201cc0cd050234c43e38d268043011c016816f0666001431a86390c762f140228d3b1c4e00845fc402d805a181c00b8039000a0164066803f050201cc3568717005a1b2c6e540598072033400b8059000a00fc14080730d4e1a740168067007a086c0fe86071b95019e1b98d8280b3001401682630c0a181c7164047800a01140bf80951a750116303802c807f00b4002860719d100e6002803919d20f9c6764039800a0fac1f78e26805b00b400280cd19ba005c6e086390c7604d4066828102ca1f1c6a9402d819a18dc31c863b1a6e247c0668d37007200b456f4039864a033469b86370c7218ec1e38b1906660d7c5e2402d9bee00862718048802f033400280170c6e18d401082591c5a092c33d803905421bf4192823a804309641258021002e18dc31a802d0dfa0c9418b823b019a00141408dfd1b76358401e82b1037a180472387cd022a38841ee844d027900b612c80cd002e19ec12582a1005a00e631b8635007d00b60668dfd0c020de4723402184b233d4066802119b9005e01c801704b20334002802d008a00e42d0867b1c5a13cc02c824b008d00b60028067047a011401c86370c7609642798059045a36ec2f6802c80cf00e400b405989e610440084047855236ec563803d027e38840378d66808b00e400280cd1bfa37cc66e83eb0ba6004201cc0cd007200143018df2807316840108609000a17041f88011082203341408039007a45d46a886a71c2a1acc563830e8073092c6da4021800a18246744005800a17040388413008e00e402280211c310116066867b158e10c4051402180e20f7401c8ced019a37dc0238db7007a04fc35290af004200141c383d9021e16840368e3a807300e400285c10caa01c201cc0b103d2019c0488047000a00840228059017602fc6848039017902fe0f48045007a02f631b863507b216841238325029502ee02380050042011403883dd019a36ac01e820b1aa2132c2d08d53062e091a058c0670122011c0028071004201141ee817d0b82033431b86350c7211fc21d81e700b206b40588dab007a082c263814e816301640588d0908aa00e4158813c816300f409f86a50e76206a033c09100e20f7402380cd016210c421d8db11bde019c68b40b1800a01c42e08655008e033433d80a3855214c40c44091808e02446728ac70862028a048c00500e2170432a8091008e028e066867b055218dc31c82770c6a18ec575853107823312048c38708aa011c66a80cd19ba10ec6618a3702ba1ac2038c0050b8200440388195012210ec0aa83930609024667084011c1101c600285c10c6e004431c83bd051901b61658464808b18d431b80cd0cf60b1c150803f807629b2010c0050b82011c022401784b233d2002c017008e00fc00285d31b75001601f8017000a174c67a4005807a005c01f807107ba168406686190c2a02442028dfd0b7642c406d82b1000a0b2c036802101ea1a9471f90af01c221ac7104091802e42cc01f402183820082038c3dd0b42033471b8ced1bee101401e80db1c1201b41c086a5215e42e41ea845d1c7616bc6e781fd0eb9) (ReplayFast.packedGroup 6 0x2260638339018e0cd42e086d70ca200b44a889a706be24ca043c56d01ea030c039401187be0042041c3e9002102061f5801080ff0fc4008407187c60042037c473002101b6275801080cf13dc2aa406189ee154202dc4f7085900262888008809f14fc004404b83220022023c515001101063348008807b1184043403b8aa6422c2a84039813e168c2674029881a01ba00bc017007600a401e835f0071005e19280168007000c529403d80062faa01dc003167500e60018cc080530ccc00bc0031351001665b8003802e000c1018530800729ac2988003044a005c0078011007200a404081cf0446087418a83090a3a08a4125825d04c60984002877b10da022413d4005802e00e418a8003044a003c00880290102073c13082631dce38e401d828300ae0012001c04f002e000c01c803d008e0c940204047802e00e4184800f00221c341d9825904d20d2c15c83ce8083005c28e8003008201c40238039062a003c01d807d01da15fc1ce8066807b000c00b8039062a003c0088081007a114c1368f2c807b08a400b80410a3a0a540018071004a011c01c800f0076016c19b819300d9000e0208017008e00e400187a50e9e0c54184800f00520044237804b072a0ff404081cf080601847968f1d04b209a401e8f211e4a07f45ad827880c3005c007801100720c54020802900960e5423780030f4a1d3c0238081039e0e4c201404f802e00e40078029011d012e00b804b0071010600b8071008e00e400780290022147401d8229003a01841db809b0566073c0278449088e13140fd828d0082015c2c08259073a040c4404071802e00e404182430f0e01fc1db83a303ee08a4038886d0a0901c600b8039001e00a43c3807f076e0e8c0fb8083048602040388677008e14740a3847b094209a415483fd0a0a004401d8d3302b207141ab857d073901c600b803900fe0edc33b8071001e022a041c01700fe0edc33b8071008e00e4007808301170c9403e40838102005c007803900520c540088659039e1774008870d1dce0ff41c98f2c8103005c192803880ff005c01c851d0452378c2628375064a042203cc49d0011011e101801680770c8400b80390a61005e0238977002e01e4071803b0022011c2d8842f121501e64ce8047802e011c199829901f9011e1928046802f16c400b80cf00fd005e52d801714a2246403c801109de01fc2d8401794b2020c00b8080810716c408f89ae802f293c32c84df133a13bc00881ed002e0722040ce870b61011e071804680db000c3d38767073a020400f824101d6158c0364081873a002417089a11bba01b203fc03b0ab501ee1468010804f009c00440758a160022039c1d5001101c604c853080df066c008406d97b208cc653406784da3efa031c319081e004202fc24f0021016e104857e800b00146864059800a0b7202ac005020d01060028432807f00140df4025800a365a010c0050cfd003e114800f06720162007c229001e017c5cc8025007e0b3c6f28021048200241d4851d01d6197c3cf870500c5003e01083a90a3a12f4113800e807f26a4010c04100be00941d4800f025600fc03a84190042147425e8493022e37940048b99040603ac27d87750e3a3ff2020c00f025a00fc1018a26807f14741d491c7056e08840078117025a009402f8b99196e023c01f8e5d015100866f283a90082003c0108df9016602b417a84a100b60302020c05f075214748e380670082015423e82b705ea29b202ac22900a9016e097851d238e049c17a809c80ab14740208067075201b4007829500b601547338a6c80db14741d491c7056e0bd453940419bca2e642a5822900820ea41a140418a3a09542ec80410395019e002851d00be019c86a80fc80cf017c5cc81870a3a0ea48e38de500121a24047803b0cb61e7c382806701d6018c15b806985ea29aa033cde507a608a4227851d0752471c1538f7700aa07e40ee807e80c709044c88d2108de110420c902512fd017e192822900b30ea428e805900360a5202cc229001e14741d4813100aa0cac80b84468097147411483250529011e11280468073080c01c40498e1a0042023c039046e011c07e833312ed011e01d801109de03f411480a90a72271c73983331091011628b8008807300e407e403f966e2cb41478b1e80730ccc4ce402d8b8a0042004c98b005a0ce40048a62805b002401680390d0a327201cc009007232540048015186100e619c898a806b146c1524009992600d4507800918aa0c542d8802d20ae03bc2778219002214c404081970c5a18842c38781011d00260048039149a0f4c489400994be00fc4c488bf185e0aec178800917a201145c0835b0119011613f82ba807f002400b8b26806b002407e402d81ae00b4004835f17a500b6594802d064e3272016cc8d0452298405480d7051e31cc00f80f680130c8419a8c9d045202a4298803f006a00b400480f6807f00d4016803986b214c201ac229007200d45128a2f135a295c16f810d122629342e481ed002100d601f80110b92052401a8a2f135a14ac52b403f807603a40a44039805a08a401d8a2f02ea2892016cb2714be00ec1a98229159e0b7c06b81111ce6045c298851d1b8e31c41478c890d0e40dc3d640218286003a00bc30901f9001630d86390c6a19cc33d86150cf2001400b8021005a)) (q (ReplayFast.packedGroup 6 0x26003800300120d441698553001600841d68079122d008601684890091002e0038005005a003c0808079001600ea004c0470026001c3358020800b00cc00684bd097e00240024033805a004c050402d80f2003404480070026009448b40298396016a011c00d0026102c2039195013d00768eb80138026003c1d68c3c803302f407c40138cea026c03c8013009a0204009826104ce19dc03c804d0552006412b8003011e018404e809b005211e402980b701720b4c00e81390be200b401c8033004646ec14281fe806719dc33a80b3088a06140e14023813a01e40098479003a00640298139045219d40dc4013811e01e404e809b0092121c17b80c0801301e404b8009001a12fc311808d014500260b78033080e03b4011800900e6071c0094033800a003c1cf83ad011a43ac0b7800f0082026431280a701ea000c114803306f205bc0118161015616cc12381bb0071010605180c2800b00141da816d045205bc05d841b00120124020804f00a90016019816d000a0124027822900ba05bc02b804100b1015e002816f0013000c04b809101610016031816d097205bc00680f5086200140538023001200fc3b6809d0042015c48b4063845212e40b7800d037100ce03a8032805b00b4891403380f200b404f809b012d00be00684be8057026c2bc401d80560074078803300520214268402b803a08a4015802f011500e605480bf00723fa2015c02b0112432a022c06f094900ae0158af101720074078800d006603940908444805f01dc2d9402b803a03c41368028803b00740348006803b022403d801d045200bc01583bf0092121c00b8079026100ae031802b005e0112031c07b15e220440018049086202d405c8063001a019c2a9801f000a00bc43f803f807e01940734007811e01e4003406789060292031c0f50172018c0018229016a031405881eb00ce16cc04540c580f2025a031c0f501da02144088062810f00b404f40858112087c043404581120212005c00b0089030e00591588183002c1e440bf801606d205ec00b073902ee00581808047002c06140178046005a058c313002d02b6005818a8157002c12440a980160e42003c00b000d029e005838c814b206400b40a38dae005a050d12d002d027e3338016813b199400b409b8d0a005a04cc651002d00b632680168027002c0f74001802e0ce404e8f5301323d74009825704c23d347a481fd013601340008043005a0c8a04dc09d01363d4a04cc0171eb6176c13680651cdd010e0218b5a8027005c73780130bb6026204ec26904ce004a04dc0170bb618147ae4013882a004a00ac01512d502660328f5a812f002c0f940958016254a03fc0c90172032c231807e8127170400280488123002c0c081c700cd023e193801680e31254038818f114902362ed80168113175c00b408784720312040c0af01e20dea03fc22f003d01161a880dc80130114004406b802e0cd406e4061801a056c8b184be801b147428c8061001a016c527400d802e01ac030851d00fe01240068a4e80ff005c33a806b0cce1474310815100c2293a035c0170bae01aa03cc339002d01d62e8801680d715c4030c0170a3a0ce403085d712d1018600b83390a3a19d43338621084a25a202dc017001a121a027c663002d00c600b83350a321a14018835106aa015c40c85790a3e01ac027805b00c213146fc8117092602a44a280930845018616b804e80b701e40048de105d64772027c01700620d5428c868500ae15e4025c06b009e012a018c0170d0a146419a80311bf2018c03c90370af6013a018c0170a321a141148031054a36641d3804100b60282018c017066a08a401886d700c21744193817680c3005c36b86850a320cd404b80550116013c0c0841b05920474033404f802e1a1440c8867009d00c600b86850a32188c30f80970371007e03c8074802739bc03f8f5c8007005c19c801f1b8e19d48bd80130c9e000c018401f8672193c13a8003864e000c05380608007007c001406184520c9c030851d025101866e38ce31c6603ca027c579065e019a025c07900e600246fc804f226500fe77584511d2500ee01d8fb900fe3a7201dc08101063a8a005c335002d00162e08087000a193436b808f0016003c61e400b8096118c00585c1000a021c32686d702fa199c080848705d619d42a98061074600ec24d8013007e04ea025c5c1000a021c32686d700960cd40fa404b8096001404483390009022619a85c1000a021c32686d70739012e002910f00960014046807303060222046c339015d0226044807f1d1613e474d404b8b820014043864d0dae121c080800b009621fc01781050215022603f8ea08097170400280870c9a1b5c08081d705d646d403a403f809600fa005c5c1000a021c32686d707620edc2434005800a0ed4043800b000501d60238074810f0224043808f011a059a047c3af06590226044808f001e0ebc1938b14811f0224043802d090e0ed41938b328113021c0448487076a00b419a808e81130ebc044408b80f2011c25f4089866a003c5db800f06be3102043c089075e022c043800f068d021e04685c10046045c19a808f014a170419a86850bf640c4048835f1cfe2f2c28f852d0672021c444409186722682047cbdf06be32d2045c089075e022c193808d801e04a2045c00f1629) (q (ReplayFast.packedGroup 4 0x25ac09a809710be02b47a3829d06ba01b2001c08f01810006009802d010e00240028001003a00cc6fc8079015e000c0038229006200d45354009800a00040018079000e08a428c804b0055001e0028001003a00b40198079090a14641d680170566004c1978007045204c40c68a6a800300cc004800102e200ba000c0010016002400782670019003e019836b01e202bc2b78488801b00240058261009a001c009800d00d6148c012400d8012002c130804d000a003c0088f991f4e3c5c12b800c8023002c041400f8012002c130804d000200140168fb91f563e7478d80111f6211e412b80b71f46046c2f98fc2801b3e7c15781fd008634ba000c00b00120014019802d000e0cf425680b9019201e4028807d08f24754026859f003600dc0a2802710fe01c4243804500be00047c880ff1f71002e0068033097e0024016826702e2008c1d6800506f20062004c079000608a40048033001a0acc25f85ab1dc200340058009006600b425e8049012600a401f400b805a10540058013005a027c31283ad000e4414535400b8066003425f800f00120414284887e801300b4004801f0016104c1cf803d0829002e004801f008e00cc0058021097a00a6218805b21ad0086019802d098600a4175400b805a0122004c02d001201fc024802d0829) (ReplayFast.packedGroup 1 0x404780790181000604480791232000c000809b0029000648c8003012a08a40008977132a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30956 : (runProg 6 (evenMask 217) (s30956,get4 s30956 0) p30956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h35 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s30956 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4119 u78 78) u127 127),(R Z7729 u108 108),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5017 u53 53) u78 78) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z5672,Z1838,Z1838⟩,⟨(R u56 Z2888 56),Z6530,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4486,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R Z5321 u50 50),Z1060,Z1060⟩,⟨Z2069,(R Z5805 u50 50),Z2069,Z2069⟩,⟨(R u31 Z3231 31),Z6758,(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4739 u12 12) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),Z6036,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,Z6896,Z3505,Z3505⟩⟩,⟨⟨Z609,(R Z4871 u12 12),Z609,Z609⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5560 u50 50),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2507,Z6292,Z2507,Z2507⟩,⟨Z3758,Z7299,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4282,(R Z7850 u108 108),(R u65 Z24 65)⟩,⟨Z897,(R (R (R Z5052 u53 53) u78 78) u117 117),Z897,Z897⟩,⟨Z1898,(R Z5701 u127 127),Z1898,Z1898⟩,⟨(R u121 Z2955 121),Z6666,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R (R Z4574 u53 53) u117 117),Z296,Z296⟩,⟨(R Z1124 u118 118),(R Z5346 u50 50),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2119 121),(R Z5837 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z6790,Z3337,Z3337⟩⟩,⟨⟨(R Z462 u12 12),(R Z4794 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5477 u53 53) u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2402,Z6092,Z2402,Z2402⟩,⟨Z3570,(R Z6967 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z657,(R (R (R Z4893 u12 12) u50 50) u127 127),Z657,Z657⟩,⟨Z1741,(R Z5586 u127 127),Z1741,Z1741⟩,⟨Z2613,Z6342,Z2613,Z2613⟩,⟨Z3860,(R Z7419 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4338,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R (R Z5234 u22 22) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1971 u118 118),(R (R (R Z5742 u38 38) u50 50) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3020 57),Z6704,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4635 u53 53) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R (R Z5378 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u108 108),(R (R (R Z5871 u53 53) u117 117) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3385,Z6831,Z3385,Z3385⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4818 u12 12),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5509,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2431,Z6162,Z2431,Z2431⟩,⟨Z3635,Z7074,Z3635,Z3635⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4953 u78 78),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1761,Z5610,Z1761,Z1761⟩,⟨Z2666,Z6406,Z2666,Z2666⟩,⟨Z3939,(R Z7485 u108 108),Z3939,Z3939⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4407 u53 53) u117 117),Z87,Z87⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2007 71),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6732,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4692 u50 50) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R (R Z5407 u50 50) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z5998,Z2244,Z2244⟩,⟨Z3451,Z6875,Z3451,Z3451⟩⟩,⟨⟨Z573,(R Z4844 u12 12),Z573,Z573⟩,⟨(R u31 Z1562 31),(R Z5531 u127 127),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6226,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3707,(R Z7168 u108 108),Z3707,Z3707⟩⟩,⟨⟨Z782,(R Z4984 u78 78),Z782,Z782⟩,⟨(R u35 Z1820 35),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u56 Z2830 56),Z6476,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R Z4022 u12 12),(R Z7623 u108 108),(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4214 u22 22),(R Z7812 u108 108),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z5028 u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,Z5678,Z1860,Z1860⟩,⟨(R u56 Z2897 56),(R Z6614 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5329 u38 38),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2078,(R Z5817 u50 50),Z2078,Z2078⟩,⟨(R (R Z3315 u120 120) u127 127),Z6762,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4746 u12 12) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨Z2336,Z6046,Z2336,Z2336⟩,⟨Z3521,Z6900,Z3521,Z3521⟩⟩,⟨⟨Z621,(R (R Z4877 u12 12) u50 50),Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5565 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6300,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R Z7328 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4294,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R (R (R Z5204 u22 22) u53 53) u117 117),Z908,Z908⟩,⟨(R Z1920 u117 117),(R (R (R Z5713 u38 38) u53 53) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),(R Z6676 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4587 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u118 118),(R Z5351 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2126 121),(R (R Z5843 u53 53) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z6801,Z3353,Z3353⟩⟩,⟨⟨Z480,(R Z4799 u12 12),Z480,Z480⟩,⟨(R u92 Z1430 92),(R (R Z5484 u53 53) u117 117),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2407,Z6104,Z2407,Z2407⟩,⟨Z3608,(R Z7027 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4899 u12 12) u53 53) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1749,Z5590,Z1749,Z1749⟩,⟨(R u35 Z2632 35),Z6356,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3864,(R Z7440 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4354 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1976 u118 118),Z5754,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3030 57),Z6712,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4648 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R Z5386 u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u35 Z2194 35),Z5962,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3415,Z6837,Z3415,Z3415⟩⟩,⟨⟨Z522,(R (R Z4825 u12 12) u127 127),Z522,Z522⟩,⟨Z1498,Z5513,Z1498,Z1498⟩,⟨Z2440,Z6172,Z2440,Z2440⟩,⟨Z3647,Z7090,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4965 u78 78) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u35 Z1770 35),(R Z5616 u127 127),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u56 Z2683 56),Z6428,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R (R Z3983 u12 12) u22 22),(R Z7518 u108 108),(R (R Z3983 u12 12) u22 22),(R (R Z3983 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨Z141,(R Z4426 u38 38),Z141,Z141⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u71 Z2019 71),(R Z5782 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6737,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4714 u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z5418,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2250,Z6010,Z2250,Z2250⟩,⟨Z3458,(R Z6880 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u92 Z578 92),(R (R (R Z4853 u12 12) u38 38) u50 50),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u31 Z1574 31),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2482,Z6238,Z2482,Z2482⟩,⟨Z3715,(R Z7198 u108 108),Z3715,Z3715⟩⟩,⟨⟨Z794,(R Z4992 u78 78),Z794,Z794⟩,⟨(R u35 Z1824 35),(R Z5646 u127 127),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R Z2851 u53 53),Z6488,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨(R (R (R Z4036 u12 12) u53 53) u117 117),Z7630,(R (R (R Z4036 u12 12) u53 53) u117 117),(R (R (R Z4036 u12 12) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z7837 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5035 u78 78) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u99 99),(R (R Z5689 u53 53) u117 117),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u57 Z2947 57),Z6626,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R (R Z4530 u38 38) u50 50),Z247,Z247⟩,⟨Z1105,(R Z5334 u50 50),Z1105,Z1105⟩,⟨(R Z2082 u120 120),(R Z5822 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3320,(R Z6775 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4771 u12 12) u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u31 Z1360 31),(R (R Z5450 u53 53) u117 117),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨Z2346,Z6058,Z2346,Z2346⟩,⟨Z3546,(R Z6928 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z644,(R (R Z4883 u12 12) u50 50),Z644,Z644⟩,⟨(R u65 Z1704 65),(R Z5571 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,Z6318,Z2589,Z2589⟩,⟨Z3828,Z7390,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z5216 u22 22) u50 50),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1951,(R Z5730 u38 38),Z1951,Z1951⟩,⟨(R u121 Z2963 121),Z6686,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4607 u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5357 u50 50),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5853 u50 50) u53 53) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,Z6806,Z3372,Z3372⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4807 u12 12) u50 50),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 Z1436 92),Z5492,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2417,Z6118,Z2417,Z2417⟩,⟨Z3613,(R Z7049 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4933 u22 22) u53 53) u78 78) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1753,(R Z5597 u127 127),Z1753,Z1753⟩,⟨Z2652,Z6378,Z2652,Z2652⟩,⟨Z3880,Z7466,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4366 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1986 7),(R Z5760 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z6716,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4659 u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1202 56),(R (R Z5393 u53 53) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2212,Z5970,Z2212,Z2212⟩,⟨Z3427,(R Z6859 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z529,(R Z4833 u12 12),Z529,Z529⟩,⟨(R u126 Z1535 126),(R (R Z5517 u53 53) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2451 u127 127),Z6188,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3661,(R Z7114 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z758,(R Z4969 u78 78),Z758,Z758⟩,⟨(R u35 Z1782 35),(R Z5626 u50 50),(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u84 Z2701 84),(R Z6436 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨(R Z3994 u12 12),(R Z7561 u108 108),(R Z3994 u12 12),(R Z3994 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z4444,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1023,(R (R (R Z5303 u22 22) u53 53) u117 117),Z1023,Z1023⟩,⟨(R u56 Z2036 56),(R Z5790 u50 50),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3199 126),(R Z6744 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4719 u53 53) u117 117) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),Z5423,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z6018,Z2259,Z2259⟩,⟨Z3472,Z6885,Z3472,Z3472⟩⟩,⟨⟨(R u92 Z586 92),(R Z4861 u12 12),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1606,(R Z5545 u50 50),Z1606,Z1606⟩,⟨Z2495,Z6248,Z2495,Z2495⟩,⟨Z3733,(R Z7244 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4998 u53 53) u78 78) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u35 Z1828 35),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6512,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4048 u12 12) u127 127),(R Z7663 u108 108),(R (R Z4048 u12 12) u127 127),(R (R Z4048 u12 12) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4258,(R Z7844 u108 108),(R u65 Z20 65)⟩,⟨Z864,(R (R (R (R Z5043 u50 50) u53 53) u78 78) u117 117),Z864,Z864⟩,⟨Z1871,(R (R (R Z5694 u50 50) u53 53) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R Z6658 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z289,(R (R Z4550 u38 38) u127 127),Z289,Z289⟩,⟨Z1113,(R Z5341 u38 38),Z1113,Z1113⟩,⟨(R u57 Z2095 57),(R (R Z5828 u53 53) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z6785,Z3325,Z3325⟩⟩,⟨⟨Z447,(R (R (R (R Z4780 u12 12) u22 22) u53 53) u117 117),Z447,Z447⟩,⟨(R u92 Z1376 92),(R Z5467 u50 50),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u126 Z2386 126),Z6080,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3563,(R Z6942 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4888 u12 12) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1734 u38 38),(R (R Z5577 u53 53) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2608 u118 118),Z6332,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3835,Z7406,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z943 u3 3),(R Z5223 u22 22),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1961,(R Z5736 u38 38),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6696 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4619 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R (R Z5367 u38 38) u50 50),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),Z2171,Z2171⟩,⟨Z3378,(R Z6814 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z491 u78 78),(R Z4813 u12 12),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5502 u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2426,Z6128,Z2426,Z2426⟩,⟨Z3619,(R Z7064 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4939 u78 78),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1757,(R (R (R Z5604 u38 38) u53 53) u117 117),Z1757,Z1757⟩,⟨(R Z2662 u99 99),Z6392,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3886,Z7481,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4386,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5271 u22 22) u50 50),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u7 Z1993 7),(R Z5768 u50 50),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z6726,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),Z5401,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5980,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3443,Z6869,Z3443,Z3443⟩⟩,⟨⟨Z541,(R Z4839 u12 12),Z541,Z541⟩,⟨(R u31 Z1556 31),Z5523,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2459,Z6212,Z2459,Z2459⟩,⟨Z3670,(R Z7159 u108 108),Z3670,Z3670⟩⟩,⟨⟨Z774,(R (R Z4978 u78 78) u127 127),Z774,Z774⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5632 u50 50),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R u84 Z2708 84),Z6448,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨(R (R Z4006 u12 12) u38 38),(R Z7584 u108 108),(R (R Z4006 u12 12) u38 38),(R (R Z4006 u12 12) u38 38)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4462,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1049 u53 53),Z5314,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2057,(R Z5796 u50 50),Z2057,Z2057⟩,⟨(R u126 Z3205 126),Z6749,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z386,(R (R Z4735 u12 12) u78 78),Z386,Z386⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5429,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6026,Z2310,Z2310⟩,⟨Z3498,Z6889,Z3498,Z3498⟩⟩,⟨⟨Z602,(R Z4866 u12 12),Z602,Z602⟩,⟨(R u92 Z1644 92),Z5551,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2503 u108 108),Z6272,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3750,Z7284,Z3750,Z3750⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z5010 u38 38) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1833,(R Z5666 u50 50),Z1833,Z1833⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z6520 u108 108),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨(R Z4102 u78 78),(R Z7719 u108 108),(R Z4102 u78 78),(R Z4102 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4190 u22 22),Z7732,(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z5021 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1844,Z5673,Z1844,Z1844⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6532,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4498 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R (R Z5323 u53 53) u117 117),Z1070,Z1070⟩,⟨Z2071,(R (R Z5806 u50 50) u127 127),Z2071,Z2071⟩,⟨(R (R Z3232 u61 61) u64 64),Z6759,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4743 u12 12) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1326 92),Z5435,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2321 u61 61),Z6038,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3506,(R Z6897 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z615,(R (R (R Z4872 u12 12) u53 53) u117 117),Z615,Z615⟩,⟨(R u1 Z1666 1),Z5561,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z6294,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3759,(R Z7303 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4286,Z7852,(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R (R (R (R Z5053 u53 53) u78 78) u117 117) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1899,(R (R Z5703 u53 53) u117 117),Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z6668,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4575 u53 53) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1125 u118 118),Z5347,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2121 121),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3341,Z6791,Z3341,Z3341⟩⟩,⟨⟨Z469,(R (R (R Z4795 u12 12) u53 53) u117 117),Z469,Z469⟩,⟨(R u92 Z1426 92),(R Z5480 u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2403,Z6094,Z2403,Z2403⟩,⟨Z3591,(R Z6978 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z663,(R (R (R Z4894 u12 12) u53 53) u117 117),Z663,Z663⟩,⟨Z1743,(R Z5587 u38 38),Z1743,Z1743⟩,⟨(R u35 Z2619 35),Z6344,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3861,Z7421,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4342,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1973 u118 118),(R (R (R Z5743 u38 38) u53 53) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3021 57),Z6706,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4642,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5380,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2187,Z5954,Z2187,Z2187⟩,⟨Z3386,Z6833,Z3386,Z3386⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4819 u12 12),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1495 u95 95),(R Z5510 u38 38),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2432,Z6164,Z2432,Z2432⟩,⟨Z3642,Z7077,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z733 71),(R Z4954 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,(R Z5611 u50 50),Z1762,Z1762⟩,⟨(R u56 Z2671 56),Z6408,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3967,Z7488,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4408 u53 53) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5290 u22 22),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u71 Z2012 71),(R Z5777 u50 50),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u92 Z3106 92),Z6733,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4695 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),(R (R Z5408 u53 53) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2245,Z6000,Z2245,Z2245⟩,⟨Z3452,Z6876,Z3452,Z3452⟩⟩,⟨⟨Z574,(R (R (R Z4845 u12 12) u53 53) u117 117),Z574,Z574⟩,⟨(R u31 Z1563 31),(R Z5532 u38 38),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6232,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3708,(R Z7169 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4987 u53 53) u78 78) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u35 Z1821 35),(R Z5641 u50 50),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u56 Z2833 56),(R Z6480 u108 108),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R Z4023 u12 12),(R Z7627 u108 108),(R Z4023 u12 12),(R Z4023 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4218 u22 22),(R Z7813 u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5029 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1863,(R Z5679 u127 127),Z1863,Z1863⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6616 u108 108),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4510 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1075 u117 117),Z5330,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2079 u120 120),Z5818,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3317,Z6764,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4747 u12 12) u53 53) u78 78) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 Z1353 31),(R (R Z5439 u53 53) u117 117),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2342,Z6048,Z2342,Z2342⟩,⟨Z3522,(R Z6913 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z625,(R (R (R Z4879 u12 12) u53 53) u117 117),Z625,Z625⟩,⟨(R u65 Z1694 65),(R Z5566 u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6304,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3764,(R Z7339 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4298 u53 53) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R Z5206 u22 22),Z909,Z909⟩,⟨(R Z1921 u117 117),(R (R Z5716 u38 38) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),Z6680,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4590,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5353,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R (R Z5848 u53 53) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R Z6802 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z481,(R Z4800 u12 12),Z481,Z481⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5487 u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2412,Z6110,Z2412,Z2412⟩,⟨Z3609,(R Z7031 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z4900 u12 12) u53 53) u117 117) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1750,Z5591,Z1750,Z1750⟩,⟨(R u35 Z2633 35),Z6358,(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3866,Z7442,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4355 u53 53) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5256 u22 22),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1977,(R Z5755 u50 50),Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z6713,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4651 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5388,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u35 Z2198 35),Z5964,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3422,Z6838,Z3422,Z3422⟩⟩,⟨⟨Z523,(R Z4828 u12 12),Z523,Z523⟩,⟨(R Z1499 u95 95),Z5514,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2448 u127 127),Z6174,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3649,(R Z7091 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z746 71),(R Z4966 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u35 Z1771 35),(R (R Z5621 u53 53) u117 117),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2694,Z6430,Z2694,Z2694⟩,⟨(R Z3986 u12 12),Z7521,(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z4430,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u84 Z1015 84),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2023 71),(R (R Z5784 u53 53) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6740,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4715 u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),Z5419,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,Z6012,Z2253,Z2253⟩,⟨Z3469,Z6881,Z3469,Z3469⟩⟩,⟨⟨(R u92 Z580 92),(R (R (R (R Z4855 u12 12) u38 38) u53 53) u117 117),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u31 Z1577 31),(R Z5540 u38 38),(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨Z2488,Z6240,Z2488,Z2488⟩,⟨Z3716,Z7199,Z3716,Z3716⟩⟩,⟨⟨Z802,(R Z4993 u78 78),Z802,Z802⟩,⟨(R u35 Z1825 35),(R (R Z5648 u53 53) u117 117),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6492,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4042 u12 12),Z7631,(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4246 u22 22),(R Z7838 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z5036 u50 50) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5691,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6628,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4539 u38 38) u53 53) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1107,(R (R Z5336 u53 53) u117 117),Z1107,Z1107⟩,⟨Z2083,(R (R (R Z5824 u50 50) u53 53) u117 117),Z2083,Z2083⟩,⟨Z3321,Z6777,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4776 u12 12) u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1369 92),(R Z5453 u127 127),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u126 Z2377 126),Z6060,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3547,Z6930,Z3547,Z3547⟩⟩,⟨⟨(R Z646 u78 78),(R Z4884 u12 12),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1706 u99 99),(R (R (R Z5573 u50 50) u53 53) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2590,Z6320,Z2590,Z2590⟩,⟨Z3829,(R Z7392 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4310 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z5218 u22 22) u53 53) u117 117),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1952,(R (R Z5731 u38 38) u127 127),Z1952,Z1952⟩,⟨(R u121 Z2964 121),Z6688,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4608 u53 53) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R (R Z5359 u53 53) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5855 u50 50),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,Z6807,Z3373,Z3373⟩⟩,⟨⟨(R Z488 u78 78),(R Z4808 u12 12),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5494 u50 50),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2418,Z6120,Z2418,Z2418⟩,⟨Z3615,Z7050,Z3615,Z3615⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z4935 u22 22) u78 78),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1754,(R Z5598 u38 38),Z1754,Z1754⟩,⟨Z2657,Z6380,Z2657,Z2657⟩,⟨Z3881,(R Z7475 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4367 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R (R Z5266 u22 22) u38 38),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1987 7),(R Z5762 u50 50),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3058 121),Z6720,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5396 u127 127),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5972,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3428,Z6860,Z3428,Z3428⟩⟩,⟨⟨Z535,(R (R (R Z4834 u12 12) u53 53) u117 117),Z535,Z535⟩,⟨(R u126 Z1541 126),Z5519,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2452 u127 127),Z6190,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3663,Z7123,Z3663,Z3663⟩⟩,⟨⟨Z761,(R Z4971 u78 78),Z761,Z761⟩,⟨(R u35 (R Z1787 u3 3) 35),(R (R Z5628 u53 53) u117 117),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u84 Z2702 84),Z6440,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨(R Z3998 u12 12),(R Z7562 u108 108),(R Z3998 u12 12),(R Z3998 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z4446 u50 50),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R Z1044 u22 22),(R (R (R Z5308 u22 22) u53 53) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u56 Z2047 56),(R (R Z5792 u53 53) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3200 126),Z6745,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4720 u53 53) u117 117) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R Z5425 u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u12 12),Z6020,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3475,Z6886,Z3475,Z3475⟩⟩,⟨⟨(R u92 Z589 92),(R (R Z4862 u12 12) u50 50),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u31 Z1614 31),(R (R Z5547 u53 53) u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2500,Z6252,Z2500,Z2500⟩,⟨Z3735,(R Z7268 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R Z807 u78 78),(R Z5000 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1830,(R Z5661 u38 38),Z1830,Z1830⟩,⟨(R (R Z2876 u120 120) u127 127),Z6514,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4058 u78 78),(R Z7674 u108 108),(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4262,(R Z7845 u108 108),(R u65 Z21 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z5045 u50 50) u78 78),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1893 u38 38),(R Z5696 u50 50),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2952 121),(R Z6660 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z292,Z4554,Z292,Z292⟩,⟨Z1114,Z5342,Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R Z5831 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3326,Z6787,Z3326,Z3326⟩⟩,⟨⟨Z450,(R Z4785 u12 12),Z450,Z450⟩,⟨Z1387,(R (R Z5469 u53 53) u117 117),Z1387,Z1387⟩,⟨(R u126 Z2388 126),Z6082,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3564,Z6944,Z3564,Z3564⟩⟩,⟨⟨Z651,(R (R Z4889 u12 12) u50 50),Z651,Z651⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5580 u127 127),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2610,(R Z6334 u108 108),Z2610,Z2610⟩,⟨Z3854,(R Z7407 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4326 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R (R Z5224 u22 22) u38 38),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1963,(R (R Z5737 u38 38) u127 127),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6698 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4623,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2180,(R (R Z5862 u50 50) u127 127),Z2180,Z2180⟩,⟨Z3380,Z6816,Z3380,Z3380⟩⟩,⟨⟨(R Z492 u78 78),(R Z4814 u12 12),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u92 Z1443 92),(R (R Z5504 u53 53) u117 117),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2427,Z6150,Z2427,Z2427⟩,⟨Z3620,Z7066,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4941 u38 38) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5606 u38 38),Z1758,Z1758⟩,⟨(R Z2663 u99 99),Z6394,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨(R Z3895 u12 12),Z7482,(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4390,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R (R Z5770 u53 53) u117 117),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6727 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1232 u120 120),(R Z5403 u50 50),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5984,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3445,(R Z6870 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z543,(R Z4840 u12 12),Z543,Z543⟩,⟨(R u31 Z1557 31),Z5524,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2461,Z6216,Z2461,Z2461⟩,⟨Z3689,(R Z7163 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R Z779 u12 12),(R Z4979 u78 78),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u35 (R Z1791 u3 3) 35),Z5633,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u84 Z2712 84),Z6452,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨(R Z4010 u12 12),Z7587,(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4466 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1050,Z5317,Z1050,Z1050⟩,⟨Z2058,(R (R Z5798 u53 53) u117 117),Z2058,Z2058⟩,⟨(R u126 Z3206 126),Z6750,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R (R Z4736 u12 12) u78 78),Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5430 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6028,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,Z6890,Z3500,Z3500⟩⟩,⟨⟨Z603,(R (R Z4867 u12 12) u127 127),Z603,Z603⟩,⟨(R u92 Z1649 92),Z5557,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2504,Z6276,Z2504,Z2504⟩,⟨Z3754,(R Z7287 u108 108),Z3754,Z3754⟩⟩,⟨⟨Z811,(R (R (R Z5011 u38 38) u78 78) u127 127),Z811,Z811⟩,⟨Z1834,(R (R Z5668 u53 53) u117 117),Z1834,Z1834⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6524,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,⟨(R (R (R Z4107 u53 53) u78 78) u117 117),(R Z7723 u108 108),(R (R (R Z4107 u53 53) u78 78) u117 117),(R (R (R Z4107 u53 53) u78 78) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4194 u22 22),(R Z7808 u108 108),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R Z5022 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1856,(R Z5674 u50 50),Z1856,Z1856⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6606,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4499 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5326 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2074,(R (R Z5812 u53 53) u117 117),Z2074,Z2074⟩,⟨(R u126 Z3302 126),(R Z6760 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4744 u12 12) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1328 92),Z5436,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2332,Z6042,Z2332,Z2332⟩,⟨Z3517,Z6898,Z3517,Z3517⟩⟩,⟨⟨Z618,(R Z4874 u12 12),Z618,Z618⟩,⟨(R u1 Z1669 1),(R (R Z5562 u53 53) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2535 121),Z6296,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3760,Z7305,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4288,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R Z5200 u22 22),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1902,(R (R (R Z5704 u53 53) u117 117) u127 127),Z1902,Z1902⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4582,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),(R (R Z5348 u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2123 121),(R Z5841 u50 50),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,Z6798,Z3351,Z3351⟩⟩,⟨⟨Z470,(R Z4797 u12 12),Z470,Z470⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5481,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2404,Z6100,Z2404,Z2404⟩,⟨Z3596,(R Z6988 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4896 u12 12),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,Z5588,Z1744,Z1744⟩,⟨Z2620,Z6348,Z2620,Z2620⟩,⟨Z3862,(R Z7430 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4343,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z5245 u22 22),Z958,Z958⟩,⟨(R Z1974 u118 118),(R (R (R Z5748 u38 38) u53 53) u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3022 57),Z6708,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4646 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5381 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u108 108),Z5958,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3388,Z6834,Z3388,Z3388⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R Z4822 u12 12) u53 53) u117 117),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1496 u95 95),Z5511,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2434,Z6166,Z2434,Z2434⟩,⟨Z3644,(R Z7078 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4960 u50 50) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,(R (R Z5613 u53 53) u117 117),Z1763,Z1763⟩,⟨(R u56 Z2672 56),Z6418,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R (R Z3974 u12 12) u78 78),(R Z7497 u108 108),(R (R Z3974 u12 12) u78 78),(R (R Z3974 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4414,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1012 84),(R (R Z5291 u22 22) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2013 71),(R (R Z5778 u50 50) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u92 Z3115 92),Z6734,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4696 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R (R Z5413 u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z6006,Z2247,Z2247⟩,⟨Z3454,(R Z6878 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u92 Z575 92),(R Z4847 u12 12),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u31 Z1564 31),(R Z5535 u38 38),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6234,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3710,(R Z7184 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z790,(R Z4989 u78 78),Z790,Z790⟩,⟨(R u35 Z1822 35),(R (R Z5642 u50 50) u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u56 Z2834 56),Z6484,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨(R Z4030 u12 12),(R Z7628 u108 108),(R Z4030 u12 12),(R Z4030 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4230 u22 22) u50 50),(R Z7814 u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z5030 u50 50) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5680,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u57 Z2940 57),Z6620,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4518 u38 38),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5332,Z1103,Z1103⟩,⟨(R Z2080 u120 120),(R (R Z5819 u53 53) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3318,Z6771,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4749 u12 12) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1358 31),Z5441,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2344,Z6052,Z2344,Z2344⟩,⟨Z3524,Z6924,Z3524,Z3524⟩⟩,⟨⟨Z637,(R Z4881 u12 12),Z637,Z637⟩,⟨(R u65 Z1695 65),(R (R Z5568 u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6306,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,(R Z7349 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4299 u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R Z5208 u22 22),Z915,Z915⟩,⟨(R Z1922 u117 117),(R (R (R Z5721 u38 38) u53 53) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z6682,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4594,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5354,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R (R (R Z5849 u53 53) u117 117) u127 127),Z2136,Z2136⟩,⟨Z3357,Z6804,Z3357,Z3357⟩⟩,⟨⟨Z482,(R Z4801 u12 12),Z482,Z482⟩,⟨(R u92 Z1432 92),(R Z5488 u50 50),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2413,Z6114,Z2413,Z2413⟩,⟨Z3610,(R Z7032 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z705,(R (R Z4929 u22 22) u78 78),Z705,Z705⟩,⟨Z1751,(R Z5592 u50 50),Z1751,Z1751⟩,⟨Z2643,Z6360,Z2643,Z2643⟩,⟨Z3868,Z7443,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4356 u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R (R Z5260 u22 22) u38 38),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1981 7),(R (R Z5757 u53 53) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z6714,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4654,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1177 u95 95),Z5390,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u35 Z2204 35),Z5966,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3424,Z6857,Z3424,Z3424⟩⟩,⟨⟨Z525,(R Z4830 u12 12),Z525,Z525⟩,⟨(R u126 Z1530 126),(R Z5515 u50 50),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2449,Z6176,Z2449,Z2449⟩,⟨Z3651,Z7102,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z749 71),(R Z4967 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u35 Z1773 35),(R Z5624 u127 127),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2695,Z6432,Z2695,Z2695⟩,⟨(R Z3990 u12 12),Z7545,(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4434,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5301 u22 22) u50 50),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R Z2024 u99 99),(R (R (R Z5785 u53 53) u117 117) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3195 126),Z6742,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4716 u53 53) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),Z5421,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z6014 u108 108),Z2254,Z2254⟩,⟨Z3470,Z6883,Z3470,Z3470⟩⟩,⟨⟨Z583,(R Z4859 u12 12),Z583,Z583⟩,⟨(R u31 Z1578 31),Z5542,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨Z2489,Z6242,Z2489,Z2489⟩,⟨Z3729,(R Z7211 u108 108),Z3729,Z3729⟩⟩,⟨⟨Z803,(R Z4995 u78 78),Z803,Z803⟩,⟨(R u35 Z1826 35),(R (R (R Z5649 u53 53) u117 117) u127 127),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6502,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4046 u12 12) u127 127),Z7632,(R (R Z4046 u12 12) u127 127),(R (R Z4046 u12 12) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4250 u22 22) u127 127),(R Z7839 u108 108),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z856 65),(R (R Z5041 u78 78) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5692 u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2949 121),Z6654,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4540 u38 38) u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1108,(R Z5339 u127 127),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z5826 u50 50),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,Z6779,Z3322,Z3322⟩⟩,⟨⟨Z436,(R (R Z4777 u12 12) u22 22),Z436,Z436⟩,⟨(R u92 Z1370 92),(R (R Z5458 u38 38) u50 50),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u126 Z2380 126),Z6070,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3548,Z6938,Z3548,Z3548⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4885 u12 12) u53 53) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1712,(R Z5575 u50 50),Z1712,Z1712⟩,⟨Z2602,Z6326,Z2602,Z2602⟩,⟨Z3830,(R Z7393 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4311 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z5221 u22 22) u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1954,(R (R Z5732 u38 38) u50 50),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6690 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4614,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5361,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5856 u50 50) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,Z6810,Z3375,Z3375⟩⟩,⟨⟨(R Z489 u78 78),(R (R (R Z4809 u12 12) u53 53) u117 117),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2423,Z6124,Z2423,Z2423⟩,⟨Z3616,Z7053,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z714 7),(R Z4937 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R Z5601 u38 38),Z1755,Z1755⟩,⟨(R Z2660 u99 99),Z6382,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3883,Z7477,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4370,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1003 84),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u35 (R u7 Z1990 7) 35),(R (R Z5764 u53 53) u117 117),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u121 Z3059 121),Z6723,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4670 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1209 84),(R Z5397 u50 50),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5974,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3430,Z6861,Z3430,Z3430⟩⟩,⟨⟨Z538,(R Z4836 u12 12),Z538,Z538⟩,⟨(R u126 Z1544 126),(R Z5520 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2453 u127 127),Z6192,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3665,(R Z7124 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z772,(R (R Z4973 u50 50) u78 78),Z772,Z772⟩,⟨(R u35 (R Z1788 u3 3) 35),Z5630,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2706,Z6442,Z2706,Z2706⟩,⟨(R Z4000 u12 12),(R Z7563 u108 108),(R Z4000 u12 12),(R Z4000 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4455 u53 53) u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u56 Z2049 56),Z5794,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3202 126),Z6746,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4730 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),Z5426,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u12 12),Z6022,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3489,Z6887,Z3489,Z3489⟩⟩,⟨⟨(R Z594 u108 108),(R Z4863 u12 12),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5549,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),Z6262,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3737,(R Z7279 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5005 u38 38) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1831,Z5663,Z1831,Z1831⟩,⟨(R (R Z2877 u117 117) u127 127),Z6516,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4062 u78 78),(R Z7683 u108 108),(R Z4062 u78 78),(R Z4062 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4263,Z7848,(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5046 u50 50) u78 78) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5697 u50 50) u127 127),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2953 121),Z6662,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4562,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1116,Z5344,Z1116,Z1116⟩,⟨(R u121 Z2115 121),(R (R Z5833 u53 53) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3327,Z6788,Z3327,Z3327⟩⟩,⟨⟨Z458,(R Z4786 u12 12),Z458,Z458⟩,⟨(R Z1393 u95 95),(R Z5472 u127 127),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2391 126),Z6084,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3566,(R Z6955 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z653,(R (R (R (R Z4890 u12 12) u50 50) u53 53) u117 117),Z653,Z653⟩,⟨Z1739,(R (R Z5582 u53 53) u117 117),Z1739,Z1739⟩,⟨(R Z2611 u118 118),Z6338,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3858,Z7409,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R Z5227 u22 22),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1965,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1965,Z1965⟩,⟨Z3018,(R Z6700 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),Z4624,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R Z5372 u38 38) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u108 108),(R (R Z5864 u53 53) u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3382,Z6817,Z3382,Z3382⟩⟩,⟨⟨Z493,(R (R Z4815 u12 12) u38 38),Z493,Z493⟩,⟨Z1447,(R (R (R Z5505 u53 53) u117 117) u127 127),Z1447,Z1447⟩,⟨Z2428,Z6152,Z2428,Z2428⟩,⟨Z3632,Z7068,Z3632,Z3632⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R (R Z4948 u53 53) u78 78) u117 117),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1759,Z5608,Z1759,Z1759⟩,⟨(R Z2664 u99 99),Z6400,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨(R Z3907 u22 22),(R Z7483 u108 108),(R Z3907 u22 22),(R Z3907 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4398 u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5275 u22 22),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u35 (R u7 Z1996 7) 35),Z5772,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6729,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4686 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R (R (R Z5404 u50 50) u53 53) u117 117),Z1235,Z1235⟩,⟨(R Z2241 u99 99),Z5986,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3446,Z6872,Z3446,Z3446⟩⟩,⟨⟨Z544,(R Z4841 u12 12),Z544,Z544⟩,⟨(R u31 Z1558 31),Z5525,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2463,(R Z6218 u108 108),Z2463,Z2463⟩,⟨Z3691,Z7165,Z3691,Z3691⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4980 u38 38) u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1818,Z5636,Z1818,Z1818⟩,⟨(R Z2713 u120 120),Z6464,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4014 u12 12),(R Z7608 u108 108),(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨Z189,(R Z4467 u127 127),Z189,Z189⟩,⟨Z1051,Z5319,Z1051,Z1051⟩,⟨Z2061,Z5800,Z2061,Z2061⟩,⟨(R u126 Z3209 126),Z6753,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4737 u12 12) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5431,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6030,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z6893,Z3501,Z3501⟩⟩,⟨⟨Z605,(R Z4869 u12 12),Z605,Z605⟩,⟨(R Z1656 u95 95),(R Z5558 u127 127),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R Z2505 u108 108),Z6284,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3756,(R Z7288 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z814 1),(R Z5014 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z5670,Z1836,Z1836⟩,⟨(R u56 Z2884 56),Z6526,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R Z4114 u78 78),(R Z7727 u108 108),(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4202 u22 22),Z7810,(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R (R Z5023 u50 50) u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1857,(R (R Z5676 u53 53) u117 117),Z1857,Z1857⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6612,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4500 u53 53) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u117 117),Z5327,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2077 u120 120),(R Z5816 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3306 126),Z6761,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4745 u12 12) u50 50) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,(R Z5437 u50 50),Z1339,Z1339⟩,⟨Z2334,Z6044,Z2334,Z2334⟩,⟨Z3519,Z6899,Z3519,Z3519⟩⟩,⟨⟨Z620,(R Z4876 u12 12),Z620,Z620⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5564,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u121 Z2541 121),Z6298,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,(R Z7316 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4290 u50 50),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R (R Z5202 u22 22) u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1919,(R (R Z5711 u38 38) u50 50),Z1919,Z1919⟩,⟨(R u121 Z2958 121),(R Z6674 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4586 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u118 118),Z5350,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2125 121),(R (R Z5842 u50 50) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,Z6800,Z3352,Z3352⟩⟩,⟨⟨Z476,(R (R Z4798 u12 12) u127 127),Z476,Z476⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5482 u50 50),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2405,Z6102,Z2405,Z2405⟩,⟨Z3606,(R Z7023 u108 108),Z3606,Z3606⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4897 u12 12) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1746,Z5589,Z1746,Z1746⟩,⟨(R u35 Z2623 35),Z6352,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3863,Z7439,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4350,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z5253 u22 22),Z969,Z969⟩,⟨(R Z1975 u118 118),(R (R Z5752 u38 38) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),Z6710,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4647 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5384 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z5960,Z2189,Z2189⟩,⟨Z3390,(R Z6835 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z519 u3 3),(R Z4824 u12 12),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1497 u95 95),Z5512,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2438,Z6168,Z2438,Z2438⟩,⟨Z3645,Z7080,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4962 u53 53) u78 78) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1764,Z5615,Z1764,Z1764⟩,⟨Z2674,Z6420,Z2674,Z2674⟩,⟨(R (R Z3982 u12 12) u22 22),Z7500,(R (R Z3982 u12 12) u22 22),(R (R Z3982 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5292 u22 22) u50 50),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2018 71),(R (R Z5779 u53 53) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3118 u108 108),Z6735,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z362 71),Z4702,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2248,Z6008,Z2248,Z2248⟩,⟨Z3456,(R Z6879 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z577,(R (R Z4848 u12 12) u127 127),Z577,Z577⟩,⟨(R u31 Z1566 31),(R (R Z5536 u38 38) u50 50),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6236,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3713,Z7191,Z3713,Z3713⟩⟩,⟨⟨Z791,(R (R Z4990 u78 78) u127 127),Z791,Z791⟩,⟨(R u35 Z1823 35),(R (R Z5643 u53 53) u117 117),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2842,Z6486,Z2842,Z2842⟩,⟨(R (R (R Z4034 u12 12) u53 53) u117 117),(R Z7629 u108 108),(R (R (R Z4034 u12 12) u53 53) u117 117),(R (R (R Z4034 u12 12) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4239 u22 22) u53 53) u117 117),Z7817,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5032 u53 53) u78 78) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5686 u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u57 Z2941 57),Z6622,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4527 u38 38),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,Z5333,Z1104,Z1104⟩,⟨(R Z2081 u120 120),Z5821,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3319,Z6774,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4750 u12 12) u78 78) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 Z1359 31),(R Z5442 u127 127),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2345,Z6056,Z2345,Z2345⟩,⟨Z3545,Z6926,Z3545,Z3545⟩⟩,⟨⟨Z641,(R (R Z4882 u12 12) u127 127),Z641,Z641⟩,⟨(R u65 Z1703 65),Z5570,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),Z6308,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3824,(R Z7384 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4300 u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5214 u22 22),Z917,Z917⟩,⟨(R Z1923 u117 117),(R (R Z5726 u38 38) u50 50),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),Z6684,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4595,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1135 7),Z5356,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z5852 u127 127),Z2151,Z2151⟩,⟨Z3359,Z6805,Z3359,Z3359⟩⟩,⟨⟨Z486,(R Z4803 u12 12),Z486,Z486⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5490 u53 53) u117 117),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2415,Z6116,Z2415,Z2415⟩,⟨Z3611,Z7042,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,(R (R Z5594 u53 53) u117 117),Z1752,Z1752⟩,⟨Z2646,Z6370,Z2646,Z2646⟩,⟨Z3875,(R Z7464 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4362,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u35 (R u7 Z1984 7) 35),Z5759,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u121 Z3047 121),Z6715,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z334,(R (R Z4658 u53 53) u117 117),Z334,Z334⟩,⟨Z1182,(R Z5391 u50 50),Z1182,Z1182⟩,⟨(R u35 Z2207 35),Z5968,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3425,Z6858,Z3425,Z3425⟩⟩,⟨⟨Z526,(R (R Z4832 u12 12) u50 50),Z526,Z526⟩,⟨(R u126 Z1533 126),Z5516,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2450 u127 127),Z6184,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3656,(R Z7103 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4968 u38 38) u78 78),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u35 Z1779 35),Z5625,(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u84 Z2696 84),(R Z6434 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨(R Z3992 u12 12),(R Z7557 u108 108),(R Z3992 u12 12),(R Z3992 u12 12)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4443,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z1019 84),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2030,(R Z5788 u127 127),Z2030,Z2030⟩,⟨(R u126 Z3198 126),Z6743,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4718 u53 53) u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),Z5422,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2256,(R Z6016 u108 108),Z2256,Z2256⟩,⟨Z3471,Z6884,Z3471,Z3471⟩⟩,⟨⟨(R u92 Z584 92),(R Z4860 u12 12),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u31 Z1579 31),Z5544,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨Z2490,Z6244,Z2490,Z2490⟩,⟨Z3732,(R Z7223 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4996 u50 50) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u35 Z1827 35),(R Z5652 u127 127),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6510,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R (R Z4047 u12 12) u127 127),(R Z7639 u108 108),(R (R Z4047 u12 12) u127 127),(R (R Z4047 u12 12) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4254,(R Z7843 u108 108),(R u65 Z19 65)⟩,⟨Z859,(R (R Z5042 u50 50) u78 78),Z859,Z859⟩,⟨(R Z1870 u108 108),(R Z5693 u50 50),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2950 121),Z6656,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4546 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1110,Z5340,Z1110,Z1110⟩,⟨(R u57 Z2089 57),(R (R Z5827 u50 50) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z6782,Z3323,Z3323⟩⟩,⟨⟨Z440,(R (R (R Z4778 u12 12) u22 22) u50 50),Z440,Z440⟩,⟨(R u92 Z1375 92),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u126 Z2382 126),Z6078,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,Z6941,Z3550,Z3550⟩⟩,⟨⟨(R Z649 u78 78),(R Z4887 u12 12),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1714,(R (R Z5576 u50 50) u127 127),Z1714,Z1714⟩,⟨(R Z2607 u118 118),Z6328,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3833,(R Z7394 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z35,Z4318,Z35,Z35⟩,⟨(R (R Z942 u3 3) u20 20),(R Z5222 u22 22),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1957,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6694 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4618 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5366 u38 38),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3376,Z6813,Z3376,Z3376⟩⟩,⟨⟨Z490,(R (R Z4812 u12 12) u127 127),Z490,Z490⟩,⟨(R u92 Z1439 92),(R (R Z5498 u50 50) u127 127),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2425,Z6126,Z2425,Z2425⟩,⟨Z3618,Z7060,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z716 7),(R Z4938 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R (R Z5602 u38 38) u50 50),Z1756,Z1756⟩,⟨Z2661,(R Z6386 u108 108),Z2661,Z2661⟩,⟨Z3885,(R Z7479 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4372,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5269 u22 22),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1992 7),(R Z5767 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3060 121),Z6725,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4671 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),(R (R Z5399 u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2238 u108 108),Z5978,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3441,Z6862,Z3441,Z3441⟩⟩,⟨⟨Z540,(R (R Z4837 u12 12) u127 127),Z540,Z540⟩,⟨(R u31 Z1554 31),Z5522,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2454,Z6204,Z2454,Z2454⟩,⟨Z3666,(R Z7148 u108 108),Z3666,Z3666⟩⟩,⟨⟨Z773,(R (R (R Z4975 u53 53) u78 78) u117 117),Z773,Z773⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z5631 u127 127),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R u84 Z2707 84),Z6446,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R Z4002 u12 12),(R Z7574 u108 108),(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4456 u53 53) u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5313,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z2052 u38 38),(R Z5795 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3203 126),Z6748,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4734 u12 12) u22 22) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R (R Z5427 u53 53) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6024,Z2295,Z2295⟩,⟨Z3491,Z6888,Z3491,Z3491⟩⟩,⟨⟨Z599,(R (R (R Z4864 u12 12) u53 53) u117 117),Z599,Z599⟩,⟨(R u92 Z1643 92),(R Z5550 u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2502 u108 108),Z6270,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3741,(R Z7283 u108 108),Z3741,Z3741⟩⟩,⟨⟨Z809,(R (R (R (R Z5008 u38 38) u53 53) u78 78) u117 117),Z809,Z809⟩,⟨Z1832,Z5665,Z1832,Z1832⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z6518 u108 108),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,⟨(R Z4086 u78 78),(R Z7708 u108 108),(R Z4086 u78 78),(R Z4086 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4278,(R Z7849 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R (R (R Z5047 u53 53) u78 78) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1897 u53 53),(R (R Z5698 u53 53) u117 117),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4570,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1119,Z5345,Z1119,Z1119⟩,⟨(R u121 Z2117 121),(R (R (R Z5834 u53 53) u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,(R Z6789 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z459,(R (R Z4793 u12 12) u50 50),Z459,Z459⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5475 u50 50),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2401,(R Z6086 u108 108),Z2401,Z2401⟩,⟨Z3569,Z6959,Z3569,Z3569⟩⟩,⟨⟨Z654,(R (R Z4892 u12 12) u50 50),Z654,Z654⟩,⟨Z1740,(R (R (R Z5583 u53 53) u117 117) u127 127),Z1740,Z1740⟩,⟨(R Z2612 u118 118),Z6340,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3859,Z7418,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4334,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1968,(R (R Z5741 u38 38) u50 50),Z1968,Z1968⟩,⟨(R u57 Z3019 57),Z6702,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4628 u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5375,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2185 u108 108),(R (R (R Z5865 u53 53) u117 117) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3384,(R Z6825 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z512,(R Z4816 u12 12),Z512,Z512⟩,⟨(R u31 Z1461 31),(R Z5508 u127 127),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2429,(R Z6154 u108 108),Z2429,Z2429⟩,⟨Z3633,Z7069,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),(R Z4952 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,Z5609,Z1760,Z1760⟩,⟨(R Z2665 u99 99),Z6404,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3923,(R Z7484 u108 108),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4406 u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1009 84),(R (R Z5286 u22 22) u50 50),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1997 7),(R Z5774 u50 50),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6731,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4690 u50 50) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z5406 u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z5988,Z2243,Z2243⟩,⟨Z3447,(R Z6874 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z545,(R Z4842 u12 12),Z545,Z545⟩,⟨(R u31 Z1560 31),Z5530,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2472,Z6224,Z2472,Z2472⟩,⟨Z3696,(R Z7167 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R Z781 u12 12),(R Z4983 u78 78),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u35 Z1819 35),(R Z5638 u50 50),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2825,Z6472,Z2825,Z2825⟩,⟨(R Z4018 u12 12),Z7611,(R Z4018 u12 12),(R Z4018 u12 12)⟩⟩⟩,⟨⟨⟨Z194,Z4478,Z194,Z194⟩,⟨Z1054,Z5320,Z1054,Z1054⟩,⟨Z2067,(R (R (R Z5803 u50 50) u53 53) u117 117),Z2067,Z2067⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6756,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4738 u12 12) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5433,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6032,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,Z6895,Z3503,Z3503⟩⟩,⟨⟨Z606,(R (R Z4870 u12 12) u50 50),Z606,Z606⟩,⟨Z1659,Z5559,Z1659,Z1659⟩,⟨(R Z2506 u108 108),Z6290,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3757,(R Z7289 u108 108),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5015 u50 50) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R Z5671 u127 127),Z1837,Z1837⟩,⟨(R u56 Z2885 56),Z6528,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R (R Z4118 u78 78) u127 127),(R Z7728 u108 108),(R (R Z4118 u78 78) u127 127),(R (R Z4118 u78 78) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30956 ok30956)
