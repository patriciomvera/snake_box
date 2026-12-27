import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s15823 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 125351439925306) (lf 1106053) (lf 1106053)) (node (lf 21475369022) (lf 936831195261042710) (lf 21475369022) (lf 21475369022)) (lf 1720444884563640382) (lf 1080947480969691160)) (node (node (lf 99516071190661) (lf 8855401035659521736776) (lf 99516071190661) (lf 99516071190661)) (node (lf 5436448837) (lf 7674728344649111994430) (lf 5436448837) (lf 5436448837)) (lf 3514795) (lf 85770363306012)) (node (node (lf 99517413499043) (lf 1117010363788755030) (lf 99517413499043) (lf 99517413499043)) (lf 69825498701915) (lf 11543756844) (lf 98961147248692)) (node (node (lf 3959873587) (lf 16845832362) (lf 3959873587) (lf 3959873587)) (lf 69826572574823) (lf 125353386082394) (lf 1116992771199696950))) (node (node (node (lf 11074117765) (lf 900825485704495168) (lf 11074117765) (lf 11074117765)) (node (lf 14161584323) (lf 936849887495585812) (lf 14161584323) (lf 14161584323)) (lf 3211529) (lf 810733700873879580)) (node (node (lf 963870385950048390) (lf 109959619362888) (lf 963870385950048390) (lf 963870385950048390)) (lf 1080987069898670280) (lf 3482023) (lf 8855446047466539712540)) (node (node (lf 15503646887) (lf 8855473106447699329120) (lf 15503646887) (lf 15503646887)) (lf 7181475939) (lf 1008906381149601846) (lf 900818889976905780)) (node (node (lf 846776247694688404) (lf 5534689829625983565832) (lf 846776247694688404) (lf 846776247694688404)) (lf 9445818464107209818288) (lf 1080990363466727526) (lf 8486529194683838267446))) (node (node (node (lf 94567664820356) (lf 1008911876090445888) (lf 94567664820356) (lf 94567664820356)) (node (lf 1630279) (lf 936849887629803542) (lf 1630279) (lf 1630279)) (lf 3260711) (lf 85767947239452)) (node (node (lf 1278107) (lf 8456454220) (lf 1278107) (lf 1278107)) (lf 1761367) (lf 3383707) (lf 9150404810258172526636)) (node (node (lf 11544125602) (lf 1117024657439916144) (lf 11544125602) (lf 11544125602)) (lf 61029808365639) (lf 136348502523962) (lf 963870381587251254)) (node (node (lf 12416639157) (lf 882806691161735176) (lf 12416639157) (lf 12416639157)) (lf 1126035161941164210) (lf 774702705905336344) (lf 1008911876090232890))) (node (node (node (lf 1712273) (lf 1035933475868033088) (lf 1712273) (lf 1712273)) (node (lf 44535120437257) (lf 8191246172719034187814) (lf 44535120437257) (lf 44535120437257)) (lf 3375425) (lf 900805692481929244)) (node (node (lf 123155772539024) (lf 8456585292) (lf 123155772539024) (lf 123155772539024)) (lf 1843353) (lf 83571944144920) (lf 8412679162496524402732)) (node (node (lf 12819226791) (lf 1130517865746268182) (lf 12819226791) (lf 12819226791)) (lf 1974501) (lf 109960223506504) (lf 9150449851752004452406)) (node (node (lf 12953559213) (lf 8781650052977196253192) (lf 12953559213) (lf 12953559213)) (lf 16577650871) (lf 900803495471939608) (lf 126450682921018)))) (node (node (node (node (lf 1204359) (lf 126450951569466) (lf 1204359) (lf 1204359)) (node (lf 106115691389105) (lf 13557497996) (lf 106115691389105) (lf 106115691389105)) (lf 17248952545) (lf 774704901707366428)) (node (node (lf 12147990677) (lf 109958277054536) (lf 12147990677) (lf 12147990677)) (node (lf 16040730831) (lf 909835989533900868) (lf 16040730831) (lf 16040730831)) (lf 3457381) (lf 963856089278496796)) (node (node (lf 12148056197) (lf 123153758814298) (lf 12148056197) (lf 12148056197)) (lf 15034212558) (lf 105565196386356) (lf 1026919677798334516)) (node (node (lf 12282388627) (lf 138001998348358) (lf 12282388627) (lf 12282388627)) (lf 1080995317645164718) (lf 16643981402) (lf 963870382929657910))) (node (node (node (lf 13221798021) (lf 105559156686912) (lf 13221798021) (lf 13221798021)) (node (lf 15235342531) (lf 909835986312675348) (lf 15235342531) (lf 15235342531)) (lf 3277077) (lf 7379517370382741323804)) (node (node (lf 153933305790472) (lf 1008923970718318668) (lf 153933305790472) (lf 153933305790472)) (lf 1080987069898621072) (lf 3252619) (lf 1026906484061798428)) (node (node (lf 1450151) (lf 9150621013826612281444) (lf 1450151) (lf 1450151)) (lf 15504007363) (lf 1080963975187660854) (lf 1035926877187440692)) (node (node (lf 34638307581975) (lf 7231790284410349322248) (lf 34638307581975) (lf 34638307581975)) (lf 679987) (lf 136348502524010) (lf 1035927976967716918))) (node (node (node (lf 1433745) (lf 8412724209487914467392) (lf 1433745) (lf 1433745)) (node (lf 179227241136199) (lf 7305766419586253045782) (lf 179227241136199) (lf 179227241136199)) (lf 3244337) (lf 85769020981276)) (node (node (lf 10537361549) (lf 1080987063388209228) (lf 10537361549) (lf 10537361549)) (lf 12618104422856248672278) (lf 3539327) (lf 1008900880973905964)) (node (node (lf 20133027876) (lf 137999045165064) (lf 20133027876) (lf 20133027876)) (lf 13208400238163494748198) (lf 125357211287616) (lf 1035927976698921014)) (node (node (lf 12953526453) (lf 1071957875511640072) (lf 12953526453) (lf 12953526453)) (lf 8121147479) (lf 819738698957897752) (lf 1116998268757737530))) (node (node (node (lf 12013707411) (lf 9150666030031676768320) (lf 12013707411) (lf 12013707411)) (node (lf 1477224663142137864) (lf 891817192172601406) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3522881) (lf 8412616103305648078876)) (node (node (lf 11476967587) (lf 1117010363385856086) (lf 11476967587) (lf 11476967587)) (lf 16711753881) (lf 1116976279532273688) (lf 9150620983040286703660)) (node (node (lf 167130062790700) (lf 16845832346) (lf 167130062790700) (lf 167130062790700)) (lf 2040009) (lf 15033172044) (lf 8486403093894271664182)) (node (node (lf 12684992669) (lf 93468421619732) (lf 12684992669) (lf 12684992669)) (lf 25233924214) (lf 1008889885857775640) (lf 8456339514)))) (node (node (node (node (lf 1597587) (lf 131948912394298) (lf 1597587) (lf 1597587)) (node (lf 106115557171377) (lf 828744804740546580) (lf 106115557171377) (lf 106115557171377)) (lf 3187075) (lf 774704903854850076)) (node (node (lf 152835740336151) (lf 9150593976835685220424) (lf 152835740336151) (lf 152835740336151)) (node (lf 16040714439) (lf 8191291226307494019142) (lf 16040714439) (lf 16040714439)) (lf 3391851) (lf 1026906483659063324)) (node (node (lf 125906229436549) (lf 1117019159478976602) (lf 125906229436549) (lf 125906229436549)) (lf 6510338129) (lf 1035926879402246196) (lf 864790089602433076)) (node (node (lf 169328347856916) (lf 1130525566220091472) (lf 169328347856916) (lf 169328347856916)) (lf 62129856716849) (lf 1080987064931844192) (lf 1008906378532306998))) (node (node (node (lf 1630343) (lf 105560230428736) (lf 1630343) (lf 1630343)) (node (lf 1613893) (lf 8781587009179482718228) (lf 1613893) (lf 1613893)) (lf 3424537) (lf 8264961085922410414108)) (node (node (lf 10268893321) (lf 1117010363385823308) (lf 10268893321) (lf 10268893321)) (lf 1728707) (lf 3449251) (lf 85770363551772)) (node (node (lf 1515685) (lf 1117018060370149476) (lf 1515685) (lf 1515685)) (lf 195719848542276) (lf 109960223064122) (lf 8412679166894570913844)) (node (node (lf 105015777091735) (lf 8781316786604770230280) (lf 105015777091735) (lf 105015777091735)) (lf 2023635) (lf 16644030584) (lf 1080963973644107830))) (node (node (node (lf 1695919) (lf 1008911878103760960) (lf 1695919) (lf 1695919)) (node (lf 8486430125394151096454) (lf 13557383322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3359031) (lf 7896071240443822080028)) (node (node (lf 12684861581) (lf 1080989262411497548) (lf 12684861581) (lf 12684861581)) (lf 9076798001593970114710) (lf 1105996) (lf 864785693569187884)) (node (node (lf 8707709976289488486564) (lf 137998642544660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503777959) (lf 105562176995392) (lf 7379562420672666271798)) (node (node (lf 16711622837) (lf 8191210127429340741640) (lf 16711622837) (lf 16711622837)) (lf 8523800631) (lf 1026904284635545624) (lf 1008916274136809530))) (node (node (node (lf 14161207443) (lf 109957203198024) (lf 14161207443) (lf 14161207443)) (node (lf 1646791) (lf 936856486981271620) (lf 1646791) (lf 1646791)) (lf 3293511) (lf 963856087936237596)) (node (node (lf 1351717) (lf 9150611998930776129622) (lf 1351717) (lf 1351717)) (lf 745549) (lf 85770967285788) (lf 819754092120686644)) (node (node (lf 16174686381) (lf 16845979802) (lf 16174686381) (lf 16174686381)) (lf 24294309995) (lf 16643981388) (lf 900819989488533558)) (node (node (lf 69823350956087) (lf 891794099475628052) (lf 69823350956087) (lf 69823350956087)) (lf 2105595) (lf 83571340050456) (lf 123151745499194)))) (node (node (node (node (lf 10000343173) (lf 131949851967546) (lf 10000343173) (lf 10000343173)) (node (lf 17248559289) (lf 8191102047635353419796) (lf 17248559289) (lf 17248559289)) (lf 3514795) (lf 810733698726395932)) (node (node (lf 819738705199775878) (lf 8855473093253559795784) (lf 819738705199775878) (lf 819738705199775878)) (lf 62127843418185) (lf 3375473) (lf 85770363420700)) (node (node (lf 19730841639) (lf 8456585306) (lf 19730841639) (lf 19730841639)) (lf 1843409) (lf 12080627764) (lf 8486367063997741006900)) (node (node (lf 103915996881045) (lf 101164466110472) (lf 103915996881045) (lf 103915996881045)) (lf 16175194321) (lf 131956697071716) (lf 8486511180285328752694))) (node (node (node (lf 7379382255801213173892) (lf 8412679173491640680512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15369543875) (lf 101166479491094) (lf 15369543875) (lf 15369543875)) (lf 3227941) (lf 8855256896282189807644)) (node (node (lf 1253525) (lf 126450683035724) (lf 1253525) (lf 1253525)) (lf 1728709) (lf 3187075) (lf 819749695282135084)) (node (node (lf 1515657) (lf 1117019159881777254) (lf 1515657) (lf 1515657)) (lf 15906676933) (lf 15301640250) (lf 1008905281033994292)) (node (node (lf 9076626847213796245654) (lf 7674521149379438624776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056371) (lf 8412417942723020161048) (lf 1116992771602710582))) (node (node (node (lf 1187977) (lf 9150611986836148224064) (lf 1187977) (lf 1187977)) (node (lf 1646665) (lf 891813892429758502) (lf 1646665) (lf 1646665)) (lf 3391803) (lf 8486367050803601473564)) (node (node (lf 15101075613) (lf 1117019159478976588) (lf 15101075613) (lf 15101075613)) (lf 1761433) (lf 702645113813434392) (lf 963864884029259820)) (node (node (lf 12819243183) (lf 1130512368053829652) (lf 12819243183) (lf 12819243183)) (lf 1892581) (lf 1008916276754251848) (lf 8412580088802280210486)) (node (node (lf 172627486793778) (lf 909835985507368968) (lf 172627486793778) (lf 172627486793778)) (lf 16712130775) (lf 9150449835259330035736) (lf 117653516156986))) (node (node (node (lf 151734483877909) (lf 1117002666804346952) (lf 151734483877909) (lf 151734483877909)) (node (lf 1646729) (lf 1071965575314260038) (lf 1646729) (lf 1646729)) (lf 3178845) (lf 1035913683047907356)) (node (node (lf 160535408902181) (lf 1117010363385987158) (lf 160535408902181) (lf 160535408902181)) (lf 630813) (lf 1116978478555529244) (lf 8264961099116549947444)) (node (node (lf 16174686353) (lf 1130512369261789222) (lf 16174686353) (lf 16174686353)) (lf 131957302001836) (lf 1080981567373705302) (lf 1026920777310109750)) (node (node (lf 12886466734) (lf 1071938084570775572) (lf 12886466734) (lf 12886466734)) (lf 1941693) (lf 1116976278525394968) (lf 1026943867054456890))))) (node (node (node (node (node (lf 1204357) (lf 1080989262411497530) (lf 1204357) (lf 1204357)) (node (lf 175926223028272) (lf 13557252236) (lf 175926223028272) (lf 175926223028272)) (lf 1720444884563509310) (lf 9150666008041444212760)) (node (node (lf 12147957909) (lf 9150548940839411433544) (lf 12147957909) (lf 12147957909)) (node (lf 14027448523) (lf 7674737351848366751806) (lf 14027448523) (lf 14027448523)) (lf 3375461) (lf 963856088204754972)) (node (node (lf 125906229436579) (lf 123152416637018) (lf 125906229436579) (lf 125906229436579)) (lf 69825498701911) (lf 819754097288069172) (lf 963869282075623476)) (node (node (lf 12282405043) (lf 138001998233670) (lf 12282405043) (lf 12282405043)) (lf 69826438324327) (lf 15301640282) (lf 100064014467126))) (node (node (node (lf 13221601413) (lf 9150485886046581620800) (lf 13221601413) (lf 13221601413)) (node (lf 15235326147) (lf 7674701299961603538964) (lf 15235326147) (lf 15235326147)) (lf 3260681) (lf 8264952078723155656732)) (node (node (lf 1253401) (lf 1080973870188331080) (lf 1253401) (lf 1253401)) (lf 1008921229322158224) (lf 3539313) (lf 9150593952646429409308)) (node (node (lf 8486322024707295297670) (lf 9150621011627589025888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7181492323) (lf 125356540198966) (lf 963869282075770932)) (node (node (lf 846777897163456660) (lf 6124985639985762959368) (lf 846777897163456660) (lf 846777897163456660)) (lf 974947) (lf 1117019160485757030) (lf 1026920777712959542))) (node (node (node (lf 94568470151309) (lf 1026926274868363328) (lf 94568470151309) (lf 94568470151309)) (node (lf 56630687899719) (lf 999900282413105174) (lf 56630687899719) (lf 56630687899719)) (lf 3309863) (lf 1008892084880883740)) (node (node (lf 10470252690) (lf 1026943867054456908) (lf 10470252690) (lf 10470252690)) (lf 47834326425623) (lf 3408255) (lf 819749698637578284)) (node (node (lf 11678343330) (lf 137998105640968) (lf 11678343330) (lf 11678343330)) (lf 61029808136231) (lf 900825487650652224) (lf 100061598400566)) (node (node (lf 101717107974297) (lf 891813890416492552) (lf 101717107974297) (lf 101717107974297)) (lf 2023543) (lf 774702707247513624) (lf 1026926274868150330))) (node (node (node (lf 14027202705) (lf 1080969471202246720) (lf 14027202705) (lf 14027202705)) (node (lf 1477224663142154308) (lf 108864000573510) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3408193) (lf 7896107269240841109532)) (node (node (lf 123158188490904) (lf 131949851967564) (lf 123158188490904) (lf 123158188490904)) (lf 2040009) (lf 1008889888475185176) (lf 963864885371519020)) (node (node (lf 16040583343) (lf 137999850618918) (lf 16040583343) (lf 16040583343)) (lf 1876169) (lf 117656804573260) (lf 864791192469504054)) (node (node (lf 12953559197) (lf 675621317361451028) (lf 12953559197) (lf 12953559197)) (lf 1117028512710705334) (lf 8855337958876459368472) (lf 7114162234)))) (node (node (node (node (lf 1335431) (lf 1080990361923141690) (lf 1335431) (lf 1335431)) (node (lf 12953575609) (lf 114361558466640) (lf 12953575609) (lf 12953575609)) (lf 17248952513) (lf 7379472334386467536924)) (node (node (lf 12147925125) (lf 1080973869248626760) (lf 12147925125) (lf 12147925125)) (node (lf 13893198023) (lf 8191246189211708604484) (lf 13893198023) (lf 13893198023)) (lf 3506533) (lf 8855401011470265925660)) (node (node (lf 15369412773) (lf 1117018059967332442) (lf 15369412773) (lf 15369412773)) (lf 123160269340878) (lf 900818890580885556) (lf 1035926877187293236)) (node (node (lf 1482805) (lf 16845979832) (lf 1482805) (lf 1482805)) (lf 131957436039342) (lf 9060728922) (lf 8855401025763917086774))) (node (node (node (lf 1122439) (lf 1008911876090331200) (lf 1122439) (lf 1122439)) (node (lf 14161633475) (lf 7674737328758622568468) (lf 14161633475) (lf 14161633475)) (lf 3162391) (lf 819740899189112860)) (node (node (lf 153933305774088) (lf 1035945568885194828) (lf 153933305774088) (lf 153933305774088)) (lf 1728595) (lf 3375481) (lf 1035913683316555804)) (node (node (lf 1515687) (lf 1080989262411546724) (lf 1515687) (lf 1515687)) (lf 15504007331) (lf 131953610063926) (lf 98963160662068)) (node (node (lf 11437512784544503578646) (lf 7305577260705321746440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1666396739890462770) (lf 1117024658043895920) (lf 8855473083357955145782))) (node (node (node (lf 1695889) (lf 8486511185782886891584) (lf 1695889) (lf 1695889)) (node (lf 127008023060679) (lf 7674728322658879438870) (lf 127008023060679) (lf 127008023060679)) (lf 3375413) (lf 1080949679992553500)) (node (node (lf 86322065875085) (lf 1117015860944044108) (lf 86322065875085) (lf 86322065875085)) (lf 12618104419007622332438) (lf 10201653272) (lf 94565114003500)) (node (node (lf 95119232770189) (lf 138001058430984) (lf 95119232770189) (lf 95119232770189)) (lf 15504007367) (lf 126456722931776) (lf 100062672142390)) (node (node (lf 106115288703129) (lf 7231979435594699227144) (lf 106115288703129) (lf 106115288703129)) (lf 8121147447) (lf 8412535036313332006936) (lf 109956263641146))) (node (node (node (lf 14161191059) (lf 1080969472141819968) (lf 14161191059) (lf 14161191059)) (node (lf 13490512069) (lf 936853188446388286) (lf 13490512069) (lf 13490512069)) (lf 3547567) (lf 8486403079600620503068)) (node (node (lf 11476983971) (lf 117656200626262) (lf 11476983971) (lf 11476983971)) (lf 1117015867253129368) (lf 83571944439832) (lf 1035922480751755308)) (node (node (lf 167133284016172) (lf 138001461231678) (lf 167133284016172) (lf 167133284016172)) (lf 1117024664420122824) (lf 15301640268) (lf 900819988146356278)) (node (node (lf 1564735) (lf 101165003014164) (lf 1564735) (lf 1564735)) (lf 25233924214) (lf 83569997873176) (lf 1026938369496236090)))) (node (node (node (node (lf 1597603) (lf 136347495776314) (lf 1597603) (lf 1597603)) (node (lf 12953559225) (lf 7674521155976508391444) (lf 12953559225) (lf 12953559225)) (lf 3318163) (lf 8486276978811053899804)) (node (node (lf 152837888065559) (lf 1008916276150272072) (lf 152837888065559) (lf 152837888065559)) (lf 8781650092566125297862) (lf 3441003) (lf 1035913683048022044)) (node (node (lf 8412526040113556504708) (lf 126452293746778) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 193520556818512) (lf 98965107064884) (lf 7896071253637961613364)) (node (node (lf 101716973740181) (lf 1130534362313244752) (lf 101716973740181) (lf 101716973740181)) (lf 202317723713616) (lf 1117015861950873696) (lf 1116992771199811638))) (node (node (node (lf 1122313) (lf 1080969471202000960) (lf 1122313) (lf 1122313)) (node (lf 55530505183301) (lf 891797398681600022) (lf 55530505183301) (lf 55530505183301)) (lf 3490073) (lf 8412535038512355262492)) (node (node (lf 1253527) (lf 117656200593484) (lf 1253527) (lf 1253527)) (lf 1728659) (lf 3473785) (lf 1080949680932519964)) (node (node (lf 1351817) (lf 1117019159479009382) (lf 1351817) (lf 1351817)) (lf 195719848542244) (lf 622650) (lf 963869284760207412)) (node (node (lf 101717107859607) (lf 828744803935240200) (lf 101717107859607) (lf 101717107859607)) (lf 2023603) (lf 6641530511643681980440) (lf 100064014712886))) (node (node (node (lf 113261375783046) (lf 8486529200181396406336) (lf 113261375783046) (lf 113261375783046)) (node (lf 8486466154191170060422) (lf 13557498010) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3424567) (lf 864776896402423836)) (node (node (lf 846763051944411276) (lf 125352782102604) (lf 846763051944411276) (lf 846763051944411276)) (lf 1843415) (lf 14362402902) (lf 864785694911365164)) (node (node (lf 8707655931444491223180) (lf 16845717644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 127008828350631) (lf 109960223096904) (lf 864791189114060854)) (node (node (lf 12953526425) (lf 8781505937789120135176) (lf 12953526425) (lf 12953526425)) (lf 7986798679) (lf 864774696439644184) (lf 1080973869248479290))) (node (node (node (lf 12013756563) (lf 1008916274136842312) (lf 12013756563) (lf 12013756563)) (node (lf 1646789) (lf 1071964475802632260) (lf 1646789) (lf 1646789)) (lf 3457353) (lf 85767947386908)) (node (node (lf 55528894341157) (lf 1035945569153761366) (lf 55528894341157) (lf 55528894341157)) (lf 745501) (lf 123155772080156) (lf 7084369478396991160372)) (node (node (lf 132504104607917) (lf 138003608715358) (lf 132504104607917) (lf 132504104607917)) (lf 24294285410) (lf 9060728908) (lf 963870381587398710)) (node (node (lf 69823216705591) (lf 111060607664148) (lf 69823216705591) (lf 69823216705591)) (lf 2056429) (lf 963853890255241240) (lf 131948912263226)))) (node (node (node (node (lf 11074084997) (lf 136347898544186) (lf 11074084997) (lf 11074084997)) (node (lf 9445602264933595545776) (lf 7674638249566820237332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 3547567) (lf 7084360458003596869660)) (node (node (lf 963853893275631750) (lf 9150620998433449492552) (lf 963853893275631750) (lf 963853893275631750)) (lf 62128917192781) (lf 3408241) (lf 8412724189696705167388)) (node (node (lf 161635054829607) (lf 1117024657037197402) (lf 161635054829607) (lf 161635054829607)) (lf 2105569) (lf 900819990092513334) (lf 864790091615698996)) (node (node (lf 846777897163571364) (lf 882782501905924104) (lf 846777897163571364) (lf 846777897163571364)) (lf 16175177937) (lf 15301853284) (lf 1008906379203444790))) (node (node (node (lf 95118293049477) (lf 963875880487796800) (lf 95118293049477) (lf 95118293049477)) (node (lf 13490495621) (lf 855785094336987158) (lf 13490495621) (lf 13490495621)) (lf 3309861) (lf 819740902544556060)) (node (node (lf 12416393365) (lf 7114276940) (lf 12416393365) (lf 12416393365)) (lf 1728661) (lf 3219847) (lf 7896026213243641315372)) (node (node (lf 828759099600830600) (lf 1117024657037197418) (lf 828759099600830600) (lf 828759099600830600)) (lf 15369543845) (lf 15435874362) (lf 1035926878798266420)) (node (node (lf 9076653869361651826838) (lf 8191029983444245594120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1859795) (lf 702645111867277336) (lf 900825483422728250))) (node (node (node (lf 11879456905) (lf 1026926276613275712) (lf 11879456905) (lf 11879456905)) (node (lf 44535120453701) (lf 936849888703545382) (lf 44535120453701) (lf 44535120453701)) (lf 3440955) (lf 864776897476165660)) (node (node (lf 15101075609) (lf 126452293746764) (lf 15101075609) (lf 15101075609)) (lf 14430052505) (lf 810731504870522904) (lf 94564040409132)) (node (node (lf 11745452199) (lf 138002266488852) (lf 11745452199) (lf 11745452199)) (lf 1974503) (lf 109960223342664) (lf 8486367065097252634678)) (node (node (lf 21072691259) (lf 8191246156226359771144) (lf 21072691259) (lf 21072691259)) (lf 16712130743) (lf 864774699795087384) (lf 6040420410))) (node (node (node (lf 99516339626131) (lf 109959619117128) (lf 99516339626131) (lf 99516339626131)) (node (lf 1687755) (lf 999913478834339920) (lf 1687755) (lf 1687755)) (lf 3162463) (lf 85769021128732)) (node (node (lf 11611185315) (lf 117656200757334) (lf 11611185315) (lf 11611185315)) (lf 1567305452923486236) (lf 98967589650476) (lf 8412535051706494795828)) (node (node (lf 1466419) (lf 138002266636326) (lf 1466419) (lf 1466419)) (lf 1957999) (lf 1117010364392734806) (lf 1035927976699068470)) (node (node (lf 12819284142) (lf 93468555837462) (lf 12819284142) (lf 12819284142)) (lf 140754267504828) (lf 8855446045267516456984) (lf 123152416636986))))) (node (node (node (node (node (lf 1335429) (lf 1117018059967332410) (lf 1335429) (lf 1335429)) (node (lf 21475369008) (lf 12349423756) (lf 21475369008) (lf 21475369008)) (lf 1720444884026638398) (lf 1080947481909264408)) (node (node (lf 99516339626117) (lf 1026930672914874440) (lf 99516339626117) (lf 99516339626117)) (node (lf 14027448519) (lf 8191246185913173721150) (lf 14027448519) (lf 14027448519)) (lf 3391845) (lf 8265105201110486532124)) (node (node (lf 12148121765) (lf 1080987063388209242) (lf 12148121765) (lf 12148121765)) (lf 69825364451415) (lf 100067638165556) (lf 98962086772788)) (node (node (lf 12148170915) (lf 16845979818) (lf 12148170915) (lf 12148170915)) (lf 131957436235982) (lf 126452897726554) (lf 8412679167994082541622))) (node (node (node (lf 11074183301) (lf 900825487046672448) (lf 11074183301) (lf 11074183301)) (node (lf 13624729795) (lf 7305793440084505690132) (lf 13624729795) (lf 13624729795)) (lf 3293449) (lf 8855247889082935050268)) (node (node (lf 13745439023113) (lf 1117002667207360584) (lf 13745439023113) (lf 13745439023113)) (lf 1080978823360086160) (lf 3359091) (lf 1008892086894460956)) (node (node (lf 11879637157) (lf 1035951068054077536) (lf 11879637157) (lf 11879637157)) (lf 15369789635) (lf 1035927978913873974) (lf 98962086920244)) (node (node (lf 1499191) (lf 6493920521460625080328) (lf 1499191) (lf 1499191)) (lf 811091) (lf 136354877866086) (lf 8855464076158700388406))) (node (node (node (lf 94568470126724) (lf 1080969471202115648) (lf 94568470126724) (lf 94568470126724)) (node (lf 179226167279687) (lf 1071957876451164182) (lf 179226167279687) (lf 179226167279687)) (lf 3391789) (lf 1026906483658801180)) (node (node (lf 1269906) (lf 1035951066443415628) (lf 1269906) (lf 1269906)) (lf 52232641372183) (lf 3441023) (lf 94563100737580)) (node (node (lf 1417261) (lf 1130484879457419272) (lf 1417261) (lf 1417261)) (lf 13208400242012121219142) (lf 963875882433953856) (lf 1008906378532044854)) (node (node (lf 12953526455) (lf 936849886690279432) (lf 12953526455) (lf 12953526455)) (lf 8523817079) (lf 810731499703140376) (lf 1035933474257109050))) (node (node (node (lf 10134659219) (lf 1116998268758081600) (lf 10134659219) (lf 10134659219)) (node (lf 1477220814650114056) (lf 855785096081817648) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3440961) (lf 900805693421453340)) (node (node (lf 123158188490896) (lf 136347898544204) (lf 123158188490896) (lf 123158188490896)) (lf 1646745) (lf 1035911486239457304) (lf 963864886713696300)) (node (node (lf 1450033) (lf 16845717658) (lf 1450033) (lf 1450033)) (lf 2040049) (lf 737356) (lf 900819986133090358)) (node (node (lf 12685058221) (lf 84672328597524) (lf 12685058221) (lf 12685058221)) (lf 2039929) (lf 9150485864056349065240) (lf 131948912148538)))) (node (node (node (node (lf 1597575) (lf 1117019159478976570) (lf 1597575) (lf 1597575)) (node (lf 12953575601) (lf 130854232883310) (lf 12953575601) (lf 12953575601)) (lf 17248821441) (lf 774704902915325980)) (node (node (lf 6641530511650192507012) (lf 1117002666804461640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 14966972619) (lf 8191291225207982391364) (lf 14966972619) (lf 14966972619)) (lf 3359079) (lf 963856090620674076)) (node (node (lf 99517413499013) (lf 126450951569498) (lf 99517413499013) (lf 99517413499013)) (lf 14967029966) (lf 123157382692916) (lf 1080962874132086836)) (node (node (lf 29140480991253) (lf 138002266898502) (lf 29140480991253) (lf 29140480991253)) (lf 1080995317645164718) (lf 1035951068658057312) (lf 9150548930943806783542))) (node (node (node (lf 1237127) (lf 1026926274868248640) (lf 1237127) (lf 1237127)) (node (lf 15235375299) (lf 8191246162823429537812) (lf 15235375299) (lf 15235375299)) (lf 3277079) (lf 7896026204447548293148)) (node (node (lf 10268893333) (lf 117654858416204) (lf 10268893333) (lf 10268893333)) (lf 6107619411) (lf 3408249) (lf 1080949679992946716)) (node (node (lf 1368201) (lf 9150666049822886068324) (lf 1368201) (lf 1368201)) (lf 1035953273856082082) (lf 1116992772206690358) (lf 1080962874132234292)) (node (node (lf 11437512780695877238806) (lf 7674512142180183867400) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 2056439) (lf 16107159664) (lf 9150620988537844842550))) (node (node (node (lf 1433735) (lf 1008911876761583680) (lf 1433735) (lf 1433735)) (node (lf 127008023044291) (lf 8191246163922941165590) (lf 127008023044291) (lf 127008023044291)) (lf 3391797) (lf 7379562406379015110684)) (node (node (lf 10537312397) (lf 123153758814284) (lf 10537312397) (lf 10537312397)) (lf 12618104422856248573974) (lf 12214919222) (lf 1116987273641410604)) (node (node (lf 130303739076749) (lf 1130507969201946632) (lf 130303739076749) (lf 130303739076749)) (lf 16040911047) (lf 12885770304) (lf 1080963973643714614)) (node (node (lf 136902151184565) (lf 7305766411889671651336) (lf 136902151184565) (lf 136902151184565)) (lf 8523800679) (lf 8486322012608304431128) (lf 963880277192015930))) (node (node (node (lf 10403111059) (lf 1116998269160849472) (lf 10403111059) (lf 10403111059)) (node (lf 13490512069) (lf 1071961177267748926) (lf 13490512069) (lf 13490512069)) (lf 3293509) (lf 900805694495195164)) (node (node (lf 12013887651) (lf 8855446079352376918102) (lf 12013887651) (lf 12013887651)) (lf 6376087635) (lf 819740903148535836) (lf 94566456573996)) (node (node (lf 12953460911) (lf 138001863884868) (lf 12953460911) (lf 12953460911)) (lf 199018987479138) (lf 126452897726540) (lf 8855337975369133785142)) (node (node (lf 35738356244535) (lf 855765302456598548) (lf 35738356244535) (lf 35738356244535)) (lf 3080313) (lf 1080947480969445400) (lf 117654858416186)))) (node (node (node (node (lf 873787397950718084) (lf 8456585274) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12953526449) (lf 7674584206371291693076) (lf 12953526449) (lf 12953526449)) (lf 3449251) (lf 774704906270769180)) (node (node (lf 100615582834835) (lf 9150611991234194735176) (lf 100615582834835) (lf 100615582834835)) (lf 1712209) (lf 3457387) (lf 85769021243420)) (node (node (lf 1368103) (lf 131948912394330) (lf 1368103) (lf 1368103)) (lf 15101321425) (lf 1116991672695062580) (lf 8265006135112823734324)) (node (node (lf 99517816152213) (lf 666609719791747080) (lf 99517816152213) (lf 99517816152213)) (lf 202317723713584) (lf 123154363039840) (lf 100064014581814))) (node (node (node (lf 17716936713) (lf 1116998268757835840) (lf 17716936713) (lf 17716936713)) (node (lf 178125984563269) (lf 828753600967917590) (lf 178125984563269) (lf 178125984563269)) (lf 3178789) (lf 8486322014807327686684)) (node (node (lf 12416393367) (lf 123151745499212) (lf 12416393367) (lf 12416393367)) (lf 14430134467) (lf 3506553) (lf 1116978477951549468)) (node (node (lf 1515697) (lf 126452293779558) (lf 1515697) (lf 1515697)) (lf 1603336999258325028) (lf 117656804573242) (lf 98963160776756)) (node (node (lf 7010591510958326464662) (lf 7010438362724686807048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2056419) (lf 702645109854011416) (lf 9150666024534118629430))) (node (node (node (lf 9731940489) (lf 1026926275271098432) (lf 9731940489) (lf 9731940489)) (node (lf 8486466157489772093574) (lf 8781505953182282924068) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3522871) (lf 8265006121918684200988)) (node (node (lf 12953297049) (lf 126450951569484) (lf 12953297049) (lf 12953297049)) (lf 1761481) (lf 15033491552) (lf 900814488574951468)) (node (node (lf 8707709976289488486540) (lf 138001461116990) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 135805189808295) (lf 963880280480464968) (lf 864791190053584950)) (node (node (lf 9150449853405433594008) (lf 909834885995724808) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 7986798647) (lf 8412580072309605793816) (lf 1117002666804314170))) (node (node (node (lf 1220629) (lf 109958276939848) (lf 1220629) (lf 1220629)) (node (lf 13490495625) (lf 936857586492899398) (lf 13490495625) (lf 13490495625)) (lf 3490121) (lf 1008892084881031196)) (node (node (lf 160532187676709) (lf 1035945570495938646) (lf 160532187676709) (lf 160532187676709)) (lf 794701) (lf 1026906486007955484) (lf 819754093328646196)) (node (node (lf 12953460881) (lf 138004682457198) (lf 12953460881) (lf 12953460881)) (lf 16175177901) (lf 117656804606038) (lf 100061598548022)) (node (node (lf 1432213954964701238) (lf 936830095749414932) (lf 1432213954964701238) (lf 1432213954964701238)) (lf 2056381) (lf 1008889885857890328) (lf 136347495645242)))) (node (node (node (node (lf 13221568645) (lf 900825483691229248) (lf 13221568645) (lf 13221568645)) (node (lf 13356277955) (lf 855785094202769428) (lf 13356277955) (lf 13356277955)) (lf 3383707) (lf 810733699934355484)) (node (node (lf 7896026202252887867526) (lf 1035937873914544200) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 62128917192777) (lf 3441009) (lf 8486511165991677591580)) (node (node (lf 161635054829607) (lf 131949851967578) (lf 161635054829607) (lf 161635054829607)) (lf 1859683) (lf 100064618446902) (lf 8855301945472603127860)) (node (node (lf 846777897163571348) (lf 891789701160681480) (lf 846777897163571348) (lf 846777897163571348)) (lf 16175177905) (lf 126452897759334) (lf 8855446061760190873654))) (node (node (node (lf 774704907479523460) (lf 8855401031261475225664) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15369543813) (lf 882806692101259286) (lf 15369543813) (lf 15369543813)) (lf 3162407) (lf 900805692213379100)) (node (node (lf 1253513) (lf 131948912263244) (lf 1253513) (lf 1253513)) (lf 1613973) (lf 3416479) (lf 8264961094718503436332)) (node (node (lf 95669055742114) (lf 131949851967594) (lf 95669055742114) (lf 95669055742114)) (lf 1062975421309026468) (lf 868410) (lf 900819985864540214)) (node (node (lf 9076653868811560468630) (lf 828753600028393480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1859763) (lf 8855139800492854706200) (lf 105558217064506))) (node (node (node (lf 14026940553) (lf 1035933474525855808) (lf 14026940553) (lf 14026940553)) (node (lf 40136939708425) (lf 999900283486847014) (lf 40136939708425) (lf 40136939708425)) (lf 3473723) (lf 8855301932278463594524)) (node (node (lf 15101075601) (lf 131948912394316) (lf 15101075601) (lf 15101075601)) (lf 1843401) (lf 900803497418096664) (lf 1035922479140929580)) (node (node (lf 12819226795) (lf 1130512368188047382) (lf 12819226795) (lf 12819226795)) (lf 2040039) (lf 1080973870792310856) (lf 864791191127326774)) (node (node (lf 21072666674) (lf 936859782294929416) (lf 21072666674) (lf 21072666674)) (lf 16577781975) (lf 900803493458673688) (lf 123151745384506))) (node (node (node (lf 10537312403) (lf 8265105225299742343240) (lf 10537312403) (lf 10537312403)) (node (lf 1663170) (lf 1071978769453793374) (lf 1663170) (lf 1663170)) (lf 3318163) (lf 1080949679992700956)) (node (node (lf 12148056227) (lf 9150666042126304673878) (lf 12148056227) (lf 12148056227)) (lf 1826911) (lf 100067101294636) (lf 819754096684089396)) (node (node (lf 3691421747) (lf 1130517866820010022) (lf 3691421747) (lf 3691421747)) (lf 62129856929895) (lf 117656804900950) (lf 100062672289846)) (node (node (lf 1581121) (lf 101165137231894) (lf 1581121) (lf 1581121)) (lf 69826438225983) (lf 1026904285038542872) (lf 1080987063388209210))))) (node (node (node (node (node (lf 1597573) (lf 125352782102586) (lf 1597573) (lf 1597573)) (node (lf 12953575613) (lf 108864000327750) (lf 12953575613) (lf 12953575613)) (lf 17249018049) (lf 1116976278928293912)) (node (node (lf 10537312389) (lf 1035937872303833160) (lf 10537312389) (lf 10537312389)) (node (lf 14966989007) (lf 8191291221909447508030) (lf 14966989007) (lf 14966989007)) (lf 3424613) (lf 8412679153700431380508)) (node (node (lf 15369347237) (lf 1117015860944044122) (lf 15369347237) (lf 15369347237)) (lf 1576329145255452762) (lf 12080070708) (lf 1008905279020417076)) (node (node (lf 12148170899) (lf 138004682588270) (lf 12148170899) (lf 12148170899)) (lf 131957436235950) (lf 9060565082) (lf 8486466144289054965814))) (node (node (node (lf 13221666949) (lf 963875879145537600) (lf 13221666949) (lf 13221666949)) (node (lf 14161600707) (lf 7674728321559367811092) (lf 14161600707) (lf 14161600707)) (lf 3195157) (lf 819740897981153308)) (node (node (lf 153933305790484) (lf 117653784674380) (lf 153933305790484) (lf 153933305790484)) (lf 8855446076609906933904) (lf 3391859) (lf 8486529180390187106332)) (node (node (lf 1368229) (lf 1080987064327864416) (lf 1368229) (lf 1368229)) (lf 15369789603) (lf 12214681654) (lf 1008905279020564532)) (node (node (lf 30239992635415) (lf 828743704423596040) (lf 30239992635415) (lf 30239992635415)) (lf 811059) (lf 15436071014) (lf 1026920779055136822))) (node (node (node (lf 1187975) (lf 105561572720704) (lf 1187975) (lf 1187975)) (node (lf 1468229559387750471) (lf 7231979443291280621590) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 3178801) (lf 1035913683047759900)) (node (node (lf 1286173) (lf 123152416637004) (lf 1286173) (lf 1286173)) (lf 12618104422856248672326) (lf 3473791) (lf 963864884029112364)) (node (node (lf 20133052461) (lf 1130485978969063432) (lf 20133052461) (lf 20133052461)) (lf 13208400242012121219110) (lf 105562176700480) (lf 1026920777309962294)) (node (node (lf 12416639129) (lf 999900281473581064) (lf 12416639129) (lf 12416639129)) (lf 8121147495) (lf 8412526029114077249560) (lf 105560230330426))) (node (node (node (lf 10403094675) (lf 105561572851776) (lf 10403094675) (lf 10403094675)) (node (lf 1477224663142154248) (lf 891813893100847152) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 3473729) (lf 8265042150715703230492)) (node (node (lf 123158188458128) (lf 1080981565830021206) (lf 123158188458128) (lf 123158188458128)) (lf 2039961) (lf 1080947482513244184) (lf 9150611975841031946284)) (node (node (lf 62126769446957) (lf 138000521707568) (lf 62126769446957) (lf 62126769446957)) (lf 1974473) (lf 123154362794060) (lf 8265042165009354391606)) (node (node (lf 12685058205) (lf 747678911399510036) (lf 12685058205) (lf 12685058205)) (lf 25233924214) (lf 83568924131352) (lf 136347495530554)))) (node (node (node (node (lf 1335443) (lf 126452293746746) (lf 1335443) (lf 1335443)) (node (lf 17248559295) (lf 936856484028481604) (lf 17248559295) (lf 17248559295)) (lf 1157561459784024256) (lf 7895981168451274506268)) (node (node (lf 47832447000599) (lf 8855446071655795523656) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040714443) (lf 936859786455679046) (lf 16040714443) (lf 16040714443)) (lf 3457383) (lf 1008892084881145884)) (node (node (lf 125906229502117) (lf 1080990361923141722) (lf 125906229502117) (lf 125906229502117)) (lf 1843297) (lf 125356405981236) (lf 98964502691892)) (node (node (lf 169328347856932) (lf 138002669584464) (lf 169328347856932) (lf 169328347856932)) (lf 131407076245678) (lf 126458870415456) (lf 963870384271835190))) (node (node (node (lf 1368199) (lf 1035933474257207360) (lf 1368199) (lf 1368199)) (node (lf 8338874188302428700867) (lf 8191291198819703324692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3408153) (lf 819740900128636956)) (node (node (lf 84122774184073) (lf 1080981565829988428) (lf 84122774184073) (lf 84122774184073)) (lf 1761491) (lf 3424633) (lf 1116978477548781596)) (node (node (lf 1450149) (lf 1080989263351119972) (lf 1450149) (lf 1450149)) (lf 1876069) (lf 12885426234) (lf 98964502839348)) (node (node (lf 105015777091751) (lf 8191020976244990836744) (lf 105015777091751) (lf 105015777091751)) (lf 2023651) (lf 136348502573176) (lf 1035927978309894198))) (node (node (node (lf 1695879) (lf 8855446067257749012544) (lf 1695879) (lf 1695879)) (node (lf 7896134315035445444742) (lf 12349423770) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 3522869) (lf 864776895462899740)) (node (node (lf 12684861589) (lf 125351439925324) (lf 12684861589) (lf 12684861589)) (lf 14430036119) (lf 13422878792) (lf 94566456180780)) (node (node (lf 6936768500368374268044) (lf 138002266390536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16577781959) (lf 131954281152576) (lf 1116992771199549494)) (node (node (lf 12416622745) (lf 7674701293364533772296) (lf 12416622745) (lf 12416622745)) (lf 8523800663) (lf 819738702179123224) (lf 109957203165242))) (node (node (node (lf 12013723795) (lf 963880277192048712) (lf 12013723795) (lf 12013723795)) (node (lf 14027399367) (lf 891820490707484740) (lf 14027399367) (lf 14027399367)) (lf 3162439) (lf 900805695837372444)) (node (node (lf 15235113123) (lf 1026938369899003990) (lf 15235113123) (lf 15235113123)) (lf 794715) (lf 900805696441352220) (lf 1116987274044571692)) (node (node (lf 12953460909) (lf 138001998102598) (lf 12953460909) (lf 12953460909)) (lf 199018987479138) (lf 15435874380) (lf 9150485880549023481910)) (node (node (lf 69823350956091) (lf 882786900220870676) (lf 69823350956091) (lf 69823350956091)) (lf 2039993) (lf 1116976278525280280) (lf 1080981565829988410)))) (node (node (node (node (lf 9463472261) (lf 1117024657037197370) (lf 9463472261) (lf 9463472261)) (node (lf 141300197695665) (lf 7674593213570546450452) (lf 141300197695665) (lf 141300197695665)) (lf 3482023) (lf 6715425576528734748700)) (node (node (lf 118209782145171) (lf 1035937872572366920) (lf 118209782145171) (lf 118209782145171)) (lf 53331750395977) (lf 3285391) (lf 1080949679992815644)) (node (node (lf 19730448423) (lf 136347495776346) (lf 19730448423) (lf 19730448423)) (lf 1843423) (lf 98965107228724) (lf 8412580087702768582708)) (node (node (lf 103916265447573) (lf 675616919046504456) (lf 103916265447573) (lf 103916265447573)) (lf 202317723467824) (lf 15301689444) (lf 8412724203990356328502))) (node (node (node (lf 17717329929) (lf 105561572606016) (lf 17717329929) (lf 17717329929)) (node (lf 13490495683) (lf 8191102048734865047574) (lf 13490495683) (lf 13490495683)) (lf 3195173) (lf 819740901202378780)) (node (node (lf 12416393365) (lf 125351037190220) (lf 12416393365) (lf 12416393365)) (lf 14430134419) (lf 3539321) (lf 819749694074175532)) (node (node (lf 1450121) (lf 9150666050922397696102) (lf 1450121) (lf 1450121)) (lf 195719848296484) (lf 737338) (lf 1080962874132348980)) (node (node (lf 9076653869361651925158) (lf 7231799291609604079624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2056403) (lf 8264843990133075312664) (lf 1080963974583681078))) (node (node (node (lf 1187981) (lf 8855464081656258527296) (lf 1187981) (lf 1187981)) (node (lf 8486466157489704943750) (lf 855785095410728998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3359035) (lf 8412580074508629049372)) (node (node (lf 12953297041) (lf 1080990361923141708) (lf 12953297041) (lf 12953297041)) (lf 2040023) (lf 15436144742) (lf 900814491930394668)) (node (node (lf 8707709976289488437388) (lf 16845979788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 9076870067985174806694) (lf 109960223211592) (lf 8265006136212335362102)) (node (node (lf 172627486793778) (lf 8191237149027105013768) (lf 172627486793778) (lf 172627486793778)) (lf 7986667575) (lf 864774698452910104) (lf 109959619084346))) (node (node (node (lf 29139004497941) (lf 1080973869248512072) (lf 29139004497941) (lf 29139004497941)) (node (lf 1712329) (lf 999907981276201030) (lf 1712329) (lf 1712329)) (lf 3359063) (lf 1026906483658948636)) (node (node (lf 1315106070263595045) (lf 1080981565830152278) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 794653) (lf 126454307012636) (lf 7896026217641687826484)) (node (node (lf 16174817457) (lf 138000119152678) (lf 16174817457) (lf 16174817457)) (lf 15906676909) (lf 1008923973335646294) (lf 1008906378532192310)) (node (node (lf 12886466742) (lf 999880490532716564) (lf 12886466742) (lf 12886466742)) (lf 2105533) (lf 1080947480969560088) (lf 8456454202)))) (node (node (node (node (lf 10000375941) (lf 8265042170506912530496) (lf 10000375941) (lf 10000375941)) (node (lf 13624713411) (lf 891813891221798932) (lf 13624713411) (lf 13624713411)) (lf 3178761) (lf 7896017197248293535772)) (node (node (lf 963870386017198214) (lf 1080973869248757832) (lf 963870386017198214) (lf 963870386017198214)) (lf 132506252353681) (lf 3457393) (lf 1008892085552283676)) (node (node (lf 12282290339) (lf 1026943868799320160) (lf 12282290339) (lf 12282290339)) (lf 6913040483) (lf 963870384875814966) (lf 864790092957876276)) (node (node (lf 828761849185206420) (lf 936825697434468360) (lf 828761849185206420) (lf 828761849185206420)) (lf 17248952529) (lf 15435907174) (lf 1008906380545622070))) (node (node (node (lf 85771571798148) (lf 9150548936441364922432) (lf 85771571798148) (lf 85771571798148)) (node (lf 1026930679425286276) (lf 891813891356016662) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3211559) (lf 85767007715356)) (node (node (lf 1515673) (lf 136347495645260) (lf 1515673) (lf 1515673)) (lf 14094467220) (lf 3359103) (lf 819749697295401004)) (node (node (lf 11678351531) (lf 136347898544234) (lf 11678351531) (lf 11678351531)) (lf 1892455) (lf 16107044922) (lf 100060658876470)) (node (node (lf 106115288719541) (lf 855785093397463048) (lf 106115288719541) (lf 106115288719541)) (lf 1728691) (lf 8412490000317058220056) (lf 105559156588602))) (node (node (node (lf 1450129) (lf 9150620994035402981440) (lf 1450129) (lf 1450129)) (node (lf 44535120453641) (lf 8781505954281794551846) (lf 44535120453641) (lf 44535120453641)) (lf 3277119) (lf 864776898818342940)) (node (node (lf 105563586494608) (lf 136347495776332) (lf 105563586494608) (lf 105563586494608)) (lf 2040033) (lf 963853892201398296) (lf 94566456328236)) (node (node (lf 16040452267) (lf 138002266505238) (lf 16040452267) (lf 16040452267)) (lf 1892553) (lf 1117002667811340360) (lf 8855301946572114755638)) (node (node (lf 12953559221) (lf 8191291192222633558024) (lf 12953559221) (lf 12953559221)) (lf 16577781943) (lf 8265042148516679974936) (lf 125351037075514))) (node (node (node (lf 12147925139) (lf 8486466154184659615816) (lf 12147925139) (lf 12147925139)) (node (lf 13826089154) (lf 7305793463174249873470) (lf 13826089154) (lf 13826089154)) (lf 3440993) (lf 1116978477548535836)) (node (node (lf 15369281699) (lf 1080981566769725526) (lf 15369281699) (lf 15369281699)) (lf 53332690034775) (lf 11543199788) (lf 864790088797077556)) (node (node (lf 3959857203) (lf 138000521838640) (lf 3959857203) (lf 3959857203)) (lf 69826572574827) (lf 15033172058) (lf 1080963973643862070)) (node (node (lf 175926223028272) (lf 891795198987255830) (lf 175926223028272) (lf 175926223028272)) (lf 1720444884563640414) (lf 1035911484293300248) (lf 123153758814266))))))
set_option maxRecDepth 524288 in
private def p15823 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf0225dc1e7033512c605f80e689532bb408b44a58306066a250c26d04a1084610883fa892b000401f448f82fe075a1cfc39f07360fea243c04903f1004e009823e8903031c03c415386360fea0a7c15307f2053a214c0570081088e007806f033a044a110c46904010536111822107810086010814d0081007e00f842883770b3c12741b5836a0ecc0dd441187961042229c4b108a510c6258843088d712c42434445897a111221cc4a9087111a62358468889f11ac2274475890211d2246c4a109291226250848e88e71284239447d894212221d5c4c1075511e6260848c887711f421d4437897610da1d5c4a507550bee23c82fa928700945604123805e048a128c03104a102660168098813f00b404f40a1805a028201cc02b00710276016809c813700b404d42538062094a12ac03104a9093e018824e921b08945584275803a09d23aac02f152916b603389468947019c4a2449780ce250a221c067129910a606683b487e307840a843b7802e015401f43b580ae00fa1d6c319054d095e018825685270e04486420982b203044ab41af80ce252a0acc96900ce04e44a44155892e10a2033c06702aa08240d7415582b20554581806682b3019c0ac816109450826578806682b3019c4b880b115ce2bdc033415580ce0ee41d6815903f207ec10489550371019e03385ad12d5019e3aa806701d625944c580c480cf1d5455f815512de25e457380c500ce110a0aac75507e22afc1dc83ad076e055457380c5037a004413f829305060a344b0897d1326264416881a907fa0b143c7415587e225d44b18155076a09fc10f896d04ba25fa1f8c28f0f7e0fc23aac75501d62612221c95d088625623aac97115ce0314033897b12be256c221c1a9014a110a149c293051a0144251429384820314008829504fa0a4a1dac28d12ea258c1a18241075a0ed41ab897307fa169a251c971130a2b940624203840611a423584a315311d0e3a18754931b071c0db405f80be03824c5c01104f90a1e143830c908f06940fd47f784fe003402947bf82be050c009828f04fd07d61fe81f48f2b022415f44a7897a129c1d547438e8607b40f887f68eab1d5442381f30f7d110e3ca847d0886045a3cac42500691d0e3ca81ef0e85117e24b845e930f05640fd498382b207e24bbc1ef03fd259e2618459897a1162232c4af08c903ae075815b0285115e5658456895f12c4257495595ce25a24a7c17f032116b6060895488c307fc2308456824b04940db459f95aa063a201c3cf0606100a25fc17f031d12e61e28afc8197019c06580c28163058c0ac80b0888f06040f981d8887b015c25c441d898212fc56d441182fe076420e845687e7015457c416b80ce0312058c1af016205ac57b815d12ed05ae05881af15ee01440ae816b07e309fc00880c512c905ae4c58aff0b3e261c4b3894f157e260c0b583f102d207f44c043f1888e104421e8117034a2ba20b5c3f307e20e844c7839102d6111c208843d02320e0c2d64983828a2bac4c2494f8272253a4bfcaf50231253e4c38aff035e260c4a7897f131a046457a825f131e082c4c0498396022bba2cfc0b1035e2c1457d8987076a0eb455f835703f205744bb89830686167a57dcafb13092c16105898b160706bc0588af71603014413d4aff83a6071c0fb4afd95aa0fa257dc15d15ef0ee41d68aef037207ea4bfc97b0686263213ccaf7074105564b1897106862afc4b7413f9542120a058c1af15ce02c44b2815d027e25fc0aa40b184f200b457d815d027e050c0aa800500aa02c257dcae712c92be600b803c816302c401c427995ce09e40aa8aeb12c909e60d78ae704f225fc4b24af7850609ea57ac43d0822107c01b497f82ba04fc0fd814b036204ea4b3c96712fe03140ae8ae5801e050a4c0c0610632039a0d7c1af02aa2bac4c041af82c207ec0d780c112d112e60668ae4885712e4215498182562602576caed0879261e4c38975018303240604af3897210f24c3c98715e205561fa83f302aa055c0ae80e9028511be25c846e95e3056410681f895df082c0fc498795d6261a216c42d092e1102576c4b9083d109e25d84268827104c2214491897a1242575c15d027d2ba610581f695cf01b40624ae5803e00f224fc04903f5105e20b849e95c7042c55e4aa3878a2a8a22ac16303f1106e20d845495c32b3456fc41d097d2b761e383e695b70f142014ac39586115a56cc17f15af0fac0c88ad5895a113625e844c883b107425583ea858f0f4c12182c695a7060c0ce4ad180ea0642567c3c507d5118620e8460959b0f442014acb883a11841004ac988c211462608450958f12fc260844a958b05f40c84433811e06aa20cc41908652b0e26084aa882b105422981aa88ef130423b432d801e004419642c987ae023c164413d82ba04f2154c4bf09821262150c2a100960aa2560c19500d2023255fc28b044a09fa55ec1c91577077c0cd4ab983c20fea55bc04b01c12ad624b842c9567013c00a4ab180620a2c1274aaf851a09fa13ac059005602f413a803888f712e423d4aad8222040c00a4aab83d20fea554c3e906662a9e2568485897a1212552c3c506ae0dec551c3e9080212ac550c4c1097d2a7e1e483ea953b0f2c1f54a9b85620acc00a4a9982ce0e5a54bc18103da075a54ac0eb02b6048a549c24304c5) (q (ReplayFast.packedGroup 6 0x2c7c54442b989660fb2108c2590156097412f82b904220cec1f782eb005a10c418c8a4a8863084421880b885730964055825d04be0ae405d833b8422097405580b9005a10c451e421184be0974055825904220ae6513821786322c2a108c25f04ba02ac12c821114e20b4c2244211809e011c16982a2815711fc05f8259001a000415e823f017215dc0278047005a0844055825f06c20a942188a12815711fc1f7825904220004006823f067200ac15e84a30aee02e401689a1058a02ac2b18259009e011c01582a50af20a644d6421180020964006823f067211fc1f7802b057a128c15c857701720bf4027804d008e00c401682d305a20a8c1ee83e1067607541088361071a135c4d689a51362085c1c885a089af00bc12f8a1714620d0c26b433b81720bf4018802d04b2003400082b905a20ecc15e82d3047e0cec58681a0842f00bc01589a3068626c2108c217042102ae05f81fd05a6137c055857a8b1b164416985788aef0af4027803115fe28a22b3c3810689134e018802d07760ebc16844b186322c9223fc47f005606bc12c80b9006200b415e8a1f14220c641cf82d9086111fe018802b057a269c50f825f144110c616284d2883b013c006827f04110c4e20e8ace819f2c641fd40b7816e00240008197019e0232186c37507f504d61e58afd158902e605c8319062604d40158431061a277c12d82bd13ad0c3618680b888630c4c01580310172276c186c04f05a60c32189c0b900620c4c130825d06320c5c5484313826a02e418b831304be0af418ac31915190c4e01882bd151502ae05583ec817302e426a413581720964018800d000204d41898a2b144a0c542b3823f05320d842c84315826a00c418b8a2c862700c409a8a2d062a02e409a829504b2013c02382a706b616342168593078e0f9c25984ab08e611dc1318231057e0aac15782c70aed04d609a80b904b20c4c585825f008e00bc0168a131442285c21880e70416071451181a90a4110c60e98168862704d412f8317063228ba09ac0b9026a0b4c26a40ab896a10640554135805626bc12c8135062e2c8a184c3e7075612aa09ac2e100562c4c4d740b984b2013c023802b061e134409a80b9054626b205cc30f026a10b4268831308fe10c405584af07da02e4274413589a2096459481350612097415e8b0b089302ec02380e1019a283a184c04f00622c2c1848a9088730bdc27c41fd82d22c344ad413589a209640278047006204d41518a2a826b2ca42688259001a000412e8b0b144e04d411f4169808e12c209ac047065e0cec50a8b2d028a03e421c84370892108409a8a1b02d200d40fe8b14965b011c000804113e92cae05f8b0c9653134412c804f008e2ca41518a2096530af4018825909a22c2c53a8b2784ba29c2592c259161512560238494964710b41754b21878a0ffa56dc1ef15b52c7e027800d04fd2c76226818e8adb158c121856c96370c7c1984aa7954e0fb2268c29709a12c6619c823e962f011c58ac0a301cd2c4e027830a9623134c16c84ca961f29bc4e14b07960e1482584c02b138128960188b0904be09845124b09806200ac4d5825b135110b61f7842d009e0b5c171830b161215662ac82ef0aad2c26584802b04be271a583c29d0a5129be12f826114dd29ee1bb83fa89c7138c14e84e6885b013c5838a7a823b04742168092948302945204a7b87de0b8c5858a7a961b011c07381e301c12c2e027804705450e7e02380e701c2078c027839f054d2c260188a76960f0b5c1854b0583fe2c0e23484c896031554047851a959300bc0168183037101565648200802f005c02a803885230a44128438f809601241c74aff843e09fa056c0ad01352bee4a683ec95f312b4242833095ef0abc1f083c09573103455c4af586420cc2578c233066114ee190853b06d92bbe0c3807f03412bb61be832306d92ba60f8820095cf008c0224a73843605941ca49c994e6272412e8a7895cb04140a74ae1820a068a56ac29907252b2e0fd821a9583023c5214ab195421002553c4ad089a253a54ac17d00ee0642262c1d303920232246c1f3154510ce256844d097d0f5e1eb843288bb105c1c9441b83ba0dbc246845c882b0c8419941ab882a1312077c1ab083612da076c0ed01de0f02250c21d0941299e1e68400930f299c4c38a688037006c01c441d883a12aa4c9c3211551264619b898f954e0fa24c5c321066926161ca8417096525f64a68a9c92f70c7c19187a292f3018402b89f492eb0574029497380e603124b8c259054525be0148014817b016405e803892db0ca41ef83c0928f012c024838a8a970a2c2a545a78306079c0ce45a583e62b822c7c31f06650d1e1a384790905066e082819a8397020c0e5819c8adf0dfc20044f792aa13dc16f85a48a970894128453b866211ac24944f789ee15ba0edc1ef03b513de2d384ad128e163c22c82f909ee152c29d496b8396068a4b4c1df0216068a4b2c40907f5169e56785a692c7077c1fd49618306067a4afc1df03390dc61bf83708a97169c0ed81ef01b2152a4aec4ad07d5256e20583fa92b30c9c192801492ab251c2c7494d88ca08024a5c0890341051e0b38146929305fc0ee494785ea15ba4a2c4af092513060b7821a88e30c841b9441388e2104c08c44bd80ae014a135c21d04d6093a114c229044e) (ReplayFast.packedGroup 6 0x242600584dc864f0f141e583c70f5d03fe19380ff0679241e0058558851b0a3457f4905853a2a6202bc0d300ae039a481c2f505de1dd2466c2f11209232e5638190918f0dfc590489f85560ea444f445d89660a6422e48c3860a2c8245fc985159d227e56882be8f231e4417887769133238417c86b0908303cc1e28840912f0f141e587b290832b3c55484ad074e2c7234fc69f05ea0bbc45d469f92060bc446345798d3e0bdc2bc469f918e0be434f482b83e2100a393c72705e20bbc4654727920e0bd445f46a587be0cac1e046a38d460bbc17a88c08d47233417889088d371a6c41582f110811a6e17782f5105119fe11882be8cab0b842f8446b88d60db2311c3dd078116b62d6867f05ea1a8a2d6c2f905ee232a2d0c5a105ea0bdc33b45a58b4a20ac17c86548b4b0bd417b864e8b43230c17c869a8b3f167c46682f90d49167e17a82f70d01164e48f82f511a516462c8872705f2188a2c8c2f505ee1872066c375019916364c78af48af30bbc34a449387060f341ff430982fa0c22235c49308d6163a2bbc30307fd15b612183eb096612241a243d582fa0f541d5456786460e0c20e456582ee086a2adc3df0371136626c8a9c89c3138438f4543852a0dec1d0452181e6142e0be818e86db0c8c1c1836c89c30e0c38c428385060a3c1d042218442132226cc17d0b3d135e1f38acf07920f2c3c744d383da25f2268c00b0ac11336005855e8973002c2a144b183e225f2251c00b0ab50a4600780110522050a24ac3d103e21002240c323078e0c2223fc1ef159e2b0c24744498972253a10cc3c704322bb221fc59f07d910de147838a88630f341c083fe88570dfc1c18898884f0dfc1c1892088430e0c551441d84860d121f7c37f019d052e0a5889e873f0dfc55143898702299a066c17301990e1e005850a870b002c277434786fe123219dc96708010ce61e885a484470194111431b879a159a0e5c1df03950c560f88acc861b07244b442a585de0bd42b242a3929214e2148c05104fd09a61a1897e843325141f54217851e057c1c4421387a60f241e789388423052c44e837d1141052e1c0837f112d03461958014819f0f1410c40cd88160e82064c34d052102ee0f48409061902e61c28051070d02ae18f858f07020d1a048c437087d019e0708ab901bd01061e3831f15f20fa2005c02d0056019c2d680bb001609640068001008202ac10b80cf012102ae05d8b2b00830c64033800b04b200340008091163200b4033802b0b5a0b84023831b07f6010455c81e901bd010603380ab005a00ac0208996815709640058067012202ec12f800d00020c6c58c802d005616b41fd8213019a2802048c02d0172097412f8a4a80cf002c0a5821104ba097c033831701920c52033c00b0422052c03380a501a201d412c80ab012103260338211014a002c16280c88423019c00580bb01a2052c108831904d2096c027802b001a09fc4ea4269809e00ac006827f13b908461f7825905d601d4055409181220baa0a5c0d100ce052c05284ca8297096405d841d042e0fbc108823101a2002c015826908e612cc0a5831713be0b1416983ed0af5052e006800102950246048842c84332b7c1ff42118016034405d821105a60c3c12c800d000208fc1b083590ada0a642c682430b41084612c800d000210740a5cb0d019f033c10c816881a302fc05dc067017600ac0058259005a03444d9825f042e2902068c06701760294068802b0176028c0d7800b04b22c2412d89c506320e7a068c0bb00ce02940518259008e052c58b80df063600ac0d7800d000208fc19c83fb01a226620a5c02b0176019c0528259042e27140068001042208fc19c814a842300ac05d8067014a036424a8998829702ec0518b0d005606bc4ad802f005602ec03380a5137a028c0d7802d161a0fec10781b5137e06a458340c985a60b8426f40bb805602ec01689b3001603241628b10827b0b8406f40c9817600ac25889c5005e00b44e3831709a210b42c9813d0a4206d40f580c8827b10b42c9802b005a26cc01789bd035203261898594817700d421084b100ce002c12f84270422282a048c2c509bd002e033802d0062032451f80bb014a0e6c06480bb00ce00b40188a3f014a0a8c0f5842b012206944c38031005e00ac005816514c6281c09d814b02790a8e0168031147e00bc52c81b514d206a42664211808e0004240803e8193019c05d8031005a084405289ff092a00b401880c91465084605f84ca83fb136417984e082a7059c10240cd808e02fc0b480df063603441fd4041808e000402040bb805600c4027800d04fe276205bc3bb057d019e12c804f008e054c151806681570abc15f406780ce02ac018802b016e270c4e0825b138902de033802b015602dc05d8153008e038406681fd133e096c4cd41fd806200ac4ce415380ce02ac018802b02a626ac00f899c82a700ac0a989a9003e266a0a9c31904b600ac05b801f133d02e6016802b136e096c4dc40b7805628944d6406780ce0c640278067008e25c2033c2a5067609841088067015602e417e8259006200b453a8a2b01760fbc09880b705d60aec26982d1067a0f740fe836a816f019c05b81528737107c01a42a5867609841088259054a00c41cd8b1f151d0a96027804700620034152827f151d0cee05582110062))) (q (q (ReplayFast.packedGroup 6 0x20c0d143158112169a181c38109190bfe1c0858f027e12140f5849b14e50ba61bf8968859307ac51041bd83be06f2161c2990ce904fe1c4813f0b1d081e0df8ad2837b06fc25241ab87a206ac5664169841e081c1fd40bf85fe1354018802f005a0ba41c68a9f09562a8405f85170606100c06781eb06f605a428181bd077a0d5c28884930a2505a605f84d505d20e3428b8a6709b60c0c54f84ab08ee10b41d482c8817f0e341748315017e0ba41c682ff062a0d040b484d5153e12ac55083e5009e0c2c1758a69060610c416183670a5105a61f081c502d10f8600583e085872a7c2558aa1095a11341e48031005e00b41818403019e07ac1bd81bd02f60b0c1a189db149a132c052819086830ba41c6831509aa2a7c2558aa102fa0ffc415844b08590b0e018802f005a298451b834105860eaa225c1d30b0d10b617484d5071a0c0c54f84ab1542002c1f2804f061600c4016802b05d610b41af84e508620d9c273442d953e12ac18184510792023c0d689bb149a292c4bf43ff94d2135218ac4d5153e12ac550804f06160ffc18a8a6887ff1354027830b14d22a7c2558aa1001600c4017802d0606100c53b8a5d03d6292c0da83e193c2149218ac02f06060c54201438d8ac61352174c2e9085a15ea174c4d505d228f428a42e989aa002c51882e9071a13541f085ae871b0ffc174804f06160bfc26a802d085a28ac2968b17071a112c0e28a42889700ac05281c5138d0e362d783cf006200bc0168a2d14320e3410584df037910b62ba842c87ff13541ff84b914550ffe174807505fe1354018802f005a10b42d78515079e0f842968541129e112c550840307fe07ac1bd81bd077a0d5c2d184930b51137e018802f077a15044a7844b15420ffc1bd834306ae168a1f0c51502fa023c2d583d9879e06ac201438d805a0e34560852c871b14542d7802f005a06d40dc81eb02f6232c20142e987b20e3426a842d05d228ca1ecc4d509d2137c21643159482297217fc31505fe10b42a384cc85ff0c5426a82ff07c20f6425cc00b145d0f862bd82d509990bfe18a84d505820bfc515438d85ca133217fc4d505820bfc005855f05d215f218ac2ff071a12e418a82d50a890c5617f838d062a13541818550871b13541e183eb096e11a410082f50b0a15cc28e83e10a6a0e322b9c4d5062a0c0c2b9458587860fac25b84690402002c0f685310a8f0bfc02382e501cd0c562c284d505fe0c542a383c307d612dc2348201005e00b40f581c703690c560058585062a0b9428d431594e20f0c1f584ab1542002c2c2831505ca1582538c58505fe161e17284b88a6b07bc29a458585fe15f602380e68a8f0bbc2a3438d87c215f217fc4d514d20bfc26a838d0b0a0bbc005835f0aad161606782ef0b0a0e0c2c349e186be146a278c2f705ea13c24edc0310056276c1a189e0945305f450942ff89aa28a417f456385ea158a534c2f50ae5299e172838694b30dec0674a4b8686033a520c02d0352290a51ec42d0606145a2bac4d505ff0bfc18183010ae928ce005855e89bf13ac18184de871b28a426a800b071a28c62168a2f85c6157e2aa83030ac10e36514838d038a002c2af835f07c516ae0f98540871b002c2af8a290af61354027804d005a0d9c2d5830b0b5e28ac52182e509d2023c29683df0b460e341c08a7c945716bc181857a9453002c16a8558944f05fc1d54a25889a05fc44f83aa943712b41188a1a807f00fc0ab42bb87820aec0d04a2387be2b22510c165043502de1bb80b70679287e076814281570f3405540ad80ca02b200cc0190071286e2428336833707940cd4a1783ca0fea50ac17f142701dc56b4a118c6e283e17c877c93b30c045664095812a06e2491c23d124523d64ec886c8427084c47a4a0b871e0e8203dc11100f525b60c1896c8fbb282c3f882f10fb9282e17782f50fb5281e0f881ef0d6d28060f686fc93ff01b404c49df82ba050a4eec09b037101ee0f3807a93b3206c0f687b88e3707bc1004283850609ea077c3c501de2b3a03dcaad136201ea035c06b0e3501ee03d819c93af07bc39e49d583da20524e1c21d136126f60dc89b980e20f024dbc07b002926c60c281870029248e0f382390112165238dc7c903e61d822cacaef0342061400a44e189c21c6a2c5c08903450bfe2ca858b05fe15f2488c2ad060a0b1a202c40514ce244418089228e9f0a64549406b83e207bc3a7406980d201ac1e0478d878a1e32219c433159d26be0f7838891eb0f1c47a49ad86fe26ae0f88aa293531d742eb808f1075222643a82f11111269e1908af0934b238c48ec2f11239268e1e283c911fd26861e283cb0f6d267e18288c68e6b0bc439645f985e21cd22f7c5f905e217ba129c21d04a51fde14787f6933b10341bc8962933703cc21fc43f074e0ae24ccc1f103fd265e1188040883b0df420e478d879e0f443c6498f960610024c3c3dd0782034619480d08d4b1a9400a42b985720cca2b2c40b0ac911f607e810900290ad615a896c857311f415c430987960c2224ccab1093124860b38b04884f109c490892692e302240ce496986420dba101c167040510be226842e92cf08a412b495b86f20fea48fc3c9123d119e20b8466917f0dfc45f49458852249601180d2872b059c1ca492186fa2492214c42901a5247e191837d0ad9) (ReplayFast.packedGroup 6 0xf9c50d843888df049c26d446585ea1f2a22bc18503950d461e4835088732a6c15f422b845625b21d0c2f505f213ca14fc29f07410eb628b89be854f0794570426f875a19f417b88c880c7018c153426d84de09b2217c1c10b4d0f861df82b1056611f404c422184420e22112c22506ad09de12183d307ee0fe4241848b08f211d413b854315250f061f082d30781104e0f68457152d100e0f6820087c3104c2018aa707c110962af87d688270b4c0f481e50b21100e16981e503d2164416c8403082607a417782f50ce5107e17a867888270bdc201c2d303d2100c2fa82f30b6d100e0f482d300ee1a3c178867487c307a4169851085b70b6c10043d987b2194c178864e87b30bcc17c8828879f280438743c185ae07a42d643ad85ea0be4350439194d629941c88a6c81d704a4075814e873716a42d1439987660ee41df8a1e86ab07cc2014353864212921a8c3cb078a1e3a1a2c3cf0aed05ce0b983e084270f941094343831226f219bc3c90ad9088e001822284270f14109421d843a15ca185cb0f14e90b6e2328ace859f0dd455542c183da0a2a15bc08f02b50a3e04781f303020f62145c18107ad0a264c283e8850f096c13b42858bf21caa13ec31f15e1091e1238a9e84ef0c7c1a24271878e01041188add095a2894255426f84de24dc1c1893a84df0dfc1c0893284db24e44a0837d127d09462068962849f12641c9424b82760584091418f8302129a079c0f3090a11340c7833284932b3c123c4b708d21c6a122c1ef080508b601889c2844b08a4127421783da07cc412420b830625b4352410f92b2043c050420783ca043c2ca41c380ee029c2178ac4837729641ab41b38eae0bd43a941a5845a09f20aec1df12d500960ef81bd004a081a040c183038602040cf415b87da029c20c84b482870f141e482d311d504960f281050925046e0ef8183037a06fc092821a81df2adc18540b58486298a058c37d0725028e05881f881430ddc19e409983ce252a049c37f15a901ce0f98181011e03ba036c2bf04620cda030c43909a9014e0ef8206801f003c029820b13d5014e007848700a5003e4f9800f13c627b4029826d132a25e42d589e70352045c030844115e627bc55a841f04e6024c31182c10735018625480a2801f01cc03680730582026420f846f048a026420f800f13ce01cc160826d132a097c4fa806101410266136899500a6050c4bc400f801e02d40d98098814311bc029826d132a091c12f897880e7003c039406d859e27c2029c0a113ea01b44f880310b56279c1368995001e27a402989ef04c2028c4bf841f067e2bcc4f9854b044a045c14581a512ea27b40d489e305b60262029c9e900da27c401885ab13ce09b44ca89f3051625d402989ed02360cfc0ad897f04b2243208dc06d13e227cc14584a08147098401b40a193e601b44f8824b067e09dc2d5806d13e202844f689e7121a0b0431782cf13c5028603689f1050a00c44ba89e880e702d404d406d8b56279c03989f500c209b44ca800f02ba01b416080a101360694051811a80c30d0c030406d80e627d42d589e700da01820aec07313ea0574030c06113f105762d589e713c601cc4fa806d05820b1414389f680e709042d589e704da26542d7807304be27e44bf833f13d2057c02984cf13e60d9c10b414384be00da08ec43b084901ce4f889e7051e01cc4fc406180c20e6414481ba8193087406440b38166026a039c26d06a9003e00789f700220d4a007c00f0b56279a036c3430239003e03689e300e627c4162800f023a0d0c4fc89e902be050a08ec413049101ce08e807306a2279a039c06d13c601cc0d489ed02ba211c039415d82ba27a208ec011023a09c4128407380e6047614589f280e700441388251067e093c15b82c100da278c4a8811d13ca279c039826e80db01b44f243558c2209a44ca4353955e27ca137c35306aa0f02125c26f0a9506ee13b83ac82b70cfc02882c1049606ec4f1862f13ce056c4f4462f835204720ddc24d037501be03789b8829b05344b7428f851e27ca311c05912f2265401b861184be096c4ca827513dd06ce0d989ea873724344f8411b82362bcc1cd45af84be09a22d5c12b13d502d605a89ea84db04e44f540c984da0322281c2f3116d101620083c5080911861ba81710a0501ae03585a308c2010447a446188c2203c0f687ae8b471e9c42d81ed100d01ae03585a3008216a62d4875903e61f0a2d4c1f103de1d1a2d1c46103e207bc3a44587940e1b0c0f686ce8b0b01ac47a45758eae07cc3e04573844e0afa2b2c6f90d7a03cc3cb456383de07c43a2405d80ba00622afc1f113ad15463b982f90c59151e44982f510f515163b282f90c51150615786228a6b11a44bb452583862582225c1670895145e0528a1c89830784260451387921632288c5110fe20bdc320451185e60bbc321450383ca04140a844e583de263c38d44df82420daa26dc35706d5063e1d3818e899707242b244b986420fa425684ab094b16341188a2480270014009449b85e219c21b7c37f06dd124e0e084a4891b06741fa83c088c321843e281f30eb5112e54b81ed08c10ea61d482ca88630bc430843ff80060ffa216c18103b10ffe008823e87f718bc178862a84af01b404d42258516089412b43f1802e04ea1f0c37507e10e36032809c8683)) (q (ReplayFast.packedGroup 6 0x79c0ae819d046f08ec11b806c8a3b0bd439f45178ffe0bd43f444bb8be222cc16087e8805b021408480fd005902160f384bb03460214036402d83ce00b4036819c899b133428b451b888e1ef228bc62b05ea18c228ac383135513e61e483cb0f0d040e31a82f90ef5011e081804689eb0f940d544f389e619f4178869689e70be417988bc89e30be425888e289df20cc17c865c89db1d3423f87b689d71e9440184d310ad13a63bf82f90c71139e39682f90c49138e11c81850821074e0e983ea89bb0bd43bf446182160d02030c06108c21efc10444d58c3a0bc431044d185f20bcc3ba44cd85ee0be43bb44cb8f060be431d44c590b612f622387c2895f1d643d382490e8d12a631982f70f2d115e22b87f889471e5c17a8778894318cc17c8778893f213c3ce84d30ff9127642d84d3100d11f6269880088eb1c5417a871088cf0f9417544658216124a21cc2f305f222e220fc41f08711176178891288af0bd43ef44398d3a0be4462441f85ee107a219c2af05a110be03281b883631cbc17a873880cb060c0d8809b00ca0672208c08b08210e1e1c38848885b0bdc3314425860a2b6a20ec2f30bed104603f8014838f1a441788676814b0f7c09081c7012a0204052418985e6210a04ac18901290f8603e8014870f0bd4416438590aa15bc42d43098306014c184806503710d0e1a189dc810304240404309809e06f2144c87504e30be4336423f8c160be436a4217893e038210ac1df0995072e0e98ace8357072c3b788a5111a1f540c081f305de224416982e1110617940478305035507f60f9841083a712b422c8446839708540e981cb03fa07cc33782f910f508562a281d383a6072c10a83cb07ce12b422c844701b2151a10ac1d3039608540fec3cb07ce12b422c842c83a707f406c81d283fb085410b41cb83fa08fc06c81ca847f1f5c39e8215047e1f3a134c1c9054d08fe56784ab15420c4c4ec83050fa20b4c3e6422582ce14d210bc7710ede0b6c3a84215842a1d4410a82170f75085621281ed0abe1dc2076c0ed0281082e1ff8000806300c4105420d863e09c2006c0830019029e15780a6841719941788660840f081c17c82f710e5081e33382f50cc104360f282bf09b60acc158810d020200520fec63d05f21f2a09ec66905e6221206fc2f91039012e02580de81cb04f407240d3818a034a0f1c231113e0c220e9c76705ea1d920e5c4650fa101560f680550515009e013823e80af27fc02b41c3811210ba0d3c3bb077e0892000c0010871053600083e0821f000410340d18002043a05fc00101a1029e0008986814b0004105408d8002053203dc00112b101be000807a80db00044d840638002248a027c00108f9013600084bc802b000400a404780022a6a018c2f905e621c2017c15308ce0e52016c001010a26da015c45d07cd003e032809a801701bc04d4001895200041b4890680130c8c20e40018012128400081c903a5000600481d3009a128400081e301120e12004c4a100020364250804d042a133402684a102ee01b40b2800909ce13742718397093a12bc56784ea8013002c02684a1041a1334000802f005a00ac0da851b0796002451d8a57137e0eb40d380a501122b5c1c34009899a00b401781b50a360f2c02684a102ee15740b280310056002451f8a35136609a4144400989aa00b401781b50a36013425081770aba013c03181a914b60a6c2a9400180020b4c26a82d5039500060468001005a003c01784a1009a029c023820d036a11d405f8177001214a2046c001014e074c268804d02ca22fc251404780da029c02380be801f01b400781fc808f0b74484400f800212840e284750016029c05f800905ba146a004c00b038628a40e9838680030004004806d014e0234023804d094205bc01e84e909f2145403b800e814f013425081df0392029c1c2c12f0345029e250804d014e04bc0de40a780da000425081c9008e01340b7803d005a029c274857b0a5a056e04789fc814f11d41f584b508320e1403681fd00ea029c0ad41c385ba13ba053c00b014e023c16e855482b701b402380e0809b056c16e804c82b7013413984d50942056c0e4815d09e1056e0e9804d920e056c26682d305c20134250802f0056002c48483870aaa070c28d81c50276158429880f10865070e005808f03850136250840d009a077c02981c91595056e2668075120e1284004800109da03c417080d9011a250c26282d30216115c00589091602056a22bc02f005a06e451183c308ae160417984f4898b12840048001098913b603a84a1005e00ac09d81c50392002c28d838707962b6429844db894a0682253c089094d070e25080d9038613ba267c37d0729128625082dd00da15f2254c2dd0941129e04c84a5877e0afa250c00b0aa60bc42ab4499820a0262245c3c706fa0a22036c00b05ca01b21c2c4ed05f214720e9c2d505ba02fa0e5c2f70709057604481e701ab0afc1df819c80db0b842ac406186ea285a013c027124900360e981df0396057456983bf030e03c417082e705b2003423e80d509aa01b4030445787ce12b424289930b1e1672036c47507ce01b422b447587920f2c28f406d895a1214036445785ee13d2006c0d505ce0b842d681d301aa0b640ef8ad3001a0f241e58550801b057408480d5001a0b8407884570b42) (ReplayFast.packedGroup 6 0x1dca0c8c07107ca06ac11d83ed095a113409a8191074e09a43d283ed095a12441b787a684d30fb42568aa7026a12144d3873e833712b4248847080e3002c11d80710e3a1c5c0cd86f280e30f940d5807100160fb425584510df6171c398825785821c22038c3ed095a121411d89a7001601c411dc23b0a9909162e086bf0dc60b04365423b8a4e134c2588814844f0bc448c422385322a620f1c6fb134e1bd20e9c3ed095a1134242832103c62bd20cdc5430e3d03b603b86890cb60b0432440eb85e61c92038c72d0e221bd44d6872e801b0724230800c804f0e3404e818712bd002e0058027039e07940828340804f002c013835f002f05bc13481c9020a02540458017076a03aa032c3dd077a03b403640278016009c0928105012a095c0058125004e0a9c0458105012a0d641af83e506b606ac032801702ca074a00bc19b020a04ec00b803915ca01241cc40658016009c1538105003e03aa013c00b06b20494082802705a601c41f684a7095a08c4242869b0d3e2bd4032421d8a6219ea013c00b03ca0d64092835b06be04ac01383e503561264279808106a20fa42558451095a12442428535038e08cc11d82e9097620da013c3e505d606ac1d983bd0326088c1188227048a0dec1ab821d12e6009a0e9c35107ce020425b8469040a01cc27788bf03a61f1a12bc2d300e109161f684ad090a095c1228af507362a8c4974245848a1ec212bc351005608ec57a88d3051a1de211dc35111c21f8c0e9877c844f08c4169835107d212b4242853484470efc0c982be80170d64005409b877e0acc158804f033d020625084cb01360be40408752813718b431b862b0466144a040c2f90ee6091c39f40738cbe0be441b40718b3e133425885a480170d6c0054065895e00661cd897c8017002c00680190102002a00cc00b001a089a005c07307be060c09081c10372002c0ef81bd0446060c1ef81c1024206dc0dc81df00ca0b4c0c183df038204840db81b903be01940e181eb04ae167a005c07303060f7c0e08121036e06e40f5800b0146006404d834300e2268c1f384ad090a0cc457d885680330d7c00c41bb8c0a21ac47f82c1103101ce13f8227001626841f283e7095a11640dd82b500ea022411d82f90fca13a420e82f300e60adc47f42b58392103c4af41bb83760bdc11d852905d509fe11381c90016268416983e7095a11640dd82f505ee08ec0ae8095046203c44c888d08477192c31c84470d65089e00589a107d212b424284eb044e02240a682bf04622bd411d87b0844f26841f484ad08b2140c113875f0e9a09243db4245934208ee49e81d31021089e27884ee83771e7449384470ff902fe2fb82ef0bf502be11d82ea812b079c2c5400b8376002c006808183060f7c0e08121036e06e40408525130602bc09d40818382060c1ef8121036e028c04a8081014a013c05f822708aa0d5a005c1bb03060f7c0e08121036e06e40f5835f048a002c0ef81bd00ca088c12bcaa306f600940e0812107be0c2405f80ed849a0d5a005c18307be070409081b70372028c00c800b04ae0eec19480ed03f2014413f8a508033060c1ef81c1024206dc0518983090e077400c424583060f7c0e08121036e06e412281df00ca070c169859e848b060c1ef81c1024206dc0dc80a303d6260c243801901e20774005831d05722bec42d41dd83060f7c0e081210372025c15a804e803307044b08019027506ee1af83e5035606ec0ee800d05920d1c170835107ce12ac55083550e961e6c3ae82450f110b26006835105c20f9c25984170aae1e7c36189050ec507760dd835f07460f940d5835107ce12b422c81dd05a2077c0e4840d01b20b241c2844714210e1632482f90fc50b261cf82c9117d0b461a883e7096e11a41a382d106a20f9c25b846903a61f1c2a286ca83bb0d441c281dd0f661e9c2c682330f0507760ee80d9113107761f384ad08b207744c980f1157a103e1dc899c83bb201c0c081dc870b0d441f384b708d2147c1c286c302a61d8a1c2c3e7095a12442388384874706ec1af846686ab12c4426883b06aa1f1a1c2c867096e11a425584510a8a151a1a3cacf095a12441cf837f12d20e6a0ddc2d303750b463a585510d7d0a3656784ab15420f141cd8385073e11f20ddc2d906be0f9415783dd051a0d1c0f3808902ba00b40ce81a304620ca4126817b01e225144ff82d105fa11bc093837b0376164c28b89910746106c44b428d87ca072420782af07ba12a40f38089057e015c25e8209157e0a3416844bd83ce256a254c3ed095a124422c84a908e215e2198c31d06520cac19884110cfd12a625484dd0a3e134c25e4457952e115a2abc69b0aab0f2c1f384ad08b22a5c3ee45538822013c0d145518eba059c4bb45478da61b3c2e182c10dc915160b381ff133227522a1c3cb07ce0f5e256849105d10ea604783a907ad0e161cd8384868f13342cf8511068e15e229ac1c715ea14c434a82f10cf514c617982f91175137632282f70ff1044626e879c808f022425382bf0222011a039c07311cd140e31c865d152e192a0e3c1c705f2140a227c2ef0ce90f1e17b868a81f703ec22784b707d60f2c1e387a081f712fc2858746807f001407d803e8a431fac36385210e8114b63898703152e1bda27cc3c709f114a60e4823a8a3f12743d3423b8112)))) (q (q (q (ReplayFast.packedGroup 6 0x40c28580a901e208c4132803302760594102410384ae171a07cc4ad08b211340768731152e1482076c1d30a59037e02080c70646020403884f907ce12b422c8485029a022402382bf04622bd4030833707061272030ca970fd5010601a808100e213e41f384ab08a212b422c83e50082075414280f901da01841b084ab08a217f447782c110010186259841700c2090c0c6808f0b8217ac111860080c31b8c47b8223115901060a68089057e08c4076804700822a5c40040478216011a01ac4f500e213e41f384ad090a12ac01a815100c20d8427b832301be090c2b681030706176a06fc839134e209a030c3e500e213e41f38081006a054403084b30912037c0be80c70902043400482ad1089043610c883c80c312cc24484ad090a02240828061021a011c1188af50359054627c83e7095611dc22885d7135220ec0d4885c820711dc228808f05960ea41568742806b031c038803509f20f9c19184ad09220dca063c07109ed00d604081e900e213e41f384ad089a0f9401a837502e201840ea82850a1603c403cc15102ae1d541f840358102031c03884f907ce12ac22884b308e612b422c844d07ca040c0ea8285158a03b40c48243031a023c03c85eb0c02055414c8423006a099a0c6c4ab08ee12b422682cb113e094c04f8a3e83132a5c3f6410389561144259847300e205340448105057e011c11880ed0082233c477874f125503b6479818d0bfd037e389871900121c72054c4ad089a12ac44f83d4810301c404080a901be13e41f384b30912283c17c87650ee61dec004836109d1037e05480710c5a18d431b862906460cdc1c1863a8153062404080a900e213e41f380ed0206037c03884f906c20f9c259848905f213bc4178009104d040e259841705f20d84081818f0daa133c43b418f85f212cc24484d302061f9400487d881db01c427c83e7095a1164076864d152e18f20c4c18f0312066c410418f831219b2081c4b708d2235c0a986dc81db062403884f901da19643288323020503b60548081031201c427c83e7031e0d841f380ed0965063e2568459152e191a0c4c07109f20f9c255847708a2063c0c4883b0bae26a40d4c24307520b3416583a50ada0ff4433418980e213e41f384ab0312066e03884f907ce12dc23482f908061f8a0c7c8f30bfe21740c6c2c11011062623b84510cb616ec355868904860ea40f886b081030f9404082ea81a3113c339408181a202020a3c759134e1d4a040c08109e903ee13e877c81a301c406884f5028e03ec0c484f907ce12b424289a70ba60f9c256848515ea08c44d383210f7a063c15582bf00ea0adc4134147826a134c2588806826b13e4087c19b07cd040e2b683830cbd03ee27c83e7095a03ec27a83e7095a121408185b9134e16d2081c3e7095611dc22884ad090a040c13e813482070c8c18786710486023c19b82cd05960e0c176830708f60bea07dc4850cd61a9c4d3867881db03b420b848906fa00241ca860e81db0f9c25684590a05034603884f907ce12b424280d1104221740c6885481a313e41f384ad090a034427c83e7095611dc1f284d30356202440087ed0082090c04782b704620b2c03a82ab057d03462ff85e1028e17f2054c0d106c2040c03884f907ce12b424283e5035602a407680fb03c60be408785c90b9608342e6410f89f2285439f40fb8c2e18d4319820d0c4d03b614286370b9e28543a540a987ca03440d5810303aa01c427c83e709561144076810f015203c44c980fb0e121cc438b82c10b8d02a6054808503a6174426985d481530f9c17c8171096a10642598489047a0c8c1228115027600cc38884d30b8a2bec0d480a8848b0d241218722821f043c0e981358b721a1c32b82c10c89043e30f861b0b660b0430c40ed87ce12ac22884ad089a1214142828d026a09a40768146820703441f2806185d60dd40b881e508122594104806104f103460688287020e01c427c810f048a040c10c852a848b0f9c2558451095a1134122827f053e2a5420e429f8d1619742de82c10c9509fe38e84d30e19091610c84f6847b09fc38c410f89f20f9c2598489050a043c3b586370f521ec42e787890486284c3d983a70635043e09a8075048a09a405b8231021e08f430080850d5908f625984730e9e0a22087c5eb010a19ea068c287020e034411c823d057a043a068c1e515de034404584da851b1aa42fe8a9505090a1e1f2807106d509fe269870a84d31aac03b85fe848b1a2403b85f284771e943d087a300121e120c8caf5134e1dfc0c8877a835b214c42b8009107106461be82870161063613e8830828f09f42f5406388120a7a006c1df0019011e0318046810b0f2c514400987a60022037c06f010901c61af8070823312144cd832115ea1aec35b82310792289207cc3ed095611444cd82450da1024654b85c480e30d6c1ac83e5035608ec0388191031a02443d2878507921de4015837f0f4d024611d83e5035601c40c8818d07da0cfc1e584d901f2152419f8091095a11140a38598812316fc04886e081f313641e583e5035606341f6814501f21754048883881f3051426c83cb07ca06ac0c683ed095a116407c81ed091d03e62e887eb012312ac228817d011e06b408c809101f106361f684ad089a1214255832115ea10544d381d30462063444f83ab0792) (ReplayFast.packedGroup 6 0x77c15e819d077201b4128823906f103b601381df002e035421e810b03be1034097821b092e0de40b44027801a0bac1b28026802f003400b4027801a0bac1f2802701d9021e0878086822301b4088414b852e0a742f6414790f621c4182886e8287227443f8305110d047648680b4821b047407a40e182ee0d6c08640498092038209ac3df1319046e0ef818307be06dc0c183df085d043e108810e821b092c10d4103842e086a07cc8fd12360c144a0401b803600e404581a281df0dfc12740bf8c0623f40ad87b4816b0c2c0868b271389017e00682ea804f0b7c02f82df06ba02e400680f9016a0844013842d10f9009e0e68027148a2adc0778a7d04aa0b1453c40b5911e228c2f1876d11020a3c3e9405f80be0d7405c800d039a03e41ae840703be02fc10d8ab704aa07340ef80b4817f003410b40b5825e04dc0d182bd13920dfc2cf405f80be0f1c476405f801a101c0e681df016a017c10d40b5801a005c1ae81cd01f22bac00680270206095405a80be82330ef4194832b022310440ce40b5816a023c51c40b5816a1eaa087c42b11450436537825b1381040e02881fa81db03b407dc6af05e6245a07cc3db030606f420381cd03be046c093842e81db0b7c2bc40878296228203ec03100fa034406380eb010e159c179868081d7229c179867081a30bc417c86990d06159c34940c7887219e2058c3a101a20bdc17988b48083010400488a8810f230443885671171020604082f90861020630682f30db501d604082f900e902063ed82f30c7d01f61e4814305e6126a037c0f102910066037801880f303c421f40198032024203ac2f10c81018603a84d480330064170855500c101d617c80ea80df0b8400c406180320b8434d403582ba08e40374033810e01f403d40198066006401a808105a61e6a01ac0790032133401982d3003200d405d8231008e0fb4256848500c100d603c8075006a00640d983ed096e11a405886fd04921bc2058c4ed15f6054c2c3409192061e4203ac03305a60d8403a4035806a01e61698032806b00cc1e08019006a0fb4259841707ca075403a810706ee0d641b1807902ca044424583970ed21e6414b877a80eb00cc00c84a3055e0fb4256844d090a2bd411882bf05aa01d427a89a701f21ddc4a7851c806b0d6c1f2836107da12b424283c1006a03c420a84ae803300cc00c82d30aa9006600c803305a6213417a883080330064048803305a60f2c1f384ad08b202c44d68a970a2d02c624f84b105ea238a020c29d0161006601982d301220f2c1f384ad08b2006401982d506b20f2c02082f5109e109c015881e81230d8400c40418a3620da01ac1d506ce00d200cc03305a6024400580410032167c28a841e8033010454e84ad090a02ec1188af5003101061e5803300820b4c1c3404187ce12b4242803315ea08c405d8040812300cc04883cb07ce12dc23480c707360802063c1d315f612c41e7409187960f9c2568459098a0f2c1f384ad090a2bd411882af08b2113415f8075158a1bfc223871e80830b4c2d2403582e20dd403c4033806a0d8c0194035806a010401982dd012102a64cb80ba81231e6c040c2f50ef901c626883fa80c32bd4251404180660b7401a84a300e204d201ac03306c6010403884f907ce12b4242803500c2020404880a9017502460308081006a02441c340a984622bd41c3409183a611d2040c54d00c300d4020803300e213e41f384ad08b212140408061018e13dc13983230956114425684590152024416080df8e0e0bbc38240c7817608c457a845680c3018457a80ed046202ee0a68794810300d434f40418066010416e85a4808300cc038804109f20f9c255845105ba020405d85b705ea16d2020c2dd00821a1417a867081770be417b85e881030b04288404185f20bdc454403585ba00ce27a8033018e01040388081006a02ec191836104321e2c19b83830f6d02ee05d850509f20f9c25684ab0232148a05dc3e503aa13e41f384b3082e1224256848501be03e405d80fb028d02ee118825315ea1e14121898901760baa07dc323095611dc2598489095a113444f8a2701f6090c19b82c70692045c220845f03ea2bea07dc4850f0a269c3b940f9890a078a06fc4f9032208ea020c0c70066020403884f907ce12cc20b84730eba1e2402080df0d7e03e41b087b081f30e541c087b281bf037c1b082310f621d3c3be404189f201041f340c7806601c427c83e7095a121406387a909f20f9c259841706c21eac3bd8ad506fe1eba06fc377020e028405b80ff064a021c1f040c78f521e844d3877a806b020403884f907ce12b42488485029a022402382bf046200d44bd8373008312b424280fb0f4500d63d08af50f5100ce27a808100e213e41f3803302a200d427b8041018e0d841f384b3091200242a740c782a20c8c27c856d09c20c8c27c83e709560f5415681d310850106256849108b203b441c836115da20f201ac3e7095a12140a68089008e0afc1188af510a620e4191856d0706216a019c03306c201040638323006a01c427c83e709561144259848901be002419b83830375037e27c83e70966105c256845901be0df401583950db1037e54b87ee80670f9406f81d50082031c191803500e213e41f384b708d212ac22884b3091211cc256844d01f2090c1a48115021e)) (q (ReplayFast.packedGroup 6 0x6ac1ff8013013a00d40f28ae7028201344fd403583420ecc1de8357009609aa010c1f70b0a110c16981ab057e0acc04e80fb00ca0d340108057052a00d43c6805c80cb0ec402581a680b7003400c401f800e04c4011800d03a2073c0c9819705a60af41c681f7035600642c2844300b6008414a8057006a007c3c680ef01f5017601a80ef003d016e1a5834f0575007e00f860280af291c4da825d1491013604085ef00e213cc1ec808f04060a6407540359202181c04787b88047001c0e8803506d5006e0f38023003500d600381d1001a02cc003812b026200340e78aef006a011404484a701320ecc1de804d045a00ec069404d86ae251c0734045800e0744006804c806b001c098812b001a07440e7804d035600d4253809902f60ecc1de872707da12dc23484b308e612b422c823103b2145c1898aa50482098c18887fd0d92054c3e0403581120bac02b8585011202641d984a715de00d403280238046034a01ac37b019210cc17e80cf016a007628b82f5106e07b43c14007803a001c0f3800d05c20b9c026401d803a0d9c043823100ba011400e800d03ee0d941b083ff00d6016c13a803480db02340cf403585a6027401a806c810f027c02ec2bd00b6011400382df001a0fe40f3801d05ba06ac04581f707ee00642c2805d05a600b4076405d80ba04dc505803880b7003400381e701c501161ad801d803a0b8c00681f7012a0d7c00e402d8096095200ec0d705be00b41ae81ab003a04cc00380d706ba00740cc80fd02160424170800105a60ffc0038199021203f40008231021603c40f3800d010d007606b835d001a011402d801d0179016e00c858503ee0af4169819f05c2061c04e8090808b001c02d8045094a067a022c1e503ce022c0228a0880b7035c1698007001a0d7400c858503ca07dc0f3890d05c203b402d809f81360afa02dc2d3013e0fcc00c858503ee022c02e8039128e016c1c880be81db0c6401040e181c207cc0f887bc81c31cfc0f7875281af003400381e701ae0b9c07140d7801a001c059c1e70099010e1148ab312cd00b605c800d003207dc021401b830e02ca003c01b12e2006c01680d700360a9c0c380070165035e044801a81ab00642c240c387620ebc11740b58ffe21440f6879e81670314214405993a22a1412f8a868037006c1708058815b20144968859126226bc49440ab803209b449c885f092a1eb202cc01b00b20b9c2d640598036020c1a0810b01e20b641a880d5046226442d0401b80360d9c00d82e305ba016200fc7b5011e23f200dc01b003d025605c8019008716141368a6c803f010c153800d0096007c13d8a0880db00642f740438086003416982df00da068c0ce80d501e2042c0c38231010f02740fb80870b0a024601a85ee810f0d444c881c680db010c16f82d3001a07dc15e8319087a00642c281ab00422434504405f85ae16b2026c0190b59010e00680e28023239417c86b4801b003402182dd0021010e0e480430022077c0ce83bf046e0afa021c01106ce02240e4804d0086046c02f810b03be01b4078820f04de167c2d082ff12a901b607880ad036a0454137859f0b4202ac4aa404d80220d9c043806d00220b8c02640878a52004202fc01106ce0044294801106d2017a036c35f0021017e0de801100b30d7c026c26f0b5a02442cf851106062552024c57904de16b445f859e80870b54008c1c9001a00440ef801a8023010c00881c9020a0252021c01103be07244b88187002207240ef808902ba03144a24035875a28ea008c03505a6004201ac1c9035e004416b804303be119401a836b037a0774008404380860b5c008404380b201342a5804902de05d402181c9141101660e4801103be013412681190a82061c0c28552809b012409781df039200d415080590345012601a81c900220034026830d156e0dac0ef81a30212049c0ef819d001a0194024838a809b003401a81c9009a06140ca813b00be0124091405f806a01340e4808b00da0044150824d00b306ac15e80b4809b01fc045801115c6029c1b5403582ee00340088049156e013401a805303062bdc0b581a5140500d60ef840b0392040a013c0b5040d0086010802704ba098454140219502272c12f8a7e8023004402c8407039a077c044815d012a00d40ce83ff0772258c06b802101a5016600880d900bd00460e48010807b178c2ee829b0bbd009e4e6825b139d004600681df0022006e02c801a802f052c2fd82990bd100460ef8017004e103400881bd1576068c1dc818504a200f427180e106f100f6013801115760ee4128803d02760e740b680c3086e009c00b801103be068c55d803d027602cc061890d077209441ce843d077a0ecc1ab80b5010e2832061c01103be005c0d1843d141102ce18c8026807b009c00881df037a1034094821b02c207ea014c90b060a23c2008c109002e077c07e81110052087c008814101862942014c02701660b7c0d580290166009c1ad82df07c6077c01380d5032a005c07e810901ba00f424b8319022208a405a40b380a60af408580270052085400b8053087a07ac03f80b30632003408d82df030603c409381b9078603b40878271023a0f9c2568485082a04f208ec8a5113611ac44a410f90f221ec0a3831281db0474504402981da005c0138029021d046e090811a821f) (ReplayFast.packedGroup 6 0x4e47b8915084a218a005c36100360004169821307d212b425984910912105c016800b04260fa425584770966105c01083ef0432007c04981428017004c005802f95da1172010c88900422b541788292805b269401582f11116239c4878567122900ae45788e311ba21dc2b388d6804f1fbc40587d312221fca007c363001d002645988db001221ea011c7e1084a22e2010c8d511762444456401f8fc21ca423f882e80370d8c00d401d84120374033401b80360d641f684ad09221a8c34f836d12a9006e06c8359001d005e34f86a308422552007c01b0002003c1b083ed0966105c2c8826f0af2081c2cf851106fe0f141c98017142a0112007c2d304260d8400784f280370d8417082d904260f9c25984ab0912105c550826f0af2081c2cf83a106fe010445583451189006637a82f50df1004e11388e08023028401980b6801b135c2558aa100220874075800d0d02267c339400d85e60b84006401189ae12cc20b82f100620be434a80930d31003e018800f043a031c48f80ea801f0be4178802b0d260df434a400d8eea1c9404285e680171b7c41b88db099e2382003c8291186209a001c6c505f21822000c0030022001c0008183001a0f740e08121036e156c05180970116029a003c00d0002000c1ee80110306070409081b7014607744b0400380020d74000800d000600440c183df024204d405181f9014a01440b1801c8007000c00c80af007a000e1708011001a00041ef8183003204840db855b01460d641a189dd001e0cac00180348003006400081c3000d0006000800b05a6017a000c019000e004c1ed8001030601fc04189dd024e0064003801307b60004041818300fe277408f808b06ca124c1fa8369008604b415e82df0542009a009c00b00360034009800101060064003807f009e060c15e801f024e277200fc02d0042030a009c01f06ce000404182eb001a0064003801f09260fe400980e48043012c13d401f80320004005801f00421c9a00fc00709260fe4045807f00f600ea000c019000e060c569896107ea03f4085810900020f6c00f40018032001c4b08ad3008e002c085810901fa0fd40c18001003e08c41e18367038e00c40788037090611e4017812f004609dc06888d8808f003400c800712c2042c1b582dd05ca038a022c29d058500f600585ac80770af419e4037866a262c18f8932806b0b74105402f91620bc44744023926623e413b8b1a8017002c0928010802f005c01e400b8016042c00881c108ca0fe401180ff067a258419284108047002c085801103820af44b0400b80160d6c011401382f2004a011c0110032008c1698315001a00a62cf85a504921442011c00d00320044109802307ce12cc24484ad090a0c540058367038e01f4144802f005220c2017c2f904fa1aaa014c8e1115a091c3f14023862a167c2bc802307062552011c21307ca0f9c2558aa10a221a8c1ec81ef0809002e005801100320c5400683e5004613cc1ec808102ce0b4c024402387ca084c1f384b309e60f640408489082e059c54c804905ba00c403e82990439008616e836a803f026c000848d065a01b200ec35f034d00660e0801180220d840068019000e074406a4019800e074400e80190f020744178879280330064209800703a200743f382f10fe90076008801906b600744be87af129a2b7200ec2db0033003400381d100b61d843e4886d039e176400c802108b6114c14582d3107d00660068019003a02d42b18574803b007417a80e08033001c0e8872700320d9c0084019800e07440068019064e01140d5801f15f60fac2568485001a008c17a827d1095008e00680a9105d007e19383eb096e11a4100838680330d6c0084013871e018a008c00703a200340098019002221a43da894107a2205c1ac826d09c9004600983630026011c006800703a20064008818b00260cbc00681f70216001c0e880190b0a00ec05c826d14aa007c0a280f7086a2bcc011802f0712130c22c84910256297c5768117152e204a011c0190ec2208c1e88022803f00642c2801f006e00d41c484c908d207fc0b3802880770d640094037803221943b0802106fe0f4419d403580321eb405586e903e22482017c01901562c0c57487ac80531ba41c0802e8047093c14c88348027008c0068019000e074413681f70b0a02e40e780130052041452a814504b2062c09c89d3021a00da014c019005100be01a802f0d8100d60f88220805309640c580290c0621a43da881705aa015447e40298b62161401d8029009a00d41e68381071204fc26184c7049e121420b8b1b072a0a0411a80f5087611b201ac7ad0dd206040b38977006a118a026c80d0d9a0e041c482a9072900a6056880500521b9a01dc85f0ec21f241c48181098600d622c81d680530894264402386be004a010c0190ec2111c3e4401f80321bbc40d894110da112c3dc401b85ba16b2009c00703a20dac0038139003e006c009810503ce00840d083b3000e073c01182d3001a07440c383bd035608c409580d3007608b41ab837b062e00642c281f71302016407c8029126214ec49f40298f1a1004014824f09860a642428af511bd008604480128037007c00981e7000e04c404481a1030e006a00fc0bb0027008c00381cf03a20034098812b003e016c009894701c9004e01082d30b0a))) (q (q (ReplayFast.packedGroup 5 0x3040ac400f801e0b7c008401385220312008c58905e215c2007c2a50afe0bc42b4400d8e6a1cda005c001050900260838006800b03a400081128007000400586a3000a000c17a82ef0eea07f43ed400580060bd437a8701000a0ce2001c003001600340078009159e12b422c879b0ff607cc247400f919a2322006c00b0a1900261eb8ace800b0c0417a87248007000c2058177000a0dd4167828304110016005800d000a0f2c0d88009133612e43674005800a1bf2006c367001613d400781cb159e12b42268019001a12fa007cacf095a121406f88410d96269c362400d865e00642b282f510821ae2005c0d9000500264cd86ec800b266c36140038002018403c80050002000c014800900161cbc34087e902fe00341e482d31165003656b80770ca9002e0048003159e12dc23484ad09560f1400682f300161c6c3ed400d8cf618741a9863e80171c443de844900ee0b842e9400980160be403a8009001a16341e483c50b3e0b4c346400d84921ac2005c00305f201cc32d83c50b1a002611983a105ba00c2001c0b105c2000c002c007038d000e0018009000e0f9400582dd0009002e006800b13361b7c17c8614801700240de800a801b00240de8060800b0714206816f0982037400284df027500160b783b70072053c00289de8007001c0e3800f001206f4169835b001a0b74109800300222572001c841047e004c36e820d0005004e56784ad090a210417c827d0c25003e00481bd05a6003416e800b0e660f241f3835b002212b2006c177038a10341ba817303c2130406e803f13bd00261708007038e002400782d305ba0004006400f802626841f384ad090a113400b8af500360b74007401b8bda1dfc54a867c802f18043568a950f61004e00084e6801f08cc27a400b959e12b404080f300c100261ad800902e6002c0af80db06ea03743fb801c80170c640664009800e002c1b3800f00020022008c4850025003e2d0832707ce12b42428011001d002e00382dd0002071c19383e7095a12140058013802603cc00740138e5e1cec13e872080230c9c1f384ad00020042007c6eb001e1b5a008c0f30b21003e13e86de801702040e3884100c100262d0808110821642003c3590036001c3ee80170d3607bc351400785ba003c1b0801b0016004411882d304260fa425684b3095612442398489154211dc0098007003e00bc004401f91f6228449a874f11c1001e00d821307d212cc24484ab154211dc009821307d212ac55084b3082e006c00f88c706fe08640a18ad5000e008c455401f87d212ac23b84b3082e0082009c21300562474013801305e2222c487856711cd) (ReplayFast.packedGroup 3 0x1164280844709fd001e00380010015001e2568445029203c422c8949001e000c00385388017003c00184ad088a143c0378007001d001600784ad0922005c23880051336002a002c4ad0026005c22c8005095a121400b801500331244238845900360a1200ac011004a06fc0de8053020203c42c7833309ee0c7400a8a530196282200ac3df00d208ac00a4005865e13fc4a484fb004a06fc0de8053000a28140658a4e802f0004256801700320a1425684590037252429e4019801e08641ac84f6802f116400082a30a1d004e00b84ad08b20004009401787da003a009c509129214ba008c1590022254c00989568023)) (q (ReplayFast.packedGroup 2 0x1422c80030002141c0ed8518800b11644a4853305e214da001c00f07da000c00284ad000200642c182f10ad5001600283610a7d001600084ad08b225241b0800c8007004c00284ad000e002c00780030b2e003c004800680170784007800309220dc42cd800b081a1a8a005c01114f5001e00384fd095a) (ReplayFast.packedGroup 0 0x1e000425683ec8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15823 : (runProg 6 (evenMask 217) (s15823,get4 s15823 0) p15823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h5 h23 h28 h30 h46 h64 h79 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u5 Z302 5) 7)
  have u3 := (R u7 (R u5 Z307 5) 7)
  have u15 := (R u7 (R u5 Z308 5) 7)
  have u39 := (R u7 (R u5 Z310 5) 7)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s15823 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5573 u93 93) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6912 u6 6),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R (R Z3233 u61 61) u64 64),(R Z4898 u117 117)⟩,⟨⟨Z480,Z5677,Z480,Z480⟩,⟨(R u46 Z1935 46),Z7771,(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z3763,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨Z895,(R Z5816 u127 127),Z895,Z895⟩,Z2404,(R (R u5 Z4251 5) u127 127),(R (R Z5329 u93 93) u102 102)⟩,⟨⟨(R u57 Z1248 57),(R (R Z6456 u21 21) u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2830,(R Z4626 u109 109),(R Z5462 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5594 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z1694 65),(R Z7132 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3352,(R Z4944 u109 109)⟩,⟨⟨(R Z545 u79 79),(R (R Z5704 u117 117) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,(R Z2077 u102 102),Z3830,Z5039⟩,⟨⟨(R u84 Z952 84),Z5844,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u57 Z2512 57),Z4342,(R Z5362 u127 127)⟩,⟨⟨(R Z1339 u122 122),Z6731,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2928,Z4698,Z5494⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z5625 u109 109),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1765,(R Z7252 u28 28),Z1765,Z1765⟩,Z3503,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R Z5731 u102 102) u109 109) u127 127),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,Z2189,Z3881,Z5220⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5872 u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2625,(R Z4414 u93 93),(R Z5422 u93 93)⟩,⟨⟨(R u84 Z1422 84),(R Z6840 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R u121 Z2964 121) u122 122),(R Z4780 u117 117),(R Z5514 u93 93)⟩⟩,⟨⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5646 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1831,Z7615,Z1831,Z1831⟩,Z3614,(R Z4991 u102 102)⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,(R u108 (R u106 Z2281 106) 108),(R Z4018 u109 109),Z5279⟩,⟨⟨(R u71 Z1172 71),Z6216,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u116 (R u84 Z2705 84) 116),(R Z4510 u127 127),Z5441⟩,⟨⟨(R u126 Z1541 126),Z6882,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z3060 121),(R Z4845 u117 117),(R (R Z5537 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5577 u93 93) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1637,(R (R (R Z6995 u6 6) u28 28) u37 37),Z1637,Z1637⟩,(R u126 Z3304 126),(R Z4923 u93 93)⟩,⟨⟨(R u106 Z485 106),(R (R Z5683 u109 109) u117 117),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u71 Z2013 71),(R Z7797 u37 37),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3780,(R Z5025 u117 117)⟩,⟨⟨(R u84 Z904 84),(R (R Z5822 u109 109) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),(R u5 Z4263 5),(R Z5334 u93 93)⟩,⟨⟨(R u121 Z1277 121),(R Z6544 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2874 u117 117),(R (R u5 Z4643 5) u109 109),(R Z5477 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5600 u102 102) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z1701 65),(R Z7152 u37 37),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3417,Z4954⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5718 u102 102),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,(R Z2082 u102 102),Z3854,(R Z5043 u117 117)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5855,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u121 Z2547 121),Z4358,(R Z5368 u102 102)⟩,⟨⟨Z1358,Z6740,Z1358,Z1358⟩,(R u57 Z2947 57),(R Z4714 u117 117),(R Z5499 u117 117)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5632,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z7258,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩,Z3547,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u80 Z680 80),(R Z5735 u102 102),(R u80 Z680 80),(R u80 Z680 80)⟩,(R Z2212 u44 44),Z3886,(R Z5228 u93 93)⟩,⟨⟨(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R Z5968 u13 13),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54)⟩,(R Z2637 u52 52),(R u5 Z4447 5),(R Z5426 u93 93)⟩,⟨⟨(R u84 Z1431 84),(R Z6847 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z3021 57),(R Z4799 u93 93),(R Z5519 u93 93)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5650,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7734 u28 28),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3619,Z4996⟩,⟨⟨(R u65 Z843 65),(R Z5794 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u108 Z2288 108),Z4042,Z5305⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z6256 u13 13) u28 28),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,(R u116 (R u84 Z2712 84) 116),(R (R u5 Z4527 5) u102 102),Z5449⟩,⟨⟨(R u126 Z1546 126),(R (R Z6889 u6 6) u21 21),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4852 u102 102),(R (R (R Z5541 u93 93) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5581 u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1643,(R Z7043 u28 28),Z1643,Z1643⟩,Z3318,(R Z4929 u109 109)⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u15 15),Z5691,(R (R (R Z514 u3 3) u9 9) u15 15),(R (R (R Z514 u3 3) u9 9) u15 15)⟩,⟨(R u71 Z2022 71),Z7824,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3803,(R Z5030 u109 109)⟩,⟨⟨Z910,(R Z5830 u109 109),Z910,Z910⟩,(R u46 Z2456 46),Z4294,(R Z5341 u102 102)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6680,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2888,Z4662,(R Z5481 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5604 u102 102) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1712,Z7166,Z1712,Z1712⟩,Z3434,Z4959⟩,⟨⟨(R u80 Z577 80),(R Z5723 u102 102),(R u80 Z577 80),(R u80 Z577 80)⟩,(R u121 (R u106 Z2117 106) 121),Z3861,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5862 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4374 u93 93),Z5384⟩,⟨⟨Z1373,Z6747,Z1373,Z1373⟩,(R u121 Z2956 121),(R (R u5 Z4731 5) u127 127),(R Z5503 u117 117)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5637 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1814,(R (R (R Z7337 u13 13) u21 21) u37 37),Z1814,Z1814⟩,Z3572,Z4982⟩,⟨⟨(R u80 Z692 80),(R Z5740 u102 102),(R u80 Z692 80),(R u80 Z692 80)⟩,Z2241,(R (R u5 Z3931 5) u102 102),(R Z5243 u117 117)⟩,⟨⟨Z1124,(R Z6032 u6 6),Z1124,Z1124⟩,(R u116 Z2649 116),(R Z4466 u127 127),Z5431⟩,⟨⟨(R u84 Z1435 84),Z6853,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z3031 57),(R Z4820 u93 93),(R Z5525 u93 93)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z5655 u102 102) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7743 u28 28),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z3649,(R Z5003 u102 102)⟩,⟨⟨Z864,Z5805,Z864,Z864⟩,(R u62 (R u46 Z2356 46) 62),(R Z4078 u102 102),(R Z5313 u93 93)⟩,⟨⟨(R u84 Z1221 84),(R (R Z6272 u13 13) u37 37),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61),(R (R u5 Z4547 5) u102 102),(R Z5453 u127 127)⟩,⟨⟨Z1560,(R Z6894 u6 6),Z1560,Z1560⟩,(R u126 Z3195 126),(R (R Z4858 u102 102) u127 127),(R (R Z5559 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5585 u93 93) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u80 Z1651 80),Z7104,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z3337,(R Z4938 u93 93)⟩,⟨⟨(R Z540 u79 79),Z5699,(R Z540 u79 79),(R Z540 u79 79)⟩,Z2042,Z3826,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23)⟩,(R u108 (R u80 Z2498 80) 108),(R (R u5 Z4311 5) u127 127),Z5347⟩,⟨⟨Z1331,(R (R Z6721 u6 6) u28 28),Z1331,Z1331⟩,(R u116 Z2910 116),(R u5 Z4683 5),Z5489⟩⟩,⟨⟨⟨Z189,Z5619,Z189,Z189⟩,⟨(R u106 Z1746 106),(R (R Z7228 u21 21) u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3491,Z4963⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R (R Z5727 u102 102) u109 109),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,(R u108 (R u106 Z2164 106) 108),Z3866,(R Z5211 u102 102)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5868 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u116 Z2598 116),(R (R u5 Z4399 5) u93 93),(R Z5402 u127 127)⟩,⟨⟨Z1391,Z6759,Z1391,Z1391⟩,(R u121 Z2960 121),Z4745,(R Z5508 u127 127)⟩⟩,⟨⟨⟨(R u80 (R u71 Z365 71) 80),Z5641,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1818,(R Z7590 u28 28),Z1818,Z1818⟩,Z3591,Z4986⟩,⟨⟨(R u80 Z800 80),(R Z5745 u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,(R u108 (R u106 Z2272 106) 108),Z3974,(R Z5259 u102 102)⟩,⟨⟨(R u71 Z1163 71),Z6144,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u116 (R u84 Z2696 84) 116),Z4486,Z5437⟩,⟨⟨(R (R (R Z1470 u13 13) u30 30) u61 61),(R Z6863 u37 37),(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,(R u121 Z3047 121),Z4836,(R (R Z5533 u93 93) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z462 u2 2) u9 9) u42 42),(R Z5661 u102 102),(R (R (R Z462 u2 2) u9 9) u42 42),(R (R (R Z462 u2 2) u9 9) u42 42)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7753 u28 28),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z3742,(R Z5007 u102 102)⟩,⟨⟨(R (R (R Z887 u2 2) u17 17) u20 20),(R Z5812 u117 117),(R (R (R Z887 u2 2) u17 17) u20 20),(R (R (R Z887 u2 2) u17 17) u20 20)⟩,(R u62 (R u46 Z2368 46) 62),Z4114,Z5320⟩,⟨⟨(R u84 Z1227 84),Z6424,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2821 u102 102) u117 117),Z4610,(R Z5458 u102 102)⟩,⟨⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z6900 u6 6),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u126 Z3208 126),(R Z4881 u109 109),(R Z5566 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5574 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z6926 u6 6) u13 13) u37 37),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R (R Z3234 u61 61) u64 64),Z4901⟩,⟨⟨(R u106 Z482 106),Z5678,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u71 Z2007 71),Z7777,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3775,(R Z5021 u109 109)⟩,⟨⟨Z899,(R (R Z5819 u109 109) u117 117),Z899,Z899⟩,Z2407,Z4254,(R Z5331 u93 93)⟩,⟨⟨(R u121 Z1265 121),(R Z6468 u21 21),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2836,(R (R u5 Z4627 5) u109 109),(R (R Z5463 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1695 65),Z7140,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3355,Z4945⟩,⟨⟨Z546,(R Z5706 u127 127),Z546,Z546⟩,(R Z2078 u102 102),Z3832,Z5040⟩,⟨⟨Z969,Z5845,Z969,Z969⟩,(R u57 Z2518 57),(R u5 Z4347 5),(R Z5364 u102 102)⟩,⟨⟨(R Z1340 u122 122),Z6735,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u57 Z2939 57),Z4702,(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z5626 u109 109),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1773,(R Z7254 u28 28),Z1773,Z1773⟩,Z3505,(R Z4972 u93 93)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5732 u102 102),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,Z2204,Z3882,(R Z5221 u127 127)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5956 u6 6),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,Z2632,Z4422,(R (R Z5423 u93 93) u109 109)⟩,⟨⟨Z1423,(R Z6841 u28 28),Z1423,Z1423⟩,Z3018,(R Z4783 u127 127),(R Z5515 u93 93)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5647 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z7645 u21 21) u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3615,Z4993⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R (R Z5751 u102 102) u127 127),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,(R u108 (R u106 Z2282 106) 108),Z4022,(R Z5281 u117 117)⟩,⟨⟨(R u71 Z1175 71),(R Z6244 u13 13),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u116 (R u84 Z2708 84) 116),(R Z4518 u102 102),(R Z5442 u127 127)⟩,⟨⟨(R u126 Z1542 126),(R Z6884 u6 6),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z3069 u127 127),Z4846,(R (R (R Z5538 u93 93) u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5578 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z1638 80),(R (R Z6996 u6 6) u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u126 Z3305 126),Z4925⟩,⟨⟨(R u106 Z486 106),(R Z5684 u109 109),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u71 Z2016 71),Z7800,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3782,Z5026⟩,⟨⟨(R u84 Z905 84),(R Z5826 u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z2452 u79 79) u127 127),Z4266,(R Z5335 u93 93)⟩,⟨⟨Z1288,(R (R Z6548 u28 28) u37 37),Z1288,Z1288⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4646 u109 109) u127 127),Z5478⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5601 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z1703 65),Z7153,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3422,(R Z4955 u102 102)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z5720 u102 102),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,Z2083,Z3858,(R Z5047 u117 117)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5857 u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u121 Z2548 121),(R u5 Z4359 5),(R (R Z5369 u102 102) u117 117)⟩,⟨⟨(R Z1364 u28 28),Z6741,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4722,Z5500⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5633,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1799,Z7267,Z1799,Z1799⟩,Z3563,(R Z4976 u93 93)⟩,⟨⟨Z683,(R Z5736 u102 102),Z683,Z683⟩,(R Z2213 u44 44),(R u5 Z3895 5),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z1108,(R Z5992 u28 28),Z1108,Z1108⟩,(R u116 Z2642 116),(R u5 Z4451 5),(R (R Z5427 u93 93) u117 117)⟩,⟨⟨Z1432,Z6848,Z1432,Z1432⟩,(R u57 Z3022 57),Z4807,(R (R Z5521 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5651 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u108 Z1846 108),(R Z7736 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3620,Z4997⟩,⟨⟨(R u65 Z849 65),(R (R Z5795 u109 109) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u108 Z2293 108),(R Z4046 u127 127),(R Z5306 u127 127)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z6260 u13 13),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,(R u116 Z2713 116),(R (R u5 Z4531 5) u102 102),(R Z5450 u117 117)⟩,⟨⟨Z1553,(R (R Z6891 u6 6) u28 28),Z1553,Z1553⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4855 u102 102) u117 117),(R Z5553 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5582 u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u80 Z1644 80),Z7048,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z3326,Z4932⟩,⟨⟨(R (R (R Z519 u3 3) u9 9) u15 15),(R Z5692 u127 127),(R (R (R Z519 u3 3) u9 9) u15 15),(R (R (R Z519 u3 3) u9 9) u15 15)⟩,Z2024,Z3805,(R Z5031 u109 109)⟩,⟨⟨Z915,(R (R Z5831 u109 109) u127 127),Z915,Z915⟩,(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z4298 u117 117),Z5343⟩,⟨⟨Z1317,Z6688,Z1317,Z1317⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4666,(R Z5486 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z5605 u102 102),Z141,Z141⟩,⟨Z1724,(R Z7181 u13 13),Z1724,Z1724⟩,Z3437,Z4960⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R (R Z5724 u102 102) u127 127),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,(R u121 (R u106 Z2119 106) 121),Z3862,(R Z5055 u127 127)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5864 u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R u5 Z4379 5) u93 93) u102 102),(R Z5389 u127 127)⟩,⟨⟨Z1375,(R Z6754 u28 28),Z1375,Z1375⟩,(R u121 Z2957 121),Z4735,(R (R Z5505 u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z5638,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1815,(R (R (R Z7356 u13 13) u28 28) u37 37),Z1815,Z1815⟩,Z3575,(R Z4983 u109 109)⟩,⟨⟨(R Z703 u110 110),(R (R Z5742 u102 102) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u108 (R u106 Z2269 106) 108),(R u5 Z3939 5),(R Z5246 u127 127)⟩,⟨⟨Z1125,(R (R Z6056 u6 6) u21 21),Z1125,Z1125⟩,Z2655,(R Z4470 u102 102),(R Z5432 u102 102)⟩,⟨⟨(R u84 Z1437 84),Z6855,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u57 Z3032 57),(R Z4827 u102 102),(R Z5529 u93 93)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5656 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7747 u28 28),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z3656,(R (R Z5004 u102 102) u109 109)⟩,⟨⟨Z882,(R Z5807 u117 117),Z882,Z882⟩,(R u62 (R u46 Z2358 46) 62),(R u5 Z4095 5),Z5314⟩,⟨⟨Z1223,(R Z6284 u13 13),Z1223,Z1223⟩,(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),(R (R Z4550 u102 102) u127 127),(R Z5455 u102 102)⟩,⟨⟨Z1566,(R (R Z6895 u6 6) u37 37),Z1566,Z1566⟩,(R u126 Z3197 126),(R Z4872 u117 117),(R (R Z5563 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5586 u93 93) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1654,Z7123,Z1654,Z1654⟩,Z3339,Z4939⟩,⟨⟨(R Z541 u79 79),Z5700,(R Z541 u79 79),(R Z541 u79 79)⟩,Z2044,Z3827,Z5036⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5835 u109 109),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,(R u108 (R u80 Z2499 80) 108),Z4322,(R Z5348 u117 117)⟩,⟨⟨(R Z1336 u122 122),(R Z6723 u6 6),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u116 Z2916 116),(R (R u5 Z4691 5) u127 127),(R Z5490 u117 117)⟩⟩,⟨⟨⟨Z290,(R Z5621 u117 117),Z290,Z290⟩,⟨(R u106 Z1753 106),(R Z7248 u28 28),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z3495,(R Z4965 u127 127)⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,(R u108 (R u106 Z2166 106) 108),Z3868,Z5213⟩,⟨⟨(R u84 Z1017 84),(R Z5869 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u116 Z2602 116),(R (R u5 Z4403 5) u93 93),(R Z5411 u127 127)⟩,⟨⟨Z1392,Z6761,Z1392,Z1392⟩,(R u121 Z2961 121),(R Z4747 u117 117),(R Z5509 u93 93)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5642 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1819,(R Z7592 u28 28),Z1819,Z1819⟩,Z3593,(R Z4987 u117 117)⟩,⟨⟨(R u80 Z803 80),(R (R Z5746 u102 102) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,(R u108 Z2277 108),Z3986,(R (R Z5260 u102 102) u109 109)⟩,⟨⟨(R u71 Z1167 71),(R Z6148 u37 37),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u116 (R u84 Z2699 84) 116),(R Z4498 u117 117),Z5438⟩,⟨⟨(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61),Z6866,(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61),(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61)⟩,(R u121 Z3048 121),(R Z4837 u127 127),(R (R (R Z5534 u93 93) u102 102) u109 109)⟩⟩,⟨⟨⟨Z472,(R (R Z5662 u102 102) u127 127),Z472,Z472⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R Z7760 u28 28),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117)⟩,Z3750,(R (R Z5008 u102 102) u117 117)⟩,⟨⟨(R u84 Z891 84),(R (R Z5813 u117 117) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u46 (R Z2370 u42 42) 46),(R u5 Z4191 5),Z5321⟩,⟨⟨Z1235,(R Z6428 u37 37),Z1235,Z1235⟩,Z2825,Z4614,(R Z5459 u102 102)⟩,⟨⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z6905 u6 6) u21 21),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z4886,(R (R Z5568 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5575 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z6972 u6 6) u21 21) u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R (R Z3235 u61 61) u64 64),(R Z4902 u127 127)⟩,⟨⟨Z483,(R Z5681 u109 109),Z483,Z483⟩,⟨(R u71 Z2010 71),Z7779,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3776,Z5022⟩,⟨⟨(R u84 Z901 84),(R Z5820 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2413,(R u5 Z4255 5),(R (R Z5332 u93 93) u109 109)⟩,⟨⟨(R u121 Z1270 121),(R (R Z6472 u21 21) u37 37),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2872 u117 117) u127 127),(R Z4630 u109 109),Z5475⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5597 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z1698 65),Z7145,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3357,Z4949⟩,⟨⟨Z548,(R Z5707 u127 127),Z548,Z548⟩,(R Z2079 u102 102),Z3833,(R Z5041 u127 127)⟩,⟨⟨(R u84 Z997 84),(R Z5846 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2541 121),Z4350,(R (R Z5365 u102 102) u109 109)⟩,⟨⟨Z1341,Z6737,Z1341,Z1341⟩,(R u57 Z2945 57),(R u5 Z4703 5),Z5496⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5629 u109 109),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z7256 u28 28),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩,Z3528,(R Z4973 u93 93)⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R Z5733 u102 102),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,Z2207,Z3883,(R (R Z5224 u93 93) u102 102)⟩,⟨⟨Z1076,Z5960,Z1076,Z1076⟩,(R Z2634 u52 52),Z4434,(R Z5424 u93 93)⟩,⟨⟨(R u84 Z1425 84),(R Z6843 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z3019 57),(R Z4785 u93 93),(R Z5516 u93 93)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5648 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z7688 u28 28),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3616,(R Z4994 u109 109)⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z5752 u102 102) u127 127),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,(R u108 (R u106 Z2283 106) 108),Z4030,(R Z5284 u127 127)⟩,⟨⟨Z1182,(R (R Z6248 u13 13) u21 21),Z1182,Z1182⟩,(R u116 (R u84 Z2710 84) 116),(R (R (R u5 Z4523 5) u102 102) u109 109),(R Z5443 u102 102)⟩,⟨⟨(R u126 Z1544 126),(R (R Z6885 u6 6) u13 13),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z3071,Z4847,(R (R Z5539 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5579 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z1640 80),(R (R Z7000 u6 6) u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u126 Z3306 126),(R Z4926 u102 102)⟩,⟨⟨Z487,(R Z5685 u109 109),Z487,Z487⟩,⟨(R u71 Z2018 71),Z7809,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3784,(R Z5028 u127 127)⟩,⟨⟨Z907,(R (R Z5828 u109 109) u117 117),Z907,Z907⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),(R u5 Z4287 5),(R Z5337 u93 93)⟩,⟨⟨Z1296,(R Z6632 u37 37),Z1296,Z1296⟩,(R Z2876 u127 127),Z4654,Z5479⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5602 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1704 65),Z7155,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3427,Z4957⟩,⟨⟨(R u80 Z573 80),(R (R Z5721 u102 102) u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,(R u57 Z2095 57),Z3859,(R Z5051 u117 117)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5860,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R Z2556 u117 117),Z4362,(R Z5370 u102 102)⟩,⟨⟨(R Z1365 u28 28),Z6743,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2954 121),(R (R u5 Z4727 5) u127 127),Z5501⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5634 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1805,Z7275,Z1805,Z1805⟩,Z3564,Z4979⟩,⟨⟨(R u80 Z689 80),(R (R Z5737 u102 102) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,(R Z2214 u44 44),(R u5 Z3915 5),(R Z5233 u93 93)⟩,⟨⟨Z1121,Z5996,Z1121,Z1121⟩,(R u116 Z2645 116),(R (R u5 Z4455 5) u117 117),(R Z5428 u93 93)⟩,⟨⟨Z1433,Z6849,Z1433,Z1433⟩,(R u57 Z3029 57),Z4808,(R Z5523 u93 93)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5652 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u116 Z1847 116),(R Z7740 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3639,(R Z4998 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5799,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u46 Z2296 46),Z4062,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R u84 Z1213 84),(R Z6264 u13 13),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2740 u37 37) u54 54) u61 61),(R Z4534 u102 102),Z5451⟩,⟨⟨Z1554,(R Z6892 u6 6),Z1554,Z1554⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4856 u102 102),(R (R Z5555 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u80 Z1649 80),Z7090,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z3333,(R Z4936 u127 127)⟩,⟨⟨Z522,Z5696,Z522,Z522⟩,Z2030,Z3806,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z917,(R (R Z5832 u109 109) u117 117),Z917,Z917⟩,(R u108 Z2485 108),Z4306,Z5345⟩,⟨⟨Z1322,(R Z6713 u6 6),Z1322,Z1322⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4670 u127 127),(R (R Z5487 u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R Z5606 u102 102),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u42 42),(R Z7217 u28 28),(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R (R Z1734 u2 2) u33 33) u42 42)⟩,Z3488,Z4961⟩,⟨⟨(R u108 Z582 108),(R (R Z5725 u102 102) u109 109),(R u108 Z582 108),(R u108 Z582 108)⟩,(R u121 Z2123 121),Z3863,(R Z5056 u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5865 u117 117) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R (R Z2585 u54 54) u58 58),(R Z4386 u93 93),(R (R Z5393 u109 109) u117 117)⟩,⟨⟨Z1388,Z6755,Z1388,Z1388⟩,(R u121 Z2958 121),(R Z4740 u102 102),Z5506⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5639 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1816,Z7538,Z1816,Z1816⟩,Z3579,Z4984⟩,⟨⟨(R u80 Z796 80),(R (R Z5743 u102 102) u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,(R u108 (R u106 Z2270 106) 108),(R u5 Z3947 5),(R Z5247 u102 102)⟩,⟨⟨Z1126,(R Z6068 u6 6),Z1126,Z1126⟩,Z2659,Z4478,(R Z5435 u109 109)⟩,⟨⟨Z1443,(R Z6857 u37 37),Z1443,Z1443⟩,(R u57 Z3033 57),Z4832,(R Z5530 u93 93)⟩⟩,⟨⟨⟨Z440,(R (R Z5659 u102 102) u117 117),Z440,Z440⟩,⟨(R u108 Z1859 108),(R Z7749 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3658,(R Z5005 u102 102)⟩,⟨⟨(R (R (R Z885 u2 2) u17 17) u20 20),(R Z5810 u127 127),(R (R (R Z885 u2 2) u17 17) u20 20),(R (R (R Z885 u2 2) u17 17) u20 20)⟩,(R u62 (R u46 Z2362 46) 62),Z4098,(R Z5316 u102 102)⟩,⟨⟨(R u84 Z1225 84),(R Z6292 u13 13),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u126 Z2813 126),(R Z4590 u109 109),(R (R Z5456 u102 102) u109 109)⟩,⟨⟨(R (R Z1579 u15 15) u23 23),(R Z6896 u6 6),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,(R u126 Z3199 126),(R Z4876 u109 109),(R (R Z5564 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5587 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z1689 65),(R Z7128 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3341,(R Z4941 u102 102)⟩,⟨⟨Z543,(R Z5701 u127 127),Z543,Z543⟩,Z2047,Z3828,Z5037⟩,⟨⟨(R (R (R Z943 u3 3) u17 17) u23 23),(R (R Z5836 u109 109) u127 127),(R (R (R Z943 u3 3) u17 17) u23 23),(R (R (R Z943 u3 3) u17 17) u23 23)⟩,Z2507,(R Z4326 u102 102),Z5349⟩,⟨⟨(R Z1337 u122 122),(R Z6724 u6 6),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u116 Z2917 116),(R Z4694 u117 117),Z5491⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5622,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u106 Z1758 106),(R Z7249 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3498,(R Z4967 u93 93)⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R (R Z5729 u102 102) u109 109),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,(R u108 (R u106 Z2177 106) 108),Z3875,Z5215⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R (R Z5870 u117 117) u127 127),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,(R Z2611 u122 122),(R (R (R u5 Z4407 5) u93 93) u117 117),(R Z5419 u93 93)⟩,⟨⟨Z1393,(R Z6808 u28 28),Z1393,Z1393⟩,(R u121 Z2962 121),Z4748,(R (R Z5510 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z5643 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1822,(R Z7594 u28 28),Z1822,Z1822⟩,Z3594,Z4988⟩,⟨⟨(R u80 Z804 80),(R (R Z5747 u102 102) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,(R u108 (R u106 Z2279 106) 108),Z4002,(R Z5263 u102 102)⟩,⟨⟨(R u71 Z1169 71),Z6208,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u116 (R u84 Z2701 84) 116),Z4502,(R Z5439 u117 117)⟩,⟨⟨(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),(R Z6869 u37 37),(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61)⟩,(R u121 Z3058 121),(R Z4838 u102 102),(R (R Z5535 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u106 Z473 106),Z5673,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R Z7767 u28 28),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117)⟩,Z3756,(R Z5009 u102 102)⟩,⟨⟨(R u84 Z892 84),Z5814,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2401,(R u5 Z4195 5),(R Z5326 u127 127)⟩,⟨⟨(R u57 Z1239 57),Z6432,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2826,(R Z4618 u127 127),(R (R Z5460 u102 102) u117 117)⟩,⟨⟨Z1606,(R (R Z6907 u6 6) u28 28),Z1606,Z1606⟩,Z3231,(R Z4890 u117 117),(R Z5569 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5576 u93 93) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z1635 80),(R (R Z6994 u6 6) u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u126 Z3303 126),(R Z4903 u127 127)⟩,⟨⟨(R u106 Z484 106),(R Z5682 u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u71 Z2012 71),Z7788,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3778,Z5023⟩,⟨⟨(R u84 Z903 84),(R Z5821 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z2425 u15 15) u39 39),(R (R u5 Z4259 5) u93 93),(R Z5333 u93 93)⟩,⟨⟨(R u121 Z1271 121),(R Z6492 u21 21),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4634 u109 109) u117 117),Z5476⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5599 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z1700 65),Z7147,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3413,(R Z4952 u93 93)⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z5717 u102 102) u109 109),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,Z2081,Z3835,Z5042⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5851 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u121 Z2542 121),(R (R u5 Z4355 5) u117 117),(R Z5366 u102 102)⟩,⟨⟨Z1355,(R Z6738 u28 28),Z1355,Z1355⟩,(R u57 Z2946 57),(R (R u5 Z4707 5) u127 127),(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5631 u109 109) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1790 u3 3) u39 39),Z7257,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,Z3545,(R Z4974 u93 93)⟩,⟨⟨Z652,(R (R Z5734 u102 102) u117 117),Z652,Z652⟩,(R Z2210 u44 44),Z3884,(R Z5226 u93 93)⟩,⟨⟨(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),Z5964,(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54)⟩,(R Z2635 u52 52),(R Z4438 u109 109),(R Z5425 u93 93)⟩,⟨⟨(R u84 Z1428 84),(R Z6845 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u57 Z3020 57),Z4793,(R (R Z5517 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5649 u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7690 u28 28),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3617,Z4995⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z5793 u109 109),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,(R u108 (R u106 Z2284 106) 108),Z4038,Z5301⟩,⟨⟨Z1197,(R Z6252 u13 13),Z1197,Z1197⟩,(R u116 (R u84 Z2711 84) 116),(R Z4526 u102 102),Z5447⟩,⟨⟨(R u126 Z1545 126),(R Z6888 u6 6),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4851 u102 102) u109 109),(R (R Z5540 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5580 u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z1642 80),(R Z7011 u6 6),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R Z3315 u127 127),Z4928⟩,⟨⟨Z503,Z5690,Z503,Z503⟩,⟨(R u71 Z2019 71),(R Z7818 u37 37),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3789,(R Z5029 u109 109)⟩,⟨⟨Z908,(R Z5829 u109 109),Z908,Z908⟩,Z2454,(R u5 Z4291 5),(R (R Z5339 u93 93) u127 127)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6656 u37 37),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2877 u117 117) u127 127),(R u5 Z4655 5),(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5603 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1706,Z7164,Z1706,Z1706⟩,Z3433,(R Z4958 u109 109)⟩,⟨⟨Z574,(R Z5722 u102 102),Z574,Z574⟩,(R u121 (R u106 Z2112 106) 121),Z3860,(R Z5052 u117 117)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5861 u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2560,(R (R u5 Z4371 5) u93 93),(R (R Z5372 u102 102) u127 127)⟩,⟨⟨Z1372,Z6745,Z1372,Z1372⟩,(R u121 Z2955 121),(R Z4730 u127 127),(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5635,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1813,(R (R (R Z7333 u13 13) u21 21) u28 28),Z1813,Z1813⟩,Z3570,(R Z4980 u102 102)⟩,⟨⟨(R u80 Z690 80),(R (R Z5739 u102 102) u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,(R u108 Z2224 108),(R u5 Z3927 5),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨Z1123,(R Z6008 u37 37),Z1123,Z1123⟩,(R u116 Z2647 116),(R u5 Z4459 5),(R Z5429 u93 93)⟩,⟨⟨(R u84 Z1434 84),Z6851,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u57 Z3030 57),(R Z4809 u117 117),(R (R Z5524 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5654 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u108 Z1849 108),(R Z7741 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3642,(R Z5001 u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5803 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u62 (R u46 Z2351 46) 62),Z4074,(R Z5312 u127 127)⟩,⟨⟨(R u84 Z1219 84),(R Z6268 u13 13),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R u5 Z4535 5) u102 102),Z5452⟩,⟨⟨Z1557,(R Z6893 u6 6),Z1557,Z1557⟩,(R u116 (R u108 Z3117 108) 116),(R Z4857 u102 102),(R Z5556 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5584 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1650,Z7102,Z1650,Z1650⟩,Z3335,Z4937⟩,⟨⟨Z535,(R Z5698 u117 117),Z535,Z535⟩,Z2041,Z3823,(R Z5033 u109 109)⟩,⟨⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R Z5833 u109 109) u117 117),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23)⟩,(R u108 (R u80 Z2487 80) 108),(R Z4310 u127 127),Z5346⟩,⟨⟨Z1326,(R Z6714 u6 6),Z1326,Z1326⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R u5 Z4679 5) u117 117),Z5488⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R Z5607 u102 102) u127 127),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R u106 Z1740 106),Z7224,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z3489,(R Z4962 u117 117)⟩,⟨⟨(R u80 Z584 80),(R (R Z5726 u102 102) u109 109),(R u80 Z584 80),(R u80 Z584 80)⟩,(R u121 Z2125 121),Z3864,(R Z5208 u93 93)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5866,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R u5 Z4391 5) u93 93) u109 109),(R Z5394 u109 109)⟩,⟨⟨Z1389,Z6756,Z1389,Z1389⟩,(R u121 Z2959 121),Z4744,(R Z5507 u127 127)⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),Z5640,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1817,(R Z7588 u28 28),Z1817,Z1817⟩,Z3589,Z4985⟩,⟨⟨(R u80 Z798 80),(R Z5744 u102 102),(R u80 Z798 80),(R u80 Z798 80)⟩,(R u108 (R u106 Z2271 106) 108),(R u5 Z3955 5),(R Z5257 u127 127)⟩,⟨⟨Z1128,(R (R Z6080 u6 6) u37 37),Z1128,Z1128⟩,Z2665,(R Z4482 u109 109),Z5436⟩,⟨⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z6860,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,(R u57 Z3034 57),(R Z4834 u117 117),(R (R Z5531 u93 93) u127 127)⟩⟩,⟨⟨⟨Z452,(R Z5660 u102 102),Z452,Z452⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z7751 u28 28),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z3716,(R Z5006 u102 102)⟩,⟨⟨(R (R Z886 u17 17) u20 20),(R Z5811 u117 117),(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,(R u62 (R u46 Z2364 46) 62),(R u5 Z4103 5),Z5318⟩,⟨⟨(R u84 Z1226 84),(R Z6404 u21 21),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u126 Z2816 126),Z4594,(R Z5457 u102 102)⟩,⟨⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z6898 u6 6),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u126 Z3203 126),(R Z4880 u109 109),(R (R (R Z5565 u93 93) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z1692 65),(R Z7130 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3351,Z4943⟩,⟨⟨(R Z544 u79 79),(R Z5702 u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,Z2076,Z3829,(R Z5038 u117 117)⟩,⟨⟨(R u84 Z945 84),(R Z5842 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u57 Z2509 57),Z4334,(R Z5351 u127 127)⟩,⟨⟨(R Z1338 u122 122),(R Z6726 u6 6),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u116 Z2921 116),(R (R u5 Z4695 5) u117 117),(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5623,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R Z1761 u102 102),(R Z7250 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z3500,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R (R Z5730 u102 102) u109 109),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3880,(R Z5218 u117 117)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z5871 u117 117) u127 127),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2613,(R (R u5 Z4411 5) u93 93),(R (R Z5420 u93 93) u102 102)⟩,⟨⟨Z1421,(R Z6839 u28 28),Z1421,Z1421⟩,(R u121 Z2963 121),Z4778,(R (R Z5513 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u80 (R u71 Z368 71) 80),Z5645,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1825,Z7604,Z1825,Z1825⟩,Z3610,(R Z4990 u127 127)⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z5748 u102 102) u117 117),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,(R u108 (R u106 Z2280 106) 108),Z4014,(R (R Z5267 u102 102) u127 127)⟩,⟨⟨(R u71 Z1171 71),(R Z6212 u37 37),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u116 (R u84 Z2702 84) 116),Z4506,Z5440⟩,⟨⟨(R u126 Z1539 126),Z6875,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u121 Z3059 121),Z4842,(R (R Z5536 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u106 Z476 106),Z5675,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z7769,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z3760,(R Z5010 u102 102)⟩,⟨⟨(R u84 Z894 84),(R Z5815 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2402,(R (R u5 Z4199 5) u93 93),(R Z5327 u93 93)⟩,⟨⟨(R u57 Z1242 57),(R Z6452 u21 21),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2827,(R (R u5 Z4623 5) u109 109),(R Z5461 u102 102)⟩,⟨⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6910 u6 6),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z3232 u61 61) u64 64),(R Z4894 u117 117),(R (R Z5571 u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15823 ok15823)
