import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s43990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441003) (lf 12751241278) (lf 57349)) (node (lf 87046201075363972919820304) (lf 8486313005409049673752) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 9150449851752004452406) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545428901930) (lf 1130525563669954602) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7379382255801213173892) (lf 963856091493089308) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637733541) (lf 6715425576528734748700) (lf 15637733541) (lf 15637733541)) (node (lf 15839396042) (lf 8855464081656258527296) (lf 15839396042) (lf 15839396042)) (node (lf 2023651) (lf 104462731952136) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 864791188308672519) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 1116978477548781596) (lf 12819226795) (lf 12819226795)) (node (lf 1761481) (lf 1035947768177016922) (lf 1761481) (lf 1761481)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795))) (node (node (lf 2080612379) (lf 119856096428122) (lf 2080612379) (lf 2080612379)) (node (lf 105015642841255) (lf 9150666019036560490540) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 137998776172566) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 7674755349754201849888) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597573) (lf 3408249) (lf 15570878534) (lf 1597573)) (node (lf 11208532131) (lf 8043645190834743672856) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 981884780768084022) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211023) (lf 2056424) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293082253) (lf 810742494416699399) (lf 95118293082253) (lf 95118293082253)) (node (lf 7181017131) (lf 8412535038512355262492) (lf 7181017131) (lf 7181017131)) (node (lf 14027448523) (lf 8412697192288196706376) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 8191246156226359771144) (lf 7986667575) (lf 7986667575))) (node (node (lf 1482899) (lf 900825487919087680) (lf 1482899) (lf 1482899)) (node (lf 91882494649641645491191824) (lf 819749696624312364) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107521051) (lf 1035953265735155812) (lf 6107521051) (lf 6107521051)) (node (lf 3211535) (lf 122055857782806) (lf 3211535) (lf 3211535))) (node (node (lf 1946378253) (lf 1117018060974129252) (lf 1946378253) (lf 1946378253)) (node (lf 172626681348122) (lf 8486367063997741006900) (lf 172626681348122) (lf 172626681348122)) (node (lf 65428391780391) (lf 1130514567479771162) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440961) (lf 15570599972) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 109960223064075) (lf 7674737351848366751806) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 8486466127796380549144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 8855473083357955145782) (lf 1646665) (lf 1646665)) (node (lf 1080995317645164718) (lf 1130534361642156102) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 94567328989228) (lf 1187975) (lf 1187975)) (node (lf 1351106279510409228) (lf 900805693824106524) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192721) (lf 1080973869248757832) (lf 62128917192721) (lf 62128917192721)) (node (lf 140754200477928) (lf 7010501415318493364236) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 47832447000599) (lf 109960223260744) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174817457) (lf 8043681230626878980140) (lf 16174817457) (lf 16174817457)) (node (lf 6510338127) (lf 1130496974085505032) (lf 6510338127) (lf 6510338127)) (node (lf 3293467) (lf 1044928582373425178) (lf 3293467) (lf 3293467))) (node (node (lf 6375612447) (lf 1117024658312331376) (lf 6375612447) (lf 6375612447)) (node (lf 4228309039) (lf 963869283418030132) (lf 4228309039) (lf 4228309039)) (node (lf 135805726941351) (lf 138004279853088) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 127554489450534) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 83572212629528) (lf 1071984267951456326) (lf 1368199)) (node (lf 56628540203047) (lf 8855473066865280729112) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044949476249747592) (lf 8486466149786613104704) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 141303419314385) (lf 7305586267904576503816) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2214731789) (lf 98965106982964) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 981870487788011548) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 9150611998930776129622) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249018049) (lf 9395798028) (lf 17249018049) (lf 17249018049))) (node (node (lf 1253401) (lf 1026938372113596502) (lf 1253401) (lf 1253401)) (node (lf 169328347856932) (lf 981879283881033772) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332689952801) (lf 1130500272888872972) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 8781415878990712094752) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 7084324427007554584600) (lf 14966841503) (lf 14966841503)) (node (lf 1441187619047604256) (lf 8855464075059188760628) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136904835915977) (lf 16845684774) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 1044939578563608618) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3285391) (lf 122058542137406) (lf 548869)) (node (lf 106113677893785) (lf 7084369463003828371480) (lf 106113677893785) (lf 106113677893785)) (node (lf 13624729795) (lf 8412616117599299239990) (lf 13624729795) (lf 13624729795)) (node (lf 1974509) (lf 1130507971886301232) (lf 1974509) (lf 1974509))) (node (node (lf 352267) (lf 85771235885084) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 8043591149838238384156) (lf 11879620745) (lf 11879620745)) (node (lf 15839395980) (lf 9150620994035402981440) (lf 15839395980) (lf 15839395980)) (node (lf 1859763) (lf 114358336749576) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 963870384875814966) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 7379508371979579588652) (lf 16040583343) (lf 16040583343)) (node (lf 14430052505) (lf 1117012562409242714) (lf 14430052505) (lf 14430052505)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529))) (node (node (lf 6107127827) (lf 125351037239307) (lf 6107127827) (lf 6107127827)) (node (lf 135802505322663) (lf 8043600170231632674868) (lf 135802505322663) (lf 135802505322663)) (node (lf 1603336999258325028) (lf 1130525562327777302) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424567) (lf 91270471270436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3506553) (lf 15570911306) (lf 1597575)) (node (lf 11476983971) (lf 864774698452910104) (lf 11476983971) (lf 11476983971)) (node (lf 113812943986883) (lf 8855419040162426601526) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076833839) (lf 1130514569895690302) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11610988677) (lf 900814488306286599) (lf 11610988677) (lf 11610988677)) (node (lf 783720904639398026) (lf 9150404801462079504412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 1026930672914923592) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 1044949471886704648) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253509) (lf 1035933476472012864) (lf 1253509) (lf 1253509)) (node (lf 106114751783085) (lf 8855256905078282829868) (lf 106114751783085) (lf 106114751783085)) (node (lf 137453853434058) (lf 1117018059967381604) (lf 137453853434058) (lf 137453853434058)) (node (lf 3326223) (lf 909809593067536406) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 126450951569419) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058221) (lf 7896107282434980642868) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563297027211302) (lf 1130534358689366042) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 1044946175230820388) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122437) (lf 810731499300257799) (lf 8191291221909447508030) (lf 1122437)) (node (lf 99517413499043) (lf 8412697165899917639704) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120437257) (lf 9150666024534118629430) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713616) (lf 1130534361910591562) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1302667) (lf 819754091852234763) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 8855337961075482624028) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901350691461298454544) (lf 8412697199984778100822) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056381) (lf 7010510422517748121612) (lf 2056381) (lf 2056381))) (node (node (lf 84023517546408279848181766) (lf 1035937874518523976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 900814490588217388) (lf 1466419) (lf 1466419)) (node (lf 6376054863) (lf 1130512367248523272) (lf 6376054863) (lf 6376054863)) (node (lf 3244321) (lf 111061009776666) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 7084252369413516525592) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 8412697181293080428596) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870068535266394278) (lf 1130500274499485732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 96768432144426) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40133852209157) (lf 1080947480969019403) (lf 1071984268622544976) (lf 40133852209157)) (node (lf 10847144912193109417990) (lf 9150666008041444212760) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175328513094792527882) (lf 981890278326222912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9445818464107210014896) (lf 87970057289736) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288473609) (lf 1026919680415924276) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 1035913683048071196) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 1080981565830152278) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 122055186694156) (lf 3187075) (lf 3187075))) (node (node (lf 153933775577096) (lf 117654858416139) (lf 153933775577096) (lf 153933775577096)) (node (lf 20669964324) (lf 1035922479141093420) (lf 20669964324) (lf 20669964324)) (node (lf 6913040483) (lf 1130514566540247052) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 108862389141536) (lf 3391789) (lf 3391789))) (node (node (lf 53328528793629) (lf 8412490000317058220056) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691323553) (lf 9150620987438333214772) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789388489) (lf 1130514568285077542) (lf 132506789388489) (lf 132506789388489)) (node (lf 3514795) (lf 1044957170749915178) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3441009) (lf 13556596804) (lf 286739)) (node (lf 864779649745649816) (lf 819738701508034584) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 55530236715075) (lf 9150485880549023481910) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941677) (lf 1130525564072607792) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 1035913685262712860) (lf 1400971) (lf 1400971)) (node (lf 96768164659336) (lf 810733701947621404) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 8043744296414825070664) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 855758700554993672) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269907) (lf 100064887046198) (lf 1269907) (lf 1269907)) (node (lf 62125695688749) (lf 8412526040109193527340) (lf 62125695688749) (lf 62125695688749)) (node (lf 2039961) (lf 1080989262411497568) (lf 2039961) (lf 2039961)) (node (lf 3326217) (lf 8191102048734865047574) (lf 3326217) (lf 3326217))) (node (node (lf 711654513434574986) (lf 131950455947360) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1107989974220161174) (lf 819754095341912116) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1062977070778040484) (lf 1130493676758532122) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3391803) (lf 7010555471708161441828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3416479) (lf 130855843250256) (lf 1335443)) (node (lf 15235113123) (lf 8412616101106624823320) (lf 15235113123) (lf 15235113123)) (node (lf 127007486173379) (lf 100062672453686) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927727) (lf 1130534361105285182) (lf 7449927727) (lf 7449927727))) (node (node (lf 385041) (lf 963864884028997643) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 864776896805077020) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1117002666804510792) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 8781325796003048243212) (lf 2039929) (lf 2039929))) (node (node (lf 1482909) (lf 1116998269764829248) (lf 1482909) (lf 1482909)) (node (lf 132504104607919) (lf 8043645201829859950636) (lf 132504104607919) (lf 132504104607919)) (node (lf 794715) (lf 9150666050922397696102) (lf 794715) (lf 794715)) (node (lf 3293463) (lf 6272613645666841002010) (lf 3293463) (lf 3293463))) (node (node (lf 12684894365) (lf 1117019160754192486) (lf 12684894365) (lf 12684894365)) (node (lf 1564735) (lf 8486403092794760036404) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 1130500274231050272) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 104464745218086) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1351813) (lf 864774700399067160) (lf 127556905418820) (lf 1351813)) (node (lf 15369347237) (lf 1026904284635856920) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614601) (lf 8412616123096857378880) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192107241) (lf 138004280361054) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1433735) (lf 900818890580885556) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 8412679153700431380508) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948553) (lf 9150566962934502342742) (lf 16174948553) (lf 16174948553)) (node (lf 140754267504828) (lf 7010528436916257636364) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 100615985488019) (lf 1117002667811340360) (lf 100615985488019) (lf 100615985488019)) (node (lf 450611) (lf 8412679162496524402732) (lf 450611) (lf 450611)) (node (lf 122610177982670) (lf 138004279656456) (lf 122610177982670) (lf 122610177982670)) (node (lf 3162407) (lf 130852219371546) (lf 3162407) (lf 3162407))) (node (node (lf 10805829783) (lf 702645111196188696) (lf 10805829783) (lf 10805829783)) (node (lf 105565935550622) (lf 9150566944242804670516) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076870067985174806694) (lf 1130512369127571492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 11409063978) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205138888510980100) (lf 774704907143184412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 7379472334386467536924) (lf 12282355879) (lf 12282355879)) (node (lf 14698537163) (lf 9150566950839874437184) (lf 14698537163) (lf 14698537163)) (node (lf 9445818463007429755056) (lf 6272631650169745866760) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5436219409) (lf 98965107064884) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 8486529180390187106332) (lf 4228243495) (lf 4228243495)) (node (lf 14967038151) (lf 1035947767908532314) (lf 14967038151) (lf 14967038151)) (node (lf 3252619) (lf 8781505939988143390732) (lf 3252619) (lf 3252619))) (node (node (lf 88520954929289) (lf 119853210615815) (lf 88520954929289) (lf 88520954929289)) (node (lf 103366241173668) (lf 1026915280154820652) (lf 103366241173668) (lf 103366241173668)) (node (lf 7181492323) (lf 1130488178931875862) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 15570567200) (lf 3178801) (lf 3178801))) (node (node (lf 35736342732825) (lf 9150359763266782461976) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197630113) (lf 7379562420672666271798) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803273) (lf 1130534359494672422) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457381) (lf 108863462883376) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 15972810820) (lf 1106053)) (node (lf 1335331) (lf 8855256894083166552088) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 8486466144289054965814) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856929871) (lf 16845946950) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9887580933094851559428) (lf 85771235967004) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 127555161342088) (lf 7379517370382741323804) (lf 127555161342088) (lf 127555161342088)) (node (lf 7449731147) (lf 963880278534307912) (lf 7449731147) (lf 7449731147)) (node (lf 974935) (lf 1044939576281907208) (lf 974935) (lf 974935))) (node (node (lf 12013756563) (lf 100064887128118) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446929) (lf 7084369473998944649260) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376087627) (lf 1117019159478976608) (lf 6376087627) (lf 6376087627)) (node (lf 3260685) (lf 10066886678) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 136348770959456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4228210715) (lf 7896071253637961613364) (lf 4228210715) (lf 4228210715)) (node (lf 1892455) (lf 16845586458) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 108862657576996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3441023) (lf 891817184522174526) (lf 1089541)) (node (lf 55528894275619) (lf 9150485864056349065240) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 1026920777712959542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436235982) (lf 1130514570432561222) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647199) (lf 94564442800139) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 8855301932278463594524) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 9150611991234194735176) (lf 62127843434569) (lf 62127843434569)) (node (lf 3080313) (lf 8781343810401557757964) (lf 3080313) (lf 3080313))) (node (node (lf 30238247673875) (lf 963880277192015883) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766673) (lf 864785693569187884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 1130488177992351752) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 93468823470106) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 136347495776267) (lf 1302559) (lf 1302559)) (node (lf 532543) (lf 8043744285419708792884) (lf 532543) (lf 532543)) (node (lf 131407143526599) (lf 1130512368859136032) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 114360350015526) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 963853892469833752) (lf 8191291226307494019142) (lf 319495)) (node (lf 125906229502117) (lf 1116976278525444120) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077641) (lf 9150485886046581620800) (lf 15638077641) (lf 15638077641)) (node (lf 132507191877809) (lf 6493884492663606050824) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695919) (lf 963869282075574283) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 9150548916650155622428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080978823360086160) (lf 1080981565830070358) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 210014640521278) (lf 96766418878476) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7895918115861830975622) (lf 117656804655190) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388643) (lf 9150548925446248644652) (lf 12282388643) (lf 12282388643)) (node (lf 122609909481630) (lf 1130491476795719692) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309863) (lf 7674593220167616217120) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 8855139800492854706200) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 1080962874132398132) (lf 1581121) (lf 1581121)) (node (lf 15638257893) (lf 138004279885860) (lf 15638257893) (lf 15638257893)) (node (lf 3490139) (lf 122057199960106) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490004101) (lf 864776899422322716) (lf 13490004101) (lf 13490004101)) (node (lf 127005875364007) (lf 8486276978811053899804) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906513099) (lf 1080969471202164800) (lf 15906513099) (lf 15906513099)) (node (lf 811059) (lf 93467615510536) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1080962875944468532) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 1035913683316555804) (lf 11879702695) (lf 11879702695)) (node (lf 14430036119) (lf 8486529214475047567450) (lf 14430036119) (lf 14430036119)) (node (lf 3350935) (lf 1044946173620207628) (lf 3350935) (lf 3350935))) (node (node (lf 1319065) (lf 1035947770123173978) (lf 1319065) (lf 1319065)) (node (lf 34638307581975) (lf 8855473077860397006892) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789603) (lf 1130496975025029142) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 127554086797344) (lf 3375413) (lf 3375413))) (node (node (lf 53328528744465) (lf 7896017195049270280216) (lf 53328528744465) (lf 53328528744465)) (node (lf 9445602264933595480224) (lf 8412580088802280210486) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9150666052579048063176) (lf 138000118349866) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424615) (lf 15570698288) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90117) (lf 3457387) (lf 108864402407486) (lf 90117)) (node (lf 87046201075363972919787536) (lf 810731502924365848) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 7896107283534492270646) (lf 5033730115) (lf 5033730115)) (node (lf 1630361895557480490) (lf 138004279935018) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1138699) (lf 981870490002604060) (lf 1138699) (lf 1138699)) (node (lf 11879637129) (lf 7084360458003596869660) (lf 11879637129) (lf 11879637129)) (node (lf 13960298636) (lf 9150611986836148224064) (lf 13960298636) (lf 13960298636)) (node (lf 2023603) (lf 9127362568) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 864791188308672523) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 9150666010240467468316) (lf 16040452267) (lf 16040452267)) (node (lf 2040023) (lf 8855473103149164445786) (lf 2040023) (lf 2040023)) (node (lf 3547567) (lf 8191048005539336503318) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 1080983766665396314) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642841239) (lf 7084369478396991160372) (lf 105015642841239) (lf 105015642841239)) (node (lf 55531981545509) (lf 1130512368188047382) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522869) (lf 8191264183819008819232) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3424633) (lf 130855172161606) (lf 1138823)) (node (lf 11476967587) (lf 864774697781821464) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 8412697182392592056374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 16846274670) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279629) (lf 810742494416699403) (lf 10537279629) (lf 10537279629)) (node (lf 7181033515) (lf 8486322014807327686684) (lf 7181033515) (lf 7181033515)) (node (lf 14027448519) (lf 981894677043822664) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 1044943974328483848) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147990681) (lf 963875882433953856) (lf 12147990681) (lf 12147990681)) (node (lf 11216124835161333678096) (lf 8412535047308448284716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909840411) (lf 8855473108646722584676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 15570485270) (lf 3244303) (lf 3244303))) (node (node (lf 2214830093) (lf 1117018059967332363) (lf 2214830093) (lf 2214830093)) (node (lf 12953559221) (lf 864790091615698996) (lf 12953559221) (lf 12953559221)) (node (lf 61029808136231) (lf 1130517866014703642) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 130852890460196) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 9060483083) (lf 8191246185913173721150) (lf 4630618117)) (node (lf 11611185315) (lf 8855401009271242670104) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 9150620988537844842550) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407076245678) (lf 1130517869235929162) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 1080958477897957420) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 8412616103305648078876) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 1117002666804592712) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056411) (lf 7453223273088327909388) (lf 2056411) (lf 2056411))) (node (node (lf 47832447049751) (lf 109960491696200) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174686353) (lf 900814489917128748) (lf 16174686353) (lf 16174686353)) (node (lf 6510338079) (lf 1130500272620437512) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 8781415875692177211418) (lf 3440925) (lf 3440925))) (node (node (lf 2080595991) (lf 6346382606463792283672) (lf 2080595991) (lf 2080595991)) (node (lf 516151) (lf 8855401024664405458996) (lf 516151) (lf 516151)) (node (lf 131407143297191) (lf 1130534359092019232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 1044943976341749798) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 1026904287253135384) (lf 1044949476315889738) (lf 1630343)) (node (lf 10846928735012479320070) (lf 9150620972045170425880) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 963875880487796800) (lf 1663051) (lf 1663051)) (node (lf 132506789224625) (lf 7453160220494521352200) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 98962489376779) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 8855419025868775440412) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 1035945569153761366) (lf 1761367) (lf 1761367)) (node (lf 17248952513) (lf 108861046964236) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143619768329) (lf 1035945571099918422) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347856932) (lf 8855419034664868462636) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510223393) (lf 16845471756) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 96767761055776) (lf 3260715) (lf 3260715))) (node (node (lf 8191210140627843104918) (lf 7379472332187444281368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222913568) (lf 9150611980239078457396) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712016103) (lf 1130507971215212582) (lf 16712016103) (lf 16712016103)) (node (lf 3342687) (lf 8781505956480817807402) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286727) (lf 3342703) (lf 15570812990) (lf 286727)) (node (lf 106113677893777) (lf 7379517368183718068248) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 8486403093894271664182) (lf 15235342531) (lf 15235342531)) (node (lf 16175177901) (lf 1130512369932877872) (lf 16175177901) (lf 16175177901))) (node (node (lf 614411) (lf 1026906486007955484) (lf 614411) (lf 614411)) (node (lf 15637815461) (lf 810733701276532764) (lf 15637815461) (lf 15637815461)) (node (lf 1695823) (lf 1080969471202246720) (lf 1695823) (lf 1695823)) (node (lf 137455464104114) (lf 122054918258696) (lf 137455464104114) (lf 137455464104114))) (node (node (lf 1812127763) (lf 981884783653765174) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 7896017206044386557996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711868569) (lf 9150666044325327929434) (lf 16711868569) (lf 16711868569)) (node (lf 3227913) (lf 90170020102166) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 126452897726560) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 819754094670823476) (lf 135802505322647) (lf 135802505322647)) (node (lf 1603336999258325028) (lf 138004279771158) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506487) (lf 93469494558756) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204363) (lf 3539321) (lf 130855440597066) (lf 1204363)) (node (lf 12013854883) (lf 8855301930079440338968) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 9150566945342316298294) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960527) (lf 1130517868430622782) (lf 7449960527) (lf 7449960527))) (node (node (lf 11611119757) (lf 900814492534374444) (lf 11611119757) (lf 11611119757)) (node (lf 95669055742090) (lf 7379562406379015110684) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966972619) (lf 1035937872303882312) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 1044957168468213768) (lf 16577781943) (lf 16577781943))) (node (node (lf 1482905) (lf 1035933474257109003) (lf 1482905) (lf 1482905)) (node (lf 132503030849709) (lf 9150404810258172526636) (lf 132503030849709) (lf 132503030849709)) (node (lf 137453853434010) (lf 9150666049822886068324) (lf 137453853434010) (lf 137453853434010)) (node (lf 3162391) (lf 8191246163922941165590) (lf 3162391) (lf 3162391))) (node (node (lf 10537361549) (lf 1080990361923141643) (lf 10537361549) (lf 10537361549)) (node (lf 12685058205) (lf 8043681235024925491252) (lf 12685058205) (lf 12685058205)) (node (lf 131407277777123) (lf 1130493677161185312) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195205) (lf 1071984265669754916) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 810731504870522904) (lf 1071984267414585406) (lf 11074084997)) (node (lf 125905692565667) (lf 981868288764755992) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477224663142154248) (lf 7896107289032050409536) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 202317723713584) (lf 1130525566220091472) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433739) (lf 864790088797028359) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 9150485866255372320796) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 8486484176279750525014) (lf 14027448521) (lf 14027448521)) (node (lf 2105581) (lf 7453232280287582666764) (lf 2105581) (lf 2105581))) (node (node (lf 84023517546408279781031942) (lf 1035937874786959432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 8855337969871575646252) (lf 3691421747) (lf 3691421747)) (node (lf 105784551419033653416149022) (lf 1130514566271811592) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 114359544709146) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 7379400274593406222360) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372703) (lf 8486484157588052852788) (lf 106115691372703) (lf 106115691372703)) (node (lf 8781695141208057757862) (lf 16845668388) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211601) (lf 7010555475006696325162) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40133852274697) (lf 1116976279532273688) (lf 1071984269562069086) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 6641602571436743295004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328519692063694858) (lf 8412697187890150195264) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8892402629997261095088) (lf 7674566185375712411656) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957257) (lf 1035926879402246196) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 85769021292572) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672326) (lf 1117010363385987158) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 15570403340) (lf 3195139) (lf 3195139))) (node (node (lf 10805780631) (lf 1080981567373705302) (lf 10805780631) (lf 10805780631)) (node (lf 12685058227) (lf 94565114314796) (lf 12685058227) (lf 12685058227)) (node (lf 7181475939) (lf 1130517865075179532) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 111061412429856) (lf 3440941) (lf 3440941))) (node (node (lf 35736342749209) (lf 8486276976612030644248) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744817) (lf 1080962874132480052) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175145189) (lf 1130517866820010022) (lf 16175145189) (lf 16175145189)) (node (lf 3375461) (lf 1071984266072408106) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 13959299140) (lf 548883)) (node (lf 864779649745649808) (lf 8412535036313332006936) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1459205866317692932) (lf 8043744286519220420662) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1957999) (lf 138004279984176) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 1035913683047514123) (lf 1663115) (lf 1663115)) (node (lf 127555161342116) (lf 8855247889082935050268) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449747535) (lf 963880277863219272) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 7305766411889671651336) (lf 8121147479) (lf 8121147479))) (node (node (lf 1466515) (lf 1026920777309929483) (lf 1466515) (lf 1466515)) (node (lf 62126769446959) (lf 8486313016404165951532) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711753881) (lf 1117018059967332448) (lf 16711753881) (lf 16711753881)) (node (lf 3178765) (lf 93468555034646) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 131948912312331) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107986125593821334) (lf 8855256909476329340980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 127558718603428) (lf 1130494776270176282) (lf 127558718603428) (lf 127558718603428)) (node (lf 3440955) (lf 1044931881579446308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3359103) (lf 15571075166) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8486403077401597247512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 1080963973644025910) (lf 127008023044291) (lf 127008023044291)) (node (lf 110620845065368920025317422) (lf 138002668585028) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647185) (lf 963864887586111532) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 8412580074508629049372) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 8486529204579442917448) (lf 16040845519) (lf 16040845519)) (node (lf 25233924214) (lf 6272586616372495335436) (lf 25233924214) (lf 25233924214))) (node (node (lf 1482885) (lf 1116998270033264704) (lf 1482885) (lf 1482885)) (node (lf 12953460909) (lf 864785692898099244) (lf 12953460909) (lf 12953460909)) (node (lf 745501) (lf 1117024657037197418) (lf 745501) (lf 745501)) (node (lf 3326231) (lf 87971265249306) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638221) (lf 131948912394247) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592311) (lf 900818888634728500) (lf 4362592311) (lf 4362592311)) (node (lf 131407277777063) (lf 16845635616) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 11140628518) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 864774695634010123) (lf 127557308121156) (lf 1105927)) (node (lf 12148056197) (lf 1035911484024815640) (lf 12148056197) (lf 12148056197)) (node (lf 15638012103) (lf 8486403099391829803072) (lf 15638012103) (lf 15638012103)) (node (lf 132507192074449) (lf 1130534363252768862) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695879) (lf 900818886352863243) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 8486466129995403804700) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 1026938369496318038) (lf 14027399313) (lf 14027399313)) (node (lf 7449862207) (lf 8191120057635816423436) (lf 7449862207) (lf 7449862207))) (node (node (lf 118209782145171) (lf 1117002668079775816) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282405043) (lf 8486466138791496826924) (lf 12282405043) (lf 12282405043)) (node (lf 1004422578034032798) (lf 1130534357481406472) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211559) (lf 8191210137324945391642) (lf 3211559) (lf 3211559))) (node (node (lf 12819112095) (lf 8412417942723020161048) (lf 12819112095) (lf 12819112095)) (node (lf 105565935485086) (lf 1026919677798645812) (lf 105565935485086) (lf 105565935485086)) (node (lf 132506789404901) (lf 1130514568150859812) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342675) (lf 108863060230186) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740205143287027277830) (lf 810733698323546123) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 7895981168451274506268) (lf 15503581351) (lf 15503581351)) (node (lf 14698504387) (lf 1026926274868412480) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 6493992579054663139336) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 98963160465419) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 1026906484061798428) (lf 7449468967) (lf 7449468967)) (node (lf 16577716439) (lf 119853881753690) (lf 16577716439) (lf 16577716439)) (node (lf 3293443) (lf 8191246158425383026700) (lf 3293443) (lf 3293443))) (node (node (lf 10805780631) (lf 119853210615819) (lf 10805780631) (lf 10805780631)) (node (lf 1499191) (lf 8855464070661142249516) (lf 1499191) (lf 1499191)) (node (lf 7181459523) (lf 1130491477466808342) (lf 7181459523) (lf 7181459523)) (node (lf 3211569) (lf 130852622024736) (lf 3211569) (lf 3211569))) (node (node (lf 53328528777241) (lf 6715425574329711493144) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194305052832) (lf 7896071254737473241142) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16712081641) (lf 1130500274902138922) (lf 16712081641) (lf 16712081641)) (node (lf 3539301) (lf 111062486171696) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 111063962566726) (lf 1138821)) (node (lf 2617548835) (lf 9150404799263056248856) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 963870382929657910) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584211047) (lf 16845979722) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652990688889487364) (lf 1080949681536499740) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 127555161325704) (lf 7896026204447548293148) (lf 127555161325704) (lf 127555161325704)) (node (lf 6375989319) (lf 8855401035659521736776) (lf 6375989319) (lf 6375989319)) (node (lf 974903) (lf 909801896486141960) (lf 974903) (lf 974903))) (node (node (lf 1253523) (lf 1080963975187660854) (lf 1253523) (lf 1253523)) (node (lf 11215908654132681342992) (lf 7379517379178834346028) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087579) (lf 131948912394336) (lf 6376087579) (lf 6376087579)) (node (lf 3293453) (lf 108861718052886) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1035953265466703883) (lf 1286173) (lf 1286173)) (node (lf 172627486720042) (lf 8043645206227906461748) (lf 172627486720042) (lf 172627486720042)) (node (lf 61029808365639) (lf 1130507970409906202) (lf 61029808365639) (lf 61029808365639)) (node (lf 3350935) (lf 111061680865316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3473791) (lf 936853181466968126) (lf 872488965)) (node (lf 55528894341157) (lf 8043744270026546003992) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 8855464076158700388406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957436235950) (lf 1130517868967493702) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647215) (lf 94567328907308) (lf 647215) (lf 647215)) (node (lf 1351106279510458404) (lf 9150449837458353291292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192783) (lf 1035937872572366920) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249018103) (lf 87970325725196) (lf 17249018103) (lf 17249018103))) (node (node (lf 47830433718291) (lf 963880280748900424) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607917) (lf 8855301941074556616748) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690034775) (lf 1130491476527284232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 7010528444612839030810) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 136348770959466) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 963869282746941492) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143526567) (lf 1130514567882424352) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 122056931524646) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 981868290979348504) (lf 1044949476047454278) (lf 581639)) (node (lf 8412526040113556504708) (lf 8486529178191163850776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399305) (lf 8043744292016778559552) (lf 14027399305) (lf 14027399305)) (node (lf 132507057856721) (lf 76974940848136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600842271574581133446) (lf 981883680853491723) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 981870487116922908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 1117010363385905238) (lf 6107619411) (lf 6107619411)) (node (lf 210014103650366) (lf 7010555458514021908492) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7896026202252887867526) (lf 117654187327499) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 981879283209945132) (lf 12282388627) (lf 12282388627)) (node (lf 1004422578034032798) (lf 1130493675819008012) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326247) (lf 8191102054232423186464) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 9150287705672744402968) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 1116991671688233012) (lf 35738356162593) (lf 35738356162593)) (node (lf 136905372803303) (lf 1130534359360454692) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178845) (lf 15570649130) (lf 3178845) (lf 3178845)))) (node (node (node (lf 10268844169) (lf 864776894657298443) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 774704904928591900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027415693) (lf 1116998268757999680) (lf 14027415693) (lf 14027415693)) (node (lf 679987) (lf 1044928581165465608) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 1116991672695062580) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 8855473069064303984668) (lf 12819243183) (lf 12819243183)) (node (lf 16577650839) (lf 1026940568922259546) (lf 16577650839) (lf 16577650839)) (node (lf 3416479) (lf 8781650055176219508748) (lf 3416479) (lf 3416479))) (node (node (lf 1253513) (lf 1035947767908483083) (lf 1253513) (lf 1253513)) (node (lf 11437512784544503578662) (lf 9150620983040286703660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007363) (lf 1130500273559961622) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 7453376406470775062560) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293657) (lf 8043591147639215128600) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231053472) (lf 8486367065097252634678) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 61030076604459) (lf 1130512369530224682) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 130853695766576) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 111063425695806) (lf 155653)) (node (lf 106113677910173) (lf 8855247886883911794712) (lf 106113677910173) (lf 106113677910173)) (node (lf 5570601027) (lf 8043681236124437119030) (lf 5570601027) (lf 5570601027)) (node (lf 13355938164155175485482) (lf 1130534359763107882) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 106507) (lf 85768349646855) (lf 106507) (lf 106507)) (node (lf 15637815463) (lf 7379508363183486566428) (lf 15637815463) (lf 15637815463)) (node (lf 129756332376204) (lf 1035933474525855808) (lf 129756332376204) (lf 129756332376204)) (node (lf 2056419) (lf 108860778528776) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 864791193341919286) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 6715425585324827770924) (lf 12819226791) (lf 12819226791)) (node (lf 1761433) (lf 9150621008329054142554) (lf 1761433) (lf 1761433)) (node (lf 3383707) (lf 87970996813846) (lf 3383707) (lf 3383707))) (node (node (lf 6107144219) (lf 1117012563684425818) (lf 6107144219) (lf 6107144219)) (node (lf 100617327796375) (lf 7379517383576880857140) (lf 100617327796375) (lf 100617327796375)) (node (lf 195719848542276) (lf 1130514567211335702) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359031) (lf 8781559994178788212768) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3449251) (lf 114362765934666) (lf 1204359)) (node (lf 12013838499) (lf 8412580072309605793816) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 8486484158687564480566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449960551) (lf 138001460527166) (lf 7449960551) (lf 7449960551))) (node (node (lf 11611021453) (lf 819749693805658123) (lf 11611021453) (lf 11611021453)) (node (lf 7181000739) (lf 819740901202378780) (lf 7181000739) (lf 7181000739)) (node (lf 14966989007) (lf 8855419050058031251528) (lf 14966989007) (lf 14966989007)) (node (lf 16712130775) (lf 1044946173351772168) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286297) (lf 105562176749632) (lf 1286297) (lf 1286297)) (node (lf 11216124835161333661712) (lf 8486322023603420708908) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12765570287405265141786) (lf 9150621013826612281444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 130851950936086) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635340) (lf 1117018061242564708) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559213) (lf 8855301945472603127860) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219142) (lf 1130525562596212762) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522881) (lf 7453376408669798318116) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 702645113813434392) (lf 1044943977952362558) (lf 4630814725)) (node (lf 12148056227) (lf 9150548914451132366872) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 1080963973644107830) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 1130525565817438282) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 8486403079600620503068) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540187664) (lf 9150666034429723279432) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2105595) (lf 1044925282898968588) (lf 2105595) (lf 2105595))) (node (node (lf 84022336846697872777953286) (lf 1026930675263766600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607889) (lf 8412616112101741101100) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087639) (lf 16845438984) (lf 6376087639) (lf 6376087639)) (node (lf 3178785) (lf 10335322138) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 6641530511643681980440) (lf 4228112411) (lf 4228112411)) (node (lf 516143) (lf 9150548929844295155764) (lf 516143) (lf 516143)) (node (lf 135805189808295) (lf 1130494776941264932) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 1044949473899970598) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 1044957172897398858) (lf 1122313)) (node (lf 10847144907794593103878) (lf 1080947480969691160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 8855401031261475225664) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303419117745) (lf 84671522357256) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5435957261) (lf 98965375418420) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 9150566931048665137180) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470487) (lf 8855473100950141190230) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303889133760) (lf 111060070252556) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 153933775577110) (lf 1035945568885194763) (lf 153933775577110) (lf 153933775577110)) (node (lf 20669964338) (lf 9150566939844758159404) (lf 20669964338) (lf 20669964338)) (node (lf 1585320401457250336) (lf 1130507969470382092) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 104464342564896) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 8043555118842196099096) (lf 1318945) (lf 1318945)) (node (lf 106115691421873) (lf 1035926877456089140) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257865) (lf 137999849914406) (lf 15638257865) (lf 15638257865)) (node (lf 3440993) (lf 127554757885994) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3375473) (lf 130854635290686) (lf 286731)) (node (lf 7084274890716363292816) (lf 7896026202248525037592) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15235375299) (lf 900819988146356278) (lf 15235375299) (lf 15235375299)) (node (lf 1941733) (lf 1130514568956166192) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 1026906483658555403) (lf 1155211) (lf 1155211)) (node (lf 15637717129) (lf 8412526031313100505116) (lf 15637717129) (lf 15637717129)) (node (lf 5436465227) (lf 1116998268758081600) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 15570370568) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 100064618610742) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 8043591158634331406380) (lf 1450033) (lf 1450033)) (node (lf 2040009) (lf 1035953265466703968) (lf 2040009) (lf 2040009)) (node (lf 3260681) (lf 1044925283570057238) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 126450683084811) (lf 120407194837147) (lf 120407194837147)) (node (lf 855784546461073558) (lf 8412535051706494795828) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 195719848296484) (lf 1130534358420930582) (lf 195719848296484) (lf 195719848296484)) (node (lf 3522871) (lf 1044928583044513828) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3187075) (lf 122059750096976) (lf 1335435)) (node (lf 15235080355) (lf 9150449835259330035736) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 1026920777310273590) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960495) (lf 1130525565012131902) (lf 7449960495) (lf 7449960495))) (node (node (lf 6346382602072256233604) (lf 900814492802809900) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94569476931722) (lf 7896071240443822080028) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 109958277103688) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 1071984263790706696) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147990661) (lf 105562176831552) (lf 12147990661) (lf 12147990661)) (node (lf 12953460911) (lf 7379562415175108132908) (lf 12953460911) (lf 12953460911)) (node (lf 137453651968154) (lf 1080990361923174502) (lf 137453651968154) (lf 137453651968154)) (node (lf 3227927) (lf 8191291199919214952470) (lf 3227927) (lf 3227927))) (node (node (lf 12684861595) (lf 1117019160485757030) (lf 12684861595) (lf 12684861595)) (node (lf 12684992669) (lf 900818887963639860) (lf 12684992669) (lf 12684992669)) (node (lf 128108608643271) (lf 1130494776672829472) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 93469628776486) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155205) (lf 810731499300257803) (lf 909835981346619460) (lf 1155205)) (node (lf 12148121765) (lf 8855419023669752184856) (lf 12148121765) (lf 12148121765)) (node (lf 14027399367) (lf 8043681241621995257920) (lf 14027399367) (lf 14027399367)) (node (lf 1657386792661942320) (lf 138004280246352) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695883) (lf 864790088797028363) (lf 1695883) (lf 1695883)) (node (lf 103915728511117) (lf 8043744272225569259548) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948559) (lf 981902373625217110) (lf 16174948559) (lf 16174948559)) (node (lf 2105533) (lf 8191102043237306908684) (lf 2105533) (lf 2105533))) (node (node (lf 100615582834835) (lf 109960223342664) (lf 100615582834835) (lf 100615582834835)) (node (lf 434227) (lf 9150485875051465343020) (lf 434227) (lf 434227)) (node (lf 122610245099727) (lf 1130517864806744072) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326241) (lf 122056126218266) (lf 3326241) (lf 3326241))) (node (node (lf 6375858207) (lf 7895909108658213191704) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 981883681927544884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076843046387410583718) (lf 1130507971080994852) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244369) (lf 1044931881982099498) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9739988966106397196292) (lf 1116976279800709144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 6715389547731715719196) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 8486484164185122619456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9445818464107209818288) (lf 8191075019440519381000) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3288604689) (lf 1035926877187244043) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 1080949679992864796) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672278) (lf 9150666042126304673878) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 130851279847436) (lf 3219847) (lf 3219847))) (node (node (lf 10268893321) (lf 1080981565829988363) (lf 10268893321) (lf 10268893321)) (node (lf 12148170917) (lf 1080958476085887020) (lf 12148170917) (lf 12148170917)) (node (lf 6778806339) (lf 1130525561656688652) (lf 6778806339) (lf 6778806339)) (node (lf 3457325) (lf 114359947362336) (lf 3457325) (lf 3457325))) (node (node (lf 53328528793625) (lf 774702705905336344) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744801) (lf 1116991671688314932) (lf 141300197744801) (lf 141300197744801)) (node (lf 16712016101) (lf 1130525563401519142) (lf 16712016101) (lf 16712016101)) (node (lf 3391845) (lf 104465416306736) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 14898937924) (lf 548899)) (node (lf 864779649745617040) (lf 8486322012608304431128) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1459221259681832964) (lf 963870382258569270) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 62129856929895) (lf 1130534360165761072) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155085) (lf 1035913685531148316) (lf 1155085) (lf 1155085)) (node (lf 1044931881714614408) (lf 9150395794262824747036) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5302214727) (lf 8412679177889687191624) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 7674701293364533772296) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 1035927978913873974) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 8855247897879028072492) (lf 62126769446957) (lf 62126769446957)) (node (lf 136353804779672) (lf 126450951569504) (lf 136353804779672) (lf 136353804779672)) (node (lf 3195149) (lf 8781415873493153955862) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615114) (lf 136348502524000) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1107989974220062870) (lf 9150404814656219037748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 129757741858980) (lf 1130496975293464602) (lf 129757741858980) (lf 129757741858980)) (node (lf 3473723) (lf 104464611000356) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3383707) (lf 130856782774366) (lf 1597603)) (node (lf 1351717) (lf 900803495471939608) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 1116992771199860790) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507192058063) (lf 138003608223812) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385035) (lf 981879282806915079) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 8486367050803601473564) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 1026930673317609544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 25233924214) (lf 7010456379322219577356) (lf 25233924214) (lf 25233924214))) (node (node (lf 810733705035399300) (lf 963880277192015879) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11879686289) (lf 8412580083304722071596) (lf 11879686289) (lf 11879686289)) (node (lf 794653) (lf 1130480481410842632) (lf 794653) (lf 794653)) (node (lf 3424537) (lf 8781370839695903424538) (lf 3424537) (lf 3424537))) (node (node (lf 12684861581) (lf 131948912394251) (lf 12684861581) (lf 12684861581)) (node (lf 4362592303) (lf 8855337974269622157364) (lf 4362592303) (lf 4362592303)) (node (lf 135805324288199) (lf 1130507970812559392) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 108862791794726) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 900803497418096664) (lf 130857453862980) (lf 73735)) (node (lf 15369412773) (lf 83569998037016) (lf 15369412773) (lf 15369412773)) (node (lf 13490512009) (lf 900825485704495168) (lf 13490512009) (lf 13490512009)) (node (lf 132507192074417) (lf 6051162634893771505672) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433759) (lf 900818890849321012) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 963856089278496796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948497) (lf 1035945568885276758) (lf 16174948497) (lf 16174948497)) (node (lf 210014640652382) (lf 1044928581433901068) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782210711) (lf 981902375571374166) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170915) (lf 963864885371519020) (lf 12148170915) (lf 12148170915)) (node (lf 122610177982622) (lf 1130485979237498892) (lf 122610177982622) (lf 122610177982622)) (node (lf 3227943) (lf 90170691190816) (lf 3227943) (lf 3227943))) (node (node (lf 14966595743) (lf 8486204919017992585240) (lf 14966595743) (lf 14966595743)) (node (lf 864796144030826654) (lf 1035926877187604532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136904835916005) (lf 1130517866685792292) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359063) (lf 111062083518506) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9731907717) (lf 819740903148535836) (lf 9731907717) (lf 9731907717)) (node (lf 15503646887) (lf 8043555121041219354652) (lf 15503646887) (lf 15503646887)) (node (lf 120410416439491) (lf 1035933474257371200) (lf 120410416439491) (lf 120410416439491)) (node (lf 974899) (lf 91268592222216) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 98965375500340) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 8855464061865049227292) (lf 7449600047) (lf 7449600047)) (node (lf 14967038103) (lf 1080983764853325914) (lf 14967038103) (lf 14967038103)) (node (lf 3318163) (lf 1044943974596919308) (lf 3318163) (lf 3318163))) (node (node (lf 10268893321) (lf 119856096346202) (lf 10268893321) (lf 10268893321)) (node (lf 34638307680295) (lf 9150611975841031946284) (lf 34638307680295) (lf 34638307680295)) (node (lf 15504023779) (lf 1130493676490096662) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 8191210140623480274976) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293661) (lf 7084360455804573614104) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231151792) (lf 8043645207327418089526) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16175145161) (lf 16845717546) (lf 16175145161) (lf 16175145161)) (node (lf 3359079) (lf 114361021104176) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 114362497499206) (lf 1204357)) (node (lf 2885984291) (lf 7379562404179991855128) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 8855401025763917086774) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856897103) (lf 16846028880) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9887652997286160605194) (lf 1080949679992307723) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 9150548940839411433544) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 127552476184584) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147990675) (lf 1116992772206690358) (lf 12147990675) (lf 12147990675)) (node (lf 11216124835161333678124) (lf 7896026213243641315372) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107586635) (lf 136347495776352) (lf 6107586635) (lf 6107586635)) (node (lf 3326221) (lf 111060741341206) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 1080989262411497483) (lf 18143888236557) (lf 18143888236557)) (node (lf 172627486720026) (lf 864790090944610356) (lf 172627486720026) (lf 172627486720026)) (node (lf 61029808365607) (lf 137999044608026) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375425) (lf 114360215797796) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 999903577189679166) (lf 2483101701)) (node (lf 55528357404677) (lf 963853889584152600) (lf 55528357404677) (lf 55528357404677)) (node (lf 8486466157489772093574) (lf 9150611981338590085174) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1080995317645164718) (lf 1130525565549002822) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81605370723245044590002182) (lf 1035922479140667403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458380) (lf 7896107269240841109532) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 8855473093253559795784) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130793) (lf 7453205258689818394636) (lf 16712130793) (lf 16712130793))) (node (node (lf 30238650343447) (lf 981894678989979720) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833297) (lf 9150449846254446313516) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510338139) (lf 1130493675550572552) (lf 6510338139) (lf 6510338139)) (node (lf 3244315) (lf 7674611231267590848538) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 1117024658043895920) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 8412679166894570913844) (lf 35738356211743) (lf 35738356211743)) (node (lf 127008828350631) (lf 1130517866417356832) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 15570616358) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 83571944194072) (lf 8781587036667273412678) (lf 1122439)) (node (lf 1368103) (lf 8855464059666025971736) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 963875879816708160) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057856689) (lf 7453115184498247565320) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 981883684142137396) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 8412697168098940895260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 8486529212276024311894) (lf 5839151171) (lf 5839151171)) (node (lf 1720439936224313406) (lf 1044931879968833548) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7896026205551489900678) (lf 117657073090646) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 819754100241744018) (lf 8412697176895033917484) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6510338129) (lf 1130494775330652172) (lf 6510338129) (lf 6510338129)) (node (lf 3162411) (lf 1044926383752790048) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 6641602569237720039448) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028272) (lf 8486529193584326639668) (lf 175926223028272) (lf 175926223028272)) (node (lf 132506789404873) (lf 1130496976098770982) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211615) (lf 130853293113386) (lf 3211615) (lf 3211615)))) (node (node (node (lf 110511187435657) (lf 900805696441352220) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879637157) (lf 8855211860285916020764) (lf 11879637157) (lf 11879637157)) (node (lf 15906463885) (lf 8486529200181396406336) (lf 15906463885) (lf 15906463885)) (node (lf 1666396739890462770) (lf 8781415865796572561416) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456905) (lf 1116991671687872523) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 9150620974244193681436) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 8855464095949909688410) (lf 122609976533143) (lf 122609976533143)) (node (lf 3449251) (lf 1071984264059142156) (lf 3449251) (lf 3449251))) (node (node (lf 10805780617) (lf 1035947770391609434) (lf 10805780617) (lf 10805780617)) (node (lf 11437512784544503578646) (lf 1080958476085968940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 16845553686) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 8191246169420499304480) (lf 3424565) (lf 3424565))) (node (node (lf 87045020344130017658339344) (lf 810731502253277208) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620096835744) (lf 864791191127326774) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1630363545429098570) (lf 1130514568553513002) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 1044943977012838448) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 114361960628286) (lf 286725)) (node (lf 106113677910169) (lf 9150395792063801491480) (lf 106113677910169) (lf 106113677910169)) (node (lf 5033746499) (lf 900819987475267638) (lf 5033746499) (lf 5033746499)) (node (lf 16175177957) (lf 16845766704) (lf 16175177957) (lf 16175177957))) (node (node (lf 221195) (lf 85768349646859) (lf 221195) (lf 221195)) (node (lf 15637733513) (lf 7896017197248293535772) (lf 15637733513) (lf 15637733513)) (node (lf 15839346828) (lf 8855473088855513284672) (lf 15839346828) (lf 15839346828)) (node (lf 2056371) (lf 111059801817096) (lf 2056371) (lf 2056371))) (node (node (lf 7674638256168252833928) (lf 900819990092513334) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 7084360466799689891884) (lf 16040452263) (lf 16040452263)) (node (lf 16711868617) (lf 1080983764853407834) (lf 16711868617) (lf 16711868617)) (node (lf 3178761) (lf 7453205264187376533526) (lf 3178761) (lf 3178761))) (node (node (lf 6107160603) (lf 125353386082400) (lf 6107160603) (lf 6107160603)) (node (lf 105015642742935) (lf 7896026217641687826484) (lf 105015642742935) (lf 105015642742935)) (node (lf 195719848542244) (lf 1130517865746268182) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408183) (lf 1071984265401319456) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3473785) (lf 122059347443786) (lf 1335431)) (node (lf 15235063971) (lf 8486367048604578218008) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 981884781439172662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833871) (lf 1130512370872401982) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10537246853) (lf 864785690750451723) (lf 10537246853) (lf 10537246853)) (node (lf 90068884478223274941366282) (lf 8855256896282189807644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 9150566955237920948296) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 8781559980984648679432) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147957893) (lf 105559559241739) (lf 12147957893) (lf 12147957893)) (node (lf 11879702701) (lf 819749697295401004) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 1080989262411546724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 8191210135125922136086) (lf 3293455) (lf 3293455))) (node (node (lf 10805813403) (lf 126450951569415) (lf 10805813403) (lf 10805813403)) (node (lf 12953559197) (lf 9150449850652492824628) (lf 12953559197) (lf 12953559197)) (node (lf 13208400242012121219110) (lf 138004279803930) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3547567) (lf 7674755351953225105444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 774702701744422923) (lf 1044946176975650878) (lf 9463472261)) (node (lf 15369281699) (lf 981868288093667352) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 1116992771199942710) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 138004280197194) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 819754097288069172) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 900805694495195164) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 981902372954128470) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056429) (lf 91268860657676) (lf 2056429) (lf 2056429))) (node (node (lf 84023517438318590189256710) (lf 1026930675532202056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827497320592) (lf 8486403088396713525292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087583) (lf 1130507969201946632) (lf 6376087583) (lf 6376087583)) (node (lf 3211553) (lf 108861986488346) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 6715317487938654404632) (lf 6375596059) (lf 6375596059)) (node (lf 4228309039) (lf 981883681256456244) (lf 4228309039) (lf 4228309039)) (node (lf 9076870068535266394310) (lf 1130496975964553252) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293515) (lf 1071984265803972646) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13745036271621) (lf 1080947482513244184) (lf 8781650092559614853200) (lf 13745036271621)) (node (lf 10847144912192639614982) (lf 1116976278525526040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175256455500754599946) (lf 9150548936441364922432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9445818464107210014928) (lf 7305604282303086018568) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214731785) (lf 1026919677798285323) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 1026906483659112476) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 9150621006130030886998) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 114358605185036) (lf 3162371) (lf 3162371))) (node (node (lf 153933305790472) (lf 1035945571368353878) (lf 153933305790472) (lf 153933305790472)) (node (lf 169328347856932) (lf 1026915279752134700) (lf 169328347856932) (lf 169328347856932)) (node (lf 1859683) (lf 1130512367516958732) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 10737975328) (lf 3375405) (lf 3375405))) (node (node (lf 18144022470681) (lf 774702705234247704) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421857) (lf 8855473082258443518004) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803301) (lf 1130512369261789222) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490145) (lf 1044943976610185258) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3408241) (lf 13288128580) (lf 548875)) (node (lf 725166411895472272) (lf 8043600154838469885976) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 124258371551427) (lf 8855337975369133785142) (lf 124258371551427) (lf 124258371551427)) (node (lf 15906676909) (lf 1130517867491098672) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 1026906486276390940) (lf 1269899) (lf 1269899)) (node (lf 15637815433) (lf 8486313007608072929308) (lf 15637815433) (lf 15637815433)) (node (lf 5436465223) (lf 9150666030031676768320) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 130851011411976) (lf 991351) (lf 991351))) (node (node (lf 1237139) (lf 100062001020939) (lf 1237139) (lf 1237139)) (node (lf 35737416622125) (lf 810742497369554988) (lf 35737416622125) (lf 35737416622125)) (node (lf 1646745) (lf 125351439925344) (lf 1646745) (lf 1646745)) (node (lf 3293449) (lf 91269531746326) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 7114326027) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974220161190) (lf 8486322028001467220020) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 129757943210210) (lf 1130491477735243802) (lf 129757943210210) (lf 129757943210210)) (node (lf 3359035) (lf 96768029491236) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3219847) (lf 15570960464) (lf 1597579)) (node (lf 12013887651) (lf 900803494800850968) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 1035927976699232310) (lf 118211393151171) (lf 118211393151171)) (node (lf 7449927759) (lf 138004280098878) (lf 7449927759) (lf 7449927759))) (node (node (lf 139271) (lf 963864884028997639) (lf 139271) (lf 139271)) (node (lf 95668988559498) (lf 8043645193033766928412) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972615) (lf 1080973869248675912) (lf 14966972615) (lf 14966972615)) (node (lf 1117028512710705334) (lf 82472767504396) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1286277) (lf 105560230330379) (lf 1286277) (lf 1286277)) (node (lf 16174686383) (lf 7896071249239915102252) (lf 16174686383) (lf 16174686383)) (node (lf 1126021967331803290) (lf 1117019159479009382) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277079) (lf 1044957169407737878) (lf 3277079) (lf 3277079))) (node (node (lf 10805813389) (lf 1117019159478976523) (lf 10805813389) (lf 10805813389)) (node (lf 864795044384964764) (lf 8412616116499787612212) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 135805726957799) (lf 1130496975696117792) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293509) (lf 96768163708966) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 819738704125280280) (lf 127556636950596) (lf 11074117765)) (node (lf 11611185285) (lf 9150566928849641881624) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035271) (lf 900825485033406528) (lf 128107132035271) (lf 128107132035271)) (node (lf 202317723467824) (lf 1130534362313244752) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302663) (lf 900818886352863239) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 963856088607408156) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595529) (lf 8855419057754612645974) (lf 132505178595529) (lf 132505178595529)) (node (lf 1941693) (lf 93467883945996) (lf 1941693) (lf 1941693))) (node (node (lf 118209782161559) (lf 1080973870792310856) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187603) (lf 8043744281021662281772) (lf 3557187603) (lf 3557187603)) (node (lf 122610245099679) (lf 1130525561388253192) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309861) (lf 15570518042) (lf 3309861) (lf 3309861))) (node (node (lf 10805829787) (lf 8043483061248158040088) (lf 10805829787) (lf 10805829787)) (node (lf 105565935550638) (lf 8855419039062914973748) (lf 105565935550638) (lf 105565935550638)) (node (lf 9076870068535266164902) (lf 137999715696676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260753) (lf 104465013653546) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760533807327459983364) (lf 774704900767711243) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 7084324429206577840156) (lf 15503515811) (lf 15503515811)) (node (lf 13893198019) (lf 8855419045659984740416) (lf 13893198019) (lf 13893198019)) (node (lf 9445818464106941382832) (lf 1044923083607244808) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5436088337) (lf 98963160465415) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 1116978477548699676) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248573974) (lf 1026940568519573594) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227907) (lf 7305766414088694906892) (lf 3227907) (lf 3227907))) (node (node (lf 1253527) (lf 1117010364392734806) (lf 1253527) (lf 1253527)) (node (lf 12685058213) (lf 1116987273641721900) (lf 12685058213) (lf 12685058213)) (node (lf 6778806307) (lf 1130534357749841932) (lf 6778806307) (lf 6778806307)) (node (lf 3522861) (lf 122056528871456) (lf 3522861) (lf 3522861))) (node (node (lf 18143888220177) (lf 8855211858086892765208) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115557105825) (lf 9150666023434607001652) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241481) (lf 138004279902246) (lf 15638241481) (lf 15638241481)) (node (lf 3424613) (lf 11811717168) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 1900612) (lf 77978150488493595035746308)) (node (lf 864779649611399312) (lf 819738702179123224) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1630279) (lf 8412679167994082541622) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 16845881406) (lf 7584211051) (lf 7584211051))) (node (node (lf 80999653353768227677749252) (lf 85769020735499) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127554490237064) (lf 7084369465202851627036) (lf 127554490237064) (lf 127554490237064)) (node (lf 6375989323) (lf 8486466154184659615816) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 8191210127429340741640) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 100062672109579) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672337) (lf 9150395803058917769260) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794139) (lf 1080990361923141728) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 104463671476246) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 136347495694347) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9076653868811560468630) (lf 7379562419573154644020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 129757943210148) (lf 1130500273828397082) (lf 129757943210148) (lf 129757943210148)) (node (lf 3506491) (lf 11006410788) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 15973810286) (lf 7158066364012550996100)) (node (lf 55528357404707) (lf 8855337958876459368472) (lf 55528357404707) (lf 55528357404707)) (node (lf 7896134315035445444742) (lf 8486529194683838267446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192058031) (lf 138004682096708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385055) (lf 981879286095626284) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 864776897476165660) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 8855464086054305038408) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 8191048000041778364428) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 963880280480464968) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 8486367059599694495788) (lf 16174686381) (lf 16174686381)) (node (lf 191321466421276) (lf 1130485978969063432) (lf 191321466421276) (lf 191321466421276)) (node (lf 3490073) (lf 91269800181786) (lf 3490073) (lf 3490073))) (node (node (lf 846764701413228684) (lf 136348502524010) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362592287) (lf 9150485879449511854132) (lf 4362592287) (lf 4362592287)) (node (lf 128108608413863) (lf 137999447261216) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 111061815083046) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 963853892201398296) (lf 1044946177512521798) (lf 188423)) (node (lf 15369281669) (lf 1080947480969609240) (lf 15369281669) (lf 15369281669)) (node (lf 128106595147913) (lf 8855337980866691924032) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419363537) (lf 6272523563778688778248) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1695903) (lf 963869285364187188) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 8855401011470265925660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178546321) (lf 117654858498134) (lf 132505178546321) (lf 132505178546321)) (node (lf 210014640652350) (lf 8781415867995595816972) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6715326495144419672198) (lf 981902375839809622) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 8855401020266358947884) (lf 12148170899) (lf 12148170899)) (node (lf 122610177917086) (lf 1130488178260787212) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260711) (lf 91270202834976) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 702645111867277336) (lf 10671579287) (lf 10671579287)) (node (lf 105015575691422) (lf 98963160825908) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108608659657) (lf 1130525563267301412) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490135) (lf 114360618450986) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10268778629) (lf 819740903416971292) (lf 10268778629) (lf 10268778629)) (node (lf 127005875298467) (lf 774704904257503260) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 105560230592576) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 6494019600652427411464) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1080962874132037643) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 9150611967044938924060) (lf 11879702699) (lf 11879702699)) (node (lf 16577650887) (lf 1117012562409160794) (lf 16577650887) (lf 16577650887)) (node (lf 3326211) (lf 8781541968785162420236) (lf 3326211) (lf 3326211))) (node (node (lf 10805780617) (lf 1026940571136852058) (lf 10805780617) (lf 10805780617)) (node (lf 30239992635415) (lf 1035922479409578028) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789635) (lf 1130494776001740822) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 8781505950983259668512) (lf 3309873) (lf 3309873))) (node (node (lf 35736342700049) (lf 7379508360984463310872) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231151776) (lf 864791190456238134) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712016073) (lf 1130507971483648042) (lf 16712016073) (lf 16712016073)) (node (lf 3408231) (lf 122057602613296) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 122059079008326) (lf 1335429)) (node (lf 2886000675) (lf 7896071238244798824472) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 9150548930943806783542) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897071) (lf 16846143582) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731940485) (lf 1116978477548142603) (lf 9731940485) (lf 9731940485)) (node (lf 58827026571307) (lf 819740900531290140) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 981894676372734024) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7453376393276635529224) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286291) (lf 900825487650652224) (lf 1286291) (lf 1286291)) (node (lf 11216124826914795126800) (lf 8043600165833586163756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586587) (lf 1117024657037197408) (lf 6107586587) (lf 6107586587)) (node (lf 3162383) (lf 114359276273686) (lf 3162383) (lf 3162383))) (node (node (lf 2214830107) (lf 1080989264223535204) (lf 2214830107) (lf 2214830107)) (node (lf 172627486654490) (lf 8412580087702768582708) (lf 172627486654490) (lf 172627486654490)) (node (lf 56631493189671) (lf 1130512368456482842) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408193) (lf 122056797306916) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 127556100063294) (lf 4630585349)) (node (lf 55528894275589) (lf 8412679151501408124952) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486466157489704943750) (lf 1035927976967716918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957436039342) (lf 138004280164422) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187979) (lf 1035922481624170540) (lf 1187979) (lf 1187979)) (node (lf 1351104630041640972) (lf 8043681221830785957916) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750363153) (lf 9150620998433449492552) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018089) (lf 90169349013516) (lf 17249018089) (lf 17249018089))) (node (node (lf 47830836387863) (lf 109957605818375) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460881) (lf 7896107278036934131756) (lf 12953460881) (lf 12953460881)) (node (lf 6510338135) (lf 1130494775062216712) (lf 6510338135) (lf 6510338135)) (node (lf 3277083) (lf 8191120065332397817882) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 1117024657037197323) (lf 4228128799) (lf 4228128799)) (node (lf 4362592311) (lf 8486466143189543338036) (lf 4362592311) (lf 4362592311)) (node (lf 135805726941383) (lf 1130525562998865952) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408201) (lf 130853024677926) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1237127) (lf 83569326358539) (lf 1044957172628963398) (lf 1237127)) (node (lf 56628540137507) (lf 9150611964845915668504) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012041) (lf 8412679173491640680512) (lf 15638012041) (lf 15638012041)) (node (lf 132507057660081) (lf 82472499068936) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140957193) (lf 98962489376775) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 8486484144393913319452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 8855464093750886432854) (lf 5839151123) (lf 5839151123)) (node (lf 17249018097) (lf 104463000387596) (lf 17249018097) (lf 17249018097))) (node (node (lf 7896026205551422750854) (lf 1026938371845161046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 8486484153190006341676) (lf 1482805) (lf 1482805)) (node (lf 6510338081) (lf 1130496974353940492) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 93469226123296) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 6715389545532692463640) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028256) (lf 1026919678201331764) (lf 175926223028256) (lf 175926223028256)) (node (lf 16175145191) (lf 1130500274633703462) (lf 16175145191) (lf 16175145191)) (node (lf 3277151) (lf 8191210146121038413866) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13490069641) (lf 963856091224653852) (lf 13490069641) (lf 13490069641)) (node (lf 11208532105) (lf 9150359765465805717532) (lf 11208532105) (lf 11208532105)) (node (lf 15906513037) (lf 1026926275271098432) (lf 15906513037) (lf 15906513037)) (node (lf 2056439) (lf 96766150443016) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 1116991672963498036) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 1080949679992946716) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553853078) (lf 9150612001129799385178) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3482023) (lf 84672461881366) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 119853881704455) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 1116987273641803820) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1035953273856082082) (lf 1130507970141470742) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473717) (lf 1044943975939096608) (lf 3473717) (lf 3473717))) (node (node (lf 87046200935750735069642768) (lf 8412526029114077249560) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 8855301946572114755638) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098538) (lf 1130517867088445482) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391851) (lf 1071984266475061296) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p43990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45be2d18422a29b0164131912f043237cc18082aea25b13f42ad4dd582060852460c08f225911a62038468917f388c182916f22c246a445f81b907a60f5c1c382751c0e1b1436483fd07b206e417780890d86358c15a88c1211e46440d3914c918306e436386c50cda23043238d871c9a070c1408da31baa45340cd919e91832de43128b7c917f388c8d4916f22c244cc182806122f2074c1e983d7070e09d47038d6307b21b0c15a800b0916124c24f88bf01b6040c2ab8e4a917f230431288bea2f30c1436486c507fa0f3c1e98373070e07840ec8e07011235f48bc82871c41002e04482b501c6002a8d5d0b51c7946a68b79161226637d28d3c72d02894696084810b228636528d1cd9f216a36828d0c06d000a05128c2d1850179467e0718041233b025c18d91998e2a45d64178772a2e3024c25080daa2df45d4182808d22de388c36486c522e206e40f081dd03b2074c1fe83cf06e609fc6be91991c0d466e8c580bca33346248bc5197903a1cb28cacc8b0c4a321a8c9c4e91af9462e3969183903a1c8a8bccd4500ae0ba40748db31b3245e40b1810b0e4a428c0a25171860a45c48ba808d22de018471186c90d8a0f4c1eb80db07b20ff41c381a923020ac48c151858e4e0c843bbc6f50eed460e36386c50d86462c8c191852322423c255866d2326070c6c38d850c8e17ec0c38d06a3270a046d35191a31e36940e58d70a31f070c0e38d88a317462c703518d8012108a8c5d1890916002c074827f05023542005c2e90d860c6c89487710016015c02d86e91af2360c3ae90b5054e17ec6c25189810e02246ca518781e203a46a65175860a02348b786c90d8e1b1416b917507a645c48c083fca30b365c0e18d7aa30736540e18d78a30302340d79120a2ff1f0c234517d905a1caa8bacdcb22ea381a8a3c057228d45de02b803d01ce058c891c06d017a448c38351759c460c14046916f1bea08740e981d903ba07840dc86c90d8e0b5c1599177015e03b407891751b7a11ec6dd517b89d2052a8bbc2ef011245dc3b886e90e3e45e66be8e1f00ae127c05e517785de0c7c3238d7d1c3a015c8ba847b1c3545d617780890d8612642fd8b61054e1d7c3768721017a03b46c785231b7d45ce1e783d703a60ff28b8c6c90d8a030c07a91149b9f373c69e84451ba145be11482aea2db1664213516ba15e0c6a8b4c2e500b202f4894872307b21bc41e7875506e6098a0d4c1a92299459e18d90af04c545964168750a2c720bc39d51618d921b1c8afc2db05be0244180915aa2bb0b7c8adc223055d456641687b2a2af20bc390515583a60bec1f483d2a2a71d140ff51458216015c8a251178d921b1488b51518d92023404781b7054222628a7c1fd017a448c3a2514d8d8606560478194a2970f5c17d83fca2371a1c33f805f00c20e4c88d51498dd21c1c0365147821602f48a2c71f0e421c8c37486ed0de21d1439d872d03fe062c29d8146a28707648865141821e055a89fc8090ead44f60a2806d0e5620b4383513b808e426a899c091226544e637a8758a26f20dc3ffc8310ffd44d63ac80bd0dea1c9a896c6c3225944ce18082aaa263023c896512f843e098a896c115033144ae2f7858ea2530c6c893c0bd224b1dc4891c82d0e3d448602680aca23f1b0c24d8497223b390485a8e48a237033c06883d6a233030c409c0c507ad1bfe37f8812a22f031407e911587fa0f4a889c6850cfe09d42e45111896e1202887c25521654436361907b811e06621e8c68f20f50f3e1e880d5079d442e18486432213035c1e9478d8d8e1b141e483410cd219c425386428e071c0c3c650dba1b61e3a115c22b045a1a2a866c3a721990d8611a8360a20f440c87351058d1e43f4881d0f51065053e0a78392a203028c24450ff8d221aca87ec68f0db1435e86b878ea1f70d3487cc6b706ca43de410877b90621dea37ec8230dfa1e841ee50f58e0a207c35b50f383c2437c1e950f18dbe43be2f986c0a1db1a3c35b50eba13e00da874c7050f39439e34d86d8a1cb07ec1ef50e38e0a1e741ef50e187be0df43ce8785906a1e1286fc0d90ab11df63be83df0dfa1e8286ec83321b720d43bc50d986960d9282ec61b0836417239bc14106f91c063808736a1af20d440f50d58dfa1e241be47d5906a1f52869d0cf0d154346412877c86630d1419880daa19f00c4019857ea19b082c05181b6a1971a84864c14109d9431e3429086a18b0bfc15450c38c1a1202860c413002e1ea441686e6a17f1b543248833106a203285ec69b21770efc1bd50b986020aa285bc36d022604d285ac0930952102423b50b387460dc2858c31f215f1d44856c82d0ee142ae06180c70aad42a606380d7041d429e02e80fb214b05dc04050a390121cba2d6c4390b5a16d434550a1819a034c01b509f844a089c345509d80c612a421b509b80ba040c0be845b0101426625980da842f145c84790908423085c0618210a12f129426c5095905a1f22849c2fd0c8142466a585231a9d155612a85968aa3155406b8550a11f0754846c4a50aad422e02e84a308a210e2844c3ad0da1421e1d386d0a10b0c0c15550838d6a161c840c82120ff20c43f6507d8c221b4283dc6b50dae207c83cc835106541de34986b6a0eb1a5435b50738cea0d8a838c3150c9d41be1a883b3073541b611482ff04f5) (q (ReplayFast.packedGroup 6 0x128c22784d88a8f1b0c39180bd0a86151c6794807811237b402c91b30ea638d4376840322fd07a610b88c105d207a424c85fb0c66201c3788755134e37b44d9c0592365269e36386c50d8626cc33485df134e29e468049b38d8626cc6838a79a36611a62918d9283d30ad41588089042e1b0c85a88c105d235a46d08de91c8a01648d9849f038e1d543788723017a03c40f48e42842f12bc8bc41e98d8642d44608da105d203e425191791c8a127c0e380bd01da46046dd40af83ba23047118e0705d222fc36386c50d0a19fc2e891b103d202bc23482170cda11ec15091dd237e1b0c6808633100e1bc43aa91b31b2614846f44469811246fc17486c90d8a1b0c3238315062e0a846428d0114f2188423d8469017a061c2a38da515f7423c1fe4469811246fc39087230dda1bc43e187552366379c2348de894f302248df8deb1c76368c8d9849d23b61d5210bc2a11a5902be0f491b1011222fc8df867f0d0a17440ee88c11c46381c17486c70d8a02bc6c9821f23661d443a986e90dda1dc43af82a70bf6368423d866d1b4603c432391c2815f1b1c8d8821703d2022445f91bf0cfe1a142e88e231c0e0ba436280af0cda29e43238deb043e46cc3a986ed0ebe185c1534a7981562bea057d1b103d2022405788bf237e19fc34285d11c46381c17480f908f642c46f4821f23661d4c376875f054e185c0b68a78a1631b0c2fd85211a0129e66f48d4b236603a4858421783d246c404480af117e19fc34285d103ba23047038e230d8e1b143618b5f16ee478415285fb0c5619b407c847b1bd236840c3916901da03a40b682171b7507a68d88089117e46fc33f86850ba207744608e231c0e0ba436486c322c246d40db91bb23a60ad40718b5f16ee29e415281851b26363c5b481e922d1474e0448d5d1aae35648d980ed037644d28ddc6c30916127c24e85571c7946d60578e071c461b0c8dd91b50926127c24e8e3b211e38f28ddc0dd01d2038c8eb51b5a2c246c404488bf237e19fc34285d103ba23047118e0705d21b0c8dd80c5018e46d415a8557237946ee8b091b1015e22fc33f86850ba207744608e071c461b1c36291d30cda46ec8f082b51ace35ac22391d782da34d28e9c089237e077446082e90d86423c8de82b523ca46d28dec0891aba355c6b691d7236546d617486c316be2ddc30b91bca36322fc8df8e231c0e0ba48d891cb1bba37ec6a0849d01d2474c6af91d1236947960ee805f02e608541e49140a3c706ec0ce80bd0132477e38f882d0e25474e8d888bf239635046fd91d323a311146fc51cb81220c0415591d122c146c605781dd00be1b2436291b101220c0415582af07a6458400f80f3010205c41fe51b1815e46c407f816ca38b023402380ac95f71b0c681818515f505b602f804902da02028d8ce231bf602bc45f867f0d0a174470386c70d8a19b46ff8647197a110c6fc40af917e46fc33f86850ba207744608e231c0e0ba436386c50d8611040579161226646248d88d5f1bba37ec071849d236a350422d866d1bfe191c68191cb237946d601d918d00e2099438380150dd21ecc21151b183ba23040579161088222fc33f86850ba2388c70382e9236246d48e284d123be0ad48f0cb770c2e2de28efd1bf1aba359c69a91b3093a46328dac0e901c646d469a51b1a37603c40718d6a815f110445f867f0d0a17440ee88c11c0e388c05791d12312474c8d89187237546c623d82e90d8647748d880ed01d234ec69c8d4b042e17ec68051dd8932127471c51b1a37e1b0c8d88de71b3e38e48d985fb0eaa34048edc6f1030e47528d8d1db23661d648c686f51a961eec8d851db8d86364c6f485fb080e3404211818723b31ef437cc0bd0df21ca28c6c7510eb21ba437a87070f7646328e9c8bf23a246fc33f86850ba207744608e231c0e0ba46ee8dfb1a82127407491d308f637f420384230f661eec37486f50e0e1d64038800704c9475e3aa81c70de2475639180bca3a71b1c362866d239d4746046830105560b1c14851cfa30e0ba436191891b2a37ec6ff8d41093a191c6818187238f02f438f87230dd21bc438387b7231b463403840af888222fc8df867f0d0a17440ee88c11c46381c17486c70d8a1b0c05791c508b619b48e389ab1a5a340c31591bd060236546fd8df9030e100405e84230e46473640e87b6a3970c046fa51bd83ba23041e983d707b20dcc19187710dd21c7c3a880bd04d246f28e4c2c70555471e323845f1c994716220845b237547063ac87e10f7546ee04491bf0cfe1a142e882e90d8e1b1433691bb238246cc3a887550dd21bc43b887232386191c71d8da31c9612740e380bca38734b4150831ea38302241748deb1b2637b42498647038e34b405e82a10e4e1ddc18f51bf80b2016c6f351bb81120ba436191bb0926191c6968d0305420c7c3b886e90e3e1d4405e91b3237b061c6c951bb8d8637ac71d91b3093a46ea057c8bf1c4602bc70351bb8eb21bd43dd8423084a101c2718e431c6712ac2ad40af81e202bc04682e9236a38cc22d8dff1bd60c048dcc265236f086415751b5815e0ba47198de12367087c1324e3381e202cc05787590dea1eec70c84410846100422d8e32a363101c21151af89f210f28d6c5fb0a4611aa8d4c6c90d8a1a1c33f839307fa0f3a8cfc40709d2109a8bcc6c32259) (ReplayFast.packedGroup 6 0x18fc24584b32252071c6f648c39aea37ac0818653094e230c06d4d758d86123c4bf81c71bda1e362598556863b0c3400583090d921b1488583d907fa074c1eb837304ea0e1c31d86430c8a1e3432984b109660a041439187063a0c943ba881d0dde1cb48a182e31ae9450e02b8e011bf646940e5917a9aeb015c1848643096612c4256808923a646440e591431c7a353c6eb8e450212087401e8407002d0c768c38d7905c60c746c38d830eea35d469b844700b6207401e870b00e1442e1e782752215470e02b8e0305c625fc728849b092e35248e18e388b43126c24b85a0a38b03cc8e251d78222450a890c0c3019244828e9c63b0c8619142459184a3770d348dd47ed8fda35c40dd8d72a39720b43ae51c38d8642d44198d83007646f60b1806ca3531b0c6fe90b51bf545a6048830105560abc158821922d14296419803b0131269e05e88078a8e44ba37ac81d0ea91bc63a486e9903a1c2a2d0cde9216a379a057c057017a462c0a5400b917e388c70380af0b421bc46f486c3216a379c24e8d7700ae201c17486870cfe0e4c8d483cf03a6112c1ec80d90602269c6ee800b0112357405e847b0e3e37ac37486470ee20c8a378c0af1c46381c17488bf0d861a1c33f805922360e4c8d483cf2232112c06580d9060246f485a8477004200cc1ff91430de2360c6c08d79093a168c8d987590dea1eec2118441088a429469b46f1a3121b0c85a83d900b20ba46fa8e191b32087c24e85a30386099400587551ac61bc423d87231c3a03c405e51bd8b42386a8ddc36321b60e728dac8350f1d46c62d18e3ea35f021415c809aa32b035c1eb48338d8642d4419518381da03a469d517f990a186c8ca517586c644ee87b86b48fdb06f40e18d8e8ebf1d7c8ba831e8b4302bc6be88bf015e46a422580d903a616840e586ed8d86155c70f45a1917e02bc8d4844b0602032c33f868707260f3c1ec81d322321fb471184990116381c17486c31bea002c6b181a91b32042c2d0908f1c3e148c37680e922763512376c21f00b245a405e82b105661c846e586ed009e1cec056819b0315168671188bf015e46a422583011bea17ec3f684990116381c17486c70d8a19b470e80f10c8e16828bcc049214d269e36181cb0aae37b2225c6870cfe074c1c983d6815f22fc71180af0896269c70c85a31bc1449e6f485a31c71112e22587ec99f720bc38a497fa24e0c7a403c0f101c637ac23d8d5c8fdb22fc6f0444b9c4622fc0ee88c1015e112c2cd917923121b0c3f690b51c351fb671185a3043e016470382e91c721fb440382a70eba1d7c37486ed0ee21d4c8978373079e0f6418e831b0c8e038c419ce3b08f6359a403c6251c451fb671185a31c7e381c17486c70d8a0acc15a8dd11ace0a3423d866d1c76461c24986470c4a168602c86c31a0e201c0c386e9017a1dc439183230de20f643aa83cf0b3b0dcc897459b8d86364c6d085a3216a367a225d17903ba23040578599117e388c36386c50d8617ec2258d930b46369c6cf82171b4a186c2cd866d1a0e151427c8ce88b37017c22785a08897388c8bc81dd015e381c45f83b1089623048c485fb0b3a37b410b8de70b3617ec29086c90d8e1b0c3f6823505660b5c5b0459d8932166402f82e90d8e1b1436181c70a46186c68386690cda17d42ce8de70b43128c8d7459d8d8625fc203846d0f861bb439080bd01ba03a40b68d3e8897388c8bc85fb03ba23048c480af1c0e0ec42ce844b0b420acc29087ec900f1c7c0c380bc8e0b1c1441986d88fdb1b1c36286c30c36341c33485f30bd6342467d858721fa1efe83c87ea8df738ec10b8e4a8b43087c02c85fb05d20a9c3ae875f0dd21bb43b88753225e0dcc1e783d90c360c72225c0af1c46168c2ce85a122f217ec24c81dd1182462470386c70d8a1b0c0e385230c36341c334866d0be617ac2fa84b71a1233ec651917f01d2112c5b088071a89112e15985870fda1bec3df844aa2ff087c8b482b3210545e60ee88c1231202bc7118e0705d222fc3618ddd1b2a01642d18dfb216a085c8bf8dfd1c0212640e38523017a1c7c39087230dd21bb437887710f861d548bc826306e60f3c1ec861b064545e636185a31bf642d46fe8499222907a602780ac815f07744608e231c0e0ba445f86c3015e42d410b81e9134e37747008d951bfa127c0ee82171c02148c0e3808b00b245e405e917f81ba03c40748dff1a8211440b651798116016439087230dda1bc43e1875504ca445600a8466934f024418082ab055e472c121829308ae201e8b081dd00be1b2436386c5008e03cc146808105ae05c4180911483d3077405782171182388c70382e9117e07a440385fb2162364c4d38deca163022402c821f23660a9c3a98a79905e1d7a4d3ce23117e381c05781dd03d2201c2fd8499053a022417486c90d8e1b0c342867f038e148c4bf8d0116c2172416b828d134e02f439186f11bc21d548d949a781d23512403c08903ba085c36190b51182017c6d08de91c8a071c10f849f22d2037407680f101d2038c6dd8e431a9635a40b8804708d3114404041e98112085c36190b511820ba415a81e90c8a191c18b84691b4237a472281c700b246cc24f91348a8f460c3aa44698d8612642fd88070a8e0164234897e8a8f12642fd8807011246f42a386f10eaa46cc6f58def01f2))) (q (ReplayFast.packedGroup 6 0x42d427f85c70c7e1b1436386710cfe1b0402880d701921b24361868508ee11ec268803305b6163c0cb825b024614526e7d25124be45dc6e782811c41373e06b80c900aa01943618dd3216a11dc6e883ff09d2373c2105177a4a201540ec837324be45b491591771be945b606b80d5019e03243618e29216a11dc713803507fe13a48b6827aa2ef022492881cf03720bb48bb8db2a4bf48ac0bf8c2724be49862fd8df4a4bf0dcc928805524be49842cc919f1c46170c70c526181ae0354067827b0c8608846ed525f811648ac92881cf03b206e406b80d524c2190c045922b00aa16648cf85c31c4e36e492f8dfaa4c338c46e18e0524bf0bb48bb525d888a108a928c8c11af9485e29d8d8aa4131584264453b81ae03542d98642816b073c0ed81d9118206e406a8055016a14ec6b98d7f1b12039c178924d2412494405e8723103a1d5406a80c9225e098c8db8d78a41323040ec853b1afe0bc40e78d7301ce02d4343867f04ba0e5c02a86c90d8a0fe46bd83db1206482229dc1cf00ca14ec90b925381ce460c6d85217816a073c0ed81b901920154361925305e200440b18dbf230204446ac8197010a066c92c87590fc2485a92cc0d5019244bc13191b71b5d004602a91a10fc21d641318011000e44f229dc0b5039e076c0dc80d50192015492982f124b214ec6df816323421f843ac912f04c6496e8db8e00a34301543878731234149660e780e701be46046ac453ba4a60bc405a81b901ae035402a853b10121c943ab826304d200342cc80bd0c86492e24f911e8a77494c05a924b0a7649622a3c54704d149660e780d701aa1b4c6e192570c7d492e3a5872f24a602d446081d90d0e19fc12e8397039e035c06a86c307721b4c5fa924b068218fc6e15253816a07640e781db0372032402a86c3230e36d471680e702c601b4383870b105a20743958749028a0524084853f24a5495e6e086551b8549566dd90b51b7114ee3a5872f0372032402a86c302c605140a481090a76494e0cb819b03fd492e0dc80c900aa1b0c0b1814503fa042492540b5816a076446083c31afd482646081cf1ae607646bf83db03b6362492681b901aa02f438f882d0ee20c8c3229208a293452438f5251811202146bc924fa46e3552926c6c3092e126c6c290b51b0502d60e781d901aa032402a86c306f2461c6da80e702c601b43838709105a20bc38f8715249202d417282eb1c1237dc8f39237055e0ac46b28031012e492e0cd8196a49307640e78db501ce076c71681b9019201543619181022235940cb8085033602f424b849109364294714524785f647a28abc017017a455c37547658fc21d926e4cdc91be6456e048915aa48b043c91e524385fa18fa920d23b1b51489e1119226a47f036426c523d80be077c27a8158a4770e6470247ad903a1eb291cc22305b51ef63cd87bca46f023416282aaa46b195431f51dfa3be02f2919c7210179425605e9095098548c605e84c9212b425438f41a981ce037c6d681a91ab948be6f9922d87323822915c09105fd48a690583e29ac7066c0ce81e91ac5489e04882c30559489637881fca3ef1a1433f91f6a447015406f92229b57039c06f8db11b5607a46ac5223812e01bc910c6e90e2d487e0858144a43b076490dc2fb07a548661dc83dca42f1c9c38d80bd0922125c24d90a51b75485641b879190621e42909c05501ce06f40fe8145232e1d223b1c8090ec54846088910ca41f1f443cd871ca41b1d943f0871a83d3023407b82cb03d1482e41187a08df31be43e842ff84520bfc15752099182035c0ed863f1b121b4c6c650e38cb218fa3c7d0e30f1d208e4128822a40f1c9c05e52059b3623046bf5203a2aa458241ec7d70fd220f2900c34d06c947fe2ef8670a3fb0abc6fb50ad87b247e23aec75d215a0c6a8fdc059225e098c8db8d94a3f30f0c1dc8bfca1d30f74874878ea3ef17242e684b10c7d47d613e838ea3e712942558484a3c308d48f050f7a1ee0d8a8bdc6450c75309e8bd8c26a3e3186c69351ef8d3214fc36c4c27984e385a8f6c34d06c520ce4198e28a3d738a424c8e30a3cf023c8f351e983b20f5a8f3c2ad055600c406a910ca3cb08641564c279b320f0c61351e186c6476e3c187a7105641d2613c3b1184d475e347913a984f230436186870cfe0e446138531186106a60e781a8a34b15a48415191a1ea0ff20ccc111033123060eb88c0a303023c3619180a30f023c361803b1aca460608881ab032d45ee8eb8d98a2e70c2417d800aa22f0d441e1839ca1eb03d48c050918612129c329863e91870d341ce90f50f1d1f1e6ca85fb1b4111a606180fb222d0c768488d3881670c3436486c500160c248b99133063a0c34005830922361b24343867f0d8a1b1c1b9839303ba0f4c1ec83fd016612c4321863f0b620a64149867101f605c40258468816723048c48d75237e230c06e80b301c603c48bd9187095a129c2598deb1b46392c7218e3b225e101c29187590fc21f1c23351878d0a19fc321863f0bbe17328bdcd5f1bfe0234885c4a701b535d617182e51bb9230e8df88c106361dd440e8755118635d48978de09aeb46fc6ee82630436380c1468dc691870c6c3ba881d0eaa1c2c8df9189061a0a644618269225e098c2cc8d411bf6001c31d80710ca6111c6ff48c3a37e364c6f388c30c8a) (q (ReplayFast.packedGroup 6 0x36ba033c011026e02d406a83b90e56019c6cd844b1b1d1cae0ea81e11b69019e06a813700220ee439583d900ce385a40dc439088201c23a0c831103619f2033cde1002204dc06b80d508960f3c1b9806705ca0bac1798db11b5e370c89983370c7d019e02a810b1ac636ec2918497010e06e406b80cf00ca49643ac87e10e4e1bcc3988741017a487c0a5818b230603ac03384e309d2066c6de8db91b56113410d843707fe005a6b1c1b901ae035406486c3216a11dc6dc803509d20abc0a58daf0e5e0bac89f912e8e5738b42258dbe87770de417881d5021606e402a86c30aa2138c0a5872f10121d5c92c41499b4a07546c741098d860f0c5fa4011821200446f086c502920dcc1e786c903ca0ff40f0816301ce02d40dc80d7019e01546cc8e1f010e042c1dd8dcb007a086c0f187070e1620b440e86e70e561d2400b814704060ffc27184e90ac2386470e844d086d0eee05a8d99010e058c07381b900aa489c6b18df503fa4514175874b017a2024248849709361c648528e1a83c701541dd40118212058c07380b50372015489e91870e7a00446cd8e090216487c909872b0336067441681e31aca1c1c03781e9007a3732008c1b9227a461c0b180e705e200428c3d13d016a04240b180e701aa364c6f1810b230e484c6ae819b224246841cc8ddca27b44f46f051a18562015491b82c71bbe3714173803d063601b48cdc6e90ee9461e05a8d93010e04240b180e703720354064819d03fa1d2c1cc88091bba1c6415582b10076025a89ec3791c2d04261ec810906e60f3c6f0837903c6447c89e80b51b36042c043816301ce035c06480550d8601bc383882d0dce005c1ff84771c52100c712513d807e389288fc0d50192086410f91fc83c7079409b80b503c61b0c71284451c4e13c42a84dcf81ce0a7e02a80728353138c2a8410982c6039c05a81b900aa04240a48d93010e487c395872f105a20243838725035202f414f8dc5077700f4036429f81ce030c064805500da00e401d8d5d03d202b46ef82c71ae9099e01d83ba835316846f681e10772378a0a4c16301ce02d40dc873d0292365c1338d91244e06a46ca426782c6039c05a81b901ae035402a821b0022468417987e11b521d64133414983721cf40a4816301ce015490f872b105a1c1c14f8d61007601b239ec16301ce0b94008429f80aa058c0dc921f0e5e20243ab872b105a1c1c07380d701aa0a7c008806d05e6001c01e83b504cf099c38ac5990c850eee0ce8096876b38149138dda853f058c0dc80e703530bac008410982121b240f280b5036e052602a81630372052490f872b105a1c1c39788090eae058c07381b901ae035402a801100da0b9417582f3000e00f46e48267246e16643218e048293058c07380b50372035400882e505d6365c91b8d9482131b240f280b5036e066c0b180e7026e06e402a86c31b26021c085921f0e561cbc396882d1012207438387250e7a062c0848de9216a11ec6f38deb1bca111c01f806e8213021c0dc86870cfe148c6f681e1072e378c85683b508ca02f205ac1b901ae035406486c303b2076c0e780b524a204246f18ded1b5a46f46ee91e7055e0ac40188035032e11dc0cd8de901160ee40b1911f035207f43a588090e32460404b8d5c821349440e781db1182035c06a922b1b9e05246e8810882931b0c33f8089010a022c6d78d5f1bfa46a485a847b09d213fc6ff856112b5042691583bb24a2073c0ec81b900aa04246fb8daf01ce058c1e280bd0e46052440e8005234d052692881cf245636bc0b180e70e29042692881cf021205160b18db282130a7c1dd925103b206e402a8109000a461c0a282ed2335042614f83bb24a206e406480550d8605240cb810922790a7e0e7806501ce460c06f829f1b6105260e780650292494c0ec8149229206e4891c0552245452617682e31c1105260bf8c27037201540a4829f0e2a0a8c05e471580aa452214fc17f184e073c06b80d501ce03ac6de8d5908f6470c6dd4149833605fc61381b900aa037c0a4829f2245052606f8dcf077649440ec81b901ae033c02a809724461c5c38a8441103a20bc3968721029202f427184e905da0bbc7138e310b8610f26e7c1db1c3d0eee0ed83bb1c3d1d1e2e186428777494405a81cf03b206e406b80d5019201543618dcf0352378c6d681630b42447c8de8ddd23ce0abc1588031006a065c23b819b1bd2022c1dd882f0e2a025c6ae92371bbe0f6c173912887771c843a380bd077607f28dec0b5223e168492881cf1b5a058c0ec8de3035206e402a808905da448a88fc03b230235722d0c6c30b41373e06b80d51b9e374624f849b223e190c2e1853b1c7d373e92881cf03b201546e787b3105a1c1c6e8803d249246f46da52499ba200f46e787b3105a1c1c9159251039e01549248daf237b039c8de525f85ea3812924cdcf0f6e207439181cf0372022492f51c38bf6438c6e14dd19b9e1edc40e87232456073c0ec81b91bea3744044925f1b9937460ec9251245637d46e787b7103a1c8c3d9882d0e0e1c4c1b9817f184e073c0ed88c10372035c06a80cf00ca1b14363822104f609f41408dd11c36022c2fd8e230c7e170c3228671096e497c6da92491c12039c14f91c2a4bf01541768db301ce02f28bbc3db064537460ed88c101ae035436186850cfe) (ReplayFast.packedGroup 6 0x99a033c0b5002248ac8c481b900aa019c1dd80bd0e3e20b43b891771c2d0eee8a482e71bed099e05e897f0e3e20b43b891771bee0acc6e64149a24a02f2033c01103ba079491586c90d8a0ff41e7837300ce0b8c6fa4067816a004491591890372015405e8723103a1cb490b8163243e3662008c0b50372035c06a80550292019c0ee81d104ce18fc32291450022364c6d68de31bda168404380e7017a1c7c4168771077645dc6ef43bb8022099c1dd8dee8023451406b80d504ce190c2cc806703a2052405a80c900aa004437c8da51b7e021c0738e13234638441ed913f0432087c6b151a381ae035431f86430d861a1433f83bb0cb2173472590b5091a3912709c1b9017a1c8c40e875501aa032489a91b324b5358e1578e008df3451406b80d504ce190c2cc806703a202d40dc80c900aa1b0c37c8d8f01ce358c6ec82af006a086423b9135011636826ecd1891b2a087c89a4d638d86125c24d91a28df3451406b80d504ce190c2cc863f00ce07440dc80550d86021c37c8d631bb244d424b849b24a9376607480eb1b6219646de4d6381aa032410c821f1ac51be607380870022451406b80d504ce190c2cc863f0372015437c821b226a124470983bb0cb2393237cc0e7010e00448a280d701aa099c31f8645037201546ec8e130df202f41ed9125a24a0c8a709c0d701aa190c06484970936369c1ed913f0432087c15791a89b4f384c2d88e0a8df302d41338da7010e019c0e8861301ae035431f91fd228a06e402a86f92379369e6cb83bb1b4d47f692b8db0a37b035c06a82670c7e19143218dd91c2616c43298e0b1c1e158422384c89bb30eec6ec9227223f0e647014011a28a035c06a82670c86166403381d103ba052400881b900aa48146da911f1c5a021c073913523571b0c24b849b1c5245be85a8e26a28b035c06a82670c7e019c0ee80c922de0bc417282eb1bee4514704516f81ae0354133863f00ce07740648de305da0b9c6ee8ddf228b0cdc155426780ce07741338dab9b560bcc17a8de29b5737c41788e3084cf099c711459b86820fe2133cdab00ce07740a480b504ce37b47168da50b3638d61cc8e009b3b46ac7224d81a4ba38d22cdc0b51b4a021c0dc80d701aa033c06480550d860abc01a8219044611dc6eb8e45007a126489a80bd0b32168c38f8e3d105a206a133cdab00ce0774133859b1b0245bc6ce81dd0da6447a6cec49f0372015404380bd0e3e20b43b881dd226a1b4c06a80c91bee382415582b10c360c7a6c0c06703ba02d43698d9a8b371b14364806703ba074413383f9093e02d40dc80891b02364c6cd8d8f1b2e087c1ed914484cf127c6d580b50372035c06480550d86099c6138d93237a46246ca87c7017a17ec85a84770e46166c6cf83ff103a36743db925ca37b02d40dc80d701aa033c0648055055e48dc01a82191aae021401d80bd226a1c7c2cc85a3105a367c40dc7071035099e03381d103ba099c3698db484cf127c6d581b900aa021c05e8d810e3e20b4389806703ba1b4c04380d5019237dc15592370562099c6b2516f8da6378a852c6d31bed360624f8dab0372015404380bd0e4620743aa87b70e4220bc3e1873b0e3e20b4389806703a2077406b80c90d86360485a847707fe45bc25b847b237a488c8fe8d67033a4292911c0871bca357401f819d013147f602a91c38b4646ca8dec0551b5a36e46db85a324b945be06480d70d86019c0ee81d1093e06e402a8087017a1c84417873b0f86360423b83ff216a1c8c40e87b7237a36b46de8db9088e45ba8dec06703a21b0c0ee849f0372015404380bd0e4220bc39d87c31b0242d438f882d0f921b4c7158e270ac2111c2614d81810e127c0dc91bd0da638a429185fb1b0146f61cc8db49b57019c0e881dd016a035407380e901be363c6da8db11ab248dc398c3991b5d019e0a48011016a06e406a80c900aa35c46bb8d89010e019c92687311af20abc01a8dab1b1a0bcc8de913501d2037c9278d7aa37b035c06785990b46360c6c58453087136ae00880b51ae205246c480c901ae03543988d791aee0aac9268067010e06e402a86430c7e16646d5913505ca0cdc6bd5135a26a0992398c011029236249268d7700ce02d46b880870372035c06a805505d61cc46c686430c7e166413287590fc21c9c05e8dab81d203ac6bd86591b0d1cc60088d7705d605246c4924d016a35c404381b901aa01543988d850a4617ec3698d7f089635cc07380bd0e4220bc39d87c31b0311b4009819f03151cc606b80c900aa1b0c85a84771b060ffc2d18d81007e111421187b3105a1ea420943bb81ae035491a41498022077c6be406781aa032410c821f055e35e2008c6870cfe04dc0088de100ce36ac1d88379072e05241dd8e1f02160de417880d701aa032402a83990e6209a413185990432190c15791a78da63812398c1b90d861d643f08731029614fc2a28c20a3431b0c24c849d24a90eee1bc83bb029144f689e826882930bc405a80d701aa03240a491fb0ea220b43b886d31b5218fc32291a11b2e03a419151a181ae035431f80b50caa369a6d5cdab1c2d461e2fd8df6a28b0bcc02a80e9017a1c7c391882d103a1dc43aa832304ca191430a859922fd44fe17280d701aa190c31f85990c8a099489ed0af064536ae06a81370022112c6d94d63855e)))) (q (q (ReplayFast.packedGroup 6 0x4436184071bb6111c8468e4e9bb7024400880550d86108403884e3007600f42ad8d6f1bb603648e443b58e4620743aa871f105a1c1c702809105fe37c41d88dab002201541da82f70436078c157826302c2009c018837306f2055c6c6528f8c8616cc701528da51638e46fd848d0df238ea945c417092a123c6fe86f91c854a2617382f11bbd4a1e36286c7060618fc32185b123f219c28dcc0551bce37ec048830323711e3636180110f1902d620b8dfd0df202d2942c10b06f202ba941c51b1c3d4a062d19134a4ff05840ae523785ee48da0c1c183002d49f615a9276a4f70dcc1eb526781261b0c933527981ee1222933c4a1020a499c23b4af98c2e186c0c28af89b8301547208dc11c6d49de01d809a9b6f168c6db481b80aa024417f82af1bd2009c01a821904460bcc6e980bd007a1c7c89a882d0b32206c893527580aa44ba92ac093095a1b0c23b802924aa18fa939c51b0a423912857c323215e44ba937c48d00aa101c937527180aa49be2238422a4db44bc3a8918d24d320b42cc877124d218ea6ebc05505fe0abc6f6822305e2019c6eb4d6181d2037c6b0526ba2360cc28fcc091055e009c8fc5255812649528fcc6c90d8e024415582af01b6088c8fc52698c8a0c8a933c02901b5499615980b2934f392c043848d24ca380417589a6a4cb392c246808701220aac8b483331c21495626a80daa3f303e416f51ad81220c0c15780350d8612b423b51778c86365e2cc9134816b01546fe8e4301220bfc18180eb01691be625386850cfe024417f83030c7e190c32985cc816b0abc2238de904460bc46e98067817a00f48fc401181aa035c05a806701d2037c07580111b2e355c6d1847b21c646b2008d25503a6035c008806701d203ac37c9177073238ac713922b245e030c22684d924c7198c717517781aa035c008806701d203ac37c92592456381492a81d322ee37da92cc63f0e8e382c32c8e3a9c63198c72846f9a4aa07540e981d100ce03ac06f80112456496437c91a7073238c291ace5309d23632718c67f082e13fc3618e2d1afe38c47158d6509d211ec91a8ccca34f37dc8d38e00a4bf392492ec6d31c891be6008922b00ce037c075925503aa49740e983991c5a38ac6b285230df149767008d5f1bfe148c23d8dfca4b349540e9806701d603a4008922b01ae035431f925924b61964917525b873238aa92ccdf30cb237fa92ac06701ce36ca929d22b1be9494623391a8a49f42d4714924d8bf611aa394c729017949266c485231b0946868d082ed05de389c3a38e30a34348ac6fb8dfb0e8e4682377c81d0ddd48c68d09230a23b1b0c88e52418d86389c71690b50a4638a291ac5fb1c5148c66fb82ef1c6145fe8bf8e24a447490490bc39922d9481606b80c301921b0c36380ad004211dc24051fd817a47e638f882d0e0e01c28eec05502c6051a033c01100ce471e1428e20a30b01548c251bd89d236128d6c011245602d43e3cc270f8e36a28d1c5fb08d94686176925ea30b02f48bfc71f105a1c1c02a8dc1807e11140384d818d861f343e8881d0f361edc3948423017a0ffc20382ed08ee37f2395c561246114ee41687c90989019e70380b5002248ac8c481b901ae035406480550d861cac321853b0b32170c6c082e700ce07440ea8dc1017a1c8c40e87b722fe39446c5919f09d2391c21383ff08ed45fe05a80112456367c8a2c3991bf5370671f849b1ca1019e39580110a76019c6e04db780aa471a6c0c72b002214ec0338dc10e56004429d81d31c5d1cae008922b117e0eec03380b500aa1cac9208055016a004403388bf24560eec3959189037246148bf85fb228a02f4391881d0f6e451406b80c900aa1b0c36986251b0207546dd90b508ee36e41ff8423088a36da6c0c0d7019201543618e45216a11dc71e83ff1b01451636191a1093e45128c2cc27073245fe6d7917783aa45b63698e00a28b12740ea8d9c906742d4722472ba45646240dc872b1b6a366c7188df71c5a07448d58d7f017a042c390882f0f8646b40dc91ab017a1c8c40e87b70d8638a48b690b506e6389c133c4e9015d019e00880d701aa019c31f88bf1066019c00880d701aa18fc45f86c50d9207941fc8267228a48ac1dd80b522fe490405a8011245646240dc805522ed45fe05a8011245646240dc80551c6245de3109128a28b385c18a80d701aa18fc008922b016a45148fc924104ea45fa8a2c0d701aa18fc89fc6171c45099e36286c903ca004406b80d500ce18fc45f83f9245602d43618267106631bc64582a11c0a36546fb86d3031206141e18e0103be35e46b1c163242520ce1ed8e1684cf004491580d701aa019c31f88bf07761b1436481e507f202d40dc80550d8e20cc1ed82671b3602540ce81b705b629f2419d189230a322c31592411c61099e1ed8e3104ce124c24c849d1065099e05a8011245646240dc805512fd019e008922b0d8a1b1c0338d63117e19a41dd8266a24b058c90f4e13a3ba390424a8e4884cf099c32280112456384c02a803d00da1c2c40e8775063e45dc1598df69c27004491580b51c2637346c883991b8d384e14080109ba31c7c05e426784ce077c70f4d63802214ec71046f988f638a2133c1631af9019e00880d701aa374432280b5002248ac8c481b900aa1b143638067117e19a41dd922b0502) (q (ReplayFast.packedGroup 6 0x40496a809308ee00a406d82f724454b56391881d0f6e1c8441787c3082e123c0c1808725aa49c496c8467224d35766ee92371ab94b66247818325aa1c8441787c3010e119c72452d5880e497a39dc055091e111c20b929f0e4620743db92d30e4220bc3e1873b0e3e20b43e48707038a19fc34285d10d864b5c96a809308ee0ffc262861b24e14b56223848f082e060c04392d524e2449c2d1846d1bda36b430a9208a5af0e641da52d58306021c02a86c30012004c203841d00de062c6dd81f319e14b4e20b8421084a0ffc2039293224e3922232c447091e105c0c1808700aa1b0c342867f08ca38b46f181c725a6388c6d585d10b4602f4680871f0e46185c416881d0f921edc264853f08494b4e06c848f0306021c2568e29080e4b3c93785990c764b4632a8e2ea59f1ed4966c82f0f86119a6c5cd65246e37da232c447091e021c02a81c51b1636ac05e92cd09c64b3c069801108c94b3e04381c501b203340bf9223246a375c15784e90432374c6bb52cd8e4620743db8721105e1cec38f882d0f921c1c0e280c7088e123c0c180870022015421084250012004c037818b02c20e640cd84c3076a07cc2d1820f1b594b2e343867f071e0572964c0550e4620743db80b50841362e25681c5091e12dc04380550d8e362c05e82ed05e2377495bd2370909362e25680d9088e123c00880550e4620743db80b5084249c427185990c7619549418e5109d2362a941c0d308cb1a1c33f810f071e057a05ac1c5010e101c1cc80b48307004494184650306037407380e901be03ac9608db1256e0bec8aa808d1b7a12946b152c78216477257dce23061200441e986c30d921b1457d518b8d86156c343867f05f60f5c27a8392a27b02f48c581469b4f004402a86c50d8e0c241e983d70c7e190c1ec83730c8a19c42cc85b11b4e44f46f352c580224a720c1d2830d8600440c18556a5831b0c96052c38d0a19fc170863f0c8617343298deb05ca383a951c0bd0e3e1c8c416881d0e0e1edc9518420a58338ac8478db48fdb05fc0dd87ed1b6a4afe1c383d6a57b1b0c84791551c554a4e36191cf812611da6b1d11b01b506263e484c283074a0c2578e192506129470e8465250612cc2558189030622fc2908e289ab7111c02a86c3080e4a4a0c4c183250612ac06c8465002206140c485211c520f5c1e9915506e60e1c1ec8dbb1ac636120c1c465250612cc711818305de12ac24580d9010e004402a8187017a1c8c40e87b70eaa378410f85a324de09ac93d8e2883074a0c25984650306356c91588bf1bed356e94184b3094a1b1436381830cda111c71184ab095e122c06c80cd02fe1a1433f85d1239e0aac15881872576021c02a8d5b1c1a191c4bf52bb85d20bcc6ef51cf80aa01946f98ddd0b46473a0c1d2532506122c0438187030a4aec94a8183246e37d20c1d2830966388c255848b1abe060c6ae52bba50612cc71184ab091637f46f4818385e6060a94ac03b080e026438b881d0f6e4a5295cc4a5095e38ea232d28300221b0c2ab92830956119295bc6c31ad6423c6ac4db18d8636c48478e0ea56b1b0c959908f1b5e48dc6ac52b39ad648dc6ff4d6f9c0a48dc6b7529f8d0a19fc94f446588ca03ac94184a50a42390a950c307254218fa958c449098549e604986c308ee00a436382f924ce49e406d52afa50a13d46c14747860e1d1a94ec6850cfe0bf431f864323924a72956c6c30022122c2ab4e3f85f21d1c31f86551c7d4aae02a8d96a50b07140439284a2ef01548bb52a9895e12cc72052a78c8e1312952c0552547002403852a18c8616cc338529f85fa18fc321929d8caa1732232c39908c94a6e25284b31c9d4a5602a86c32529119694190ad08c94a661ed8aaaa15b1b0c008908d8956155a232d28300221e3423291c91c25119623282f5038a4a0c043801100aa1b0c05e8723103a1edc846922b1bfa4a5c8568dfaa52f48ac02a86c3080e4a442528dff252b111c949c1a908414a4600886c30aad49fe91582851c05423623282f5010e071494180110d86370c93f92810a4238e410b84af211a3612940c0110d8642b46f3527f81220bd404381c500aa02f4391881d0eaa1edc38f882d0e0e004420b8d5b1bd2449c132826904320054003837306f20abc213806d1b0a0344271927e9ab7021c02a80bd00221b0c6ad8de501b2155a6f2c0910e3e20b43838055055e088c6e2803d00e211146f24d5b880e024402a80bd0e4620743db80110d86168c21384e30ab6036415782192269060e048808700aa02f4941801105ee489c91b82ab055e0ac410c81831ab6472636190ad895e376e278855a9ab71c7c4168713010e49dc6b34183810e015405e8721105e1bac38f882d0e26356c01e8dd31bd2357420381829ba701549404d5b8e4220bc375871f105a1c4c04380551ba6356c203803b0307060c04b4dc385ea021c0e28055017a1c8c40e87b700221b0c6fe8ddd1b8637ec10b84af211a35e26e1c01100aa1b0c20385a3084e49bc2718dff094a156a232d2830f1a0ec400886c30d0e19fc7028e4901220bfc6f88ddb1c26123423282171c9e0e5c6c6908f215a042c1bc8dc3030a358a6edce0501220bfc6f883b11b560714043801100aa1b0c05e871f0e4620b440e87070f6e376c7208217095e3634846c55b02160de427180ae9bb7) (ReplayFast.packedGroup 6 0x386c06d809124c2260289fce4d1c3925f62a3826b06560bec008911b03061b0c342867f082e4a7c71185d10b4638744be810501b5151e135832b05f600441e9915503061b0c8c585471b5a37b42b08cf312ea49ac31f913f19e9151e8aa83b505f600441e985471067388c1a0863e84d70cac8aa826b106606ec1da84a51b7920ce13588331c32128c70e426b865600448aa916f04d606ec1da91c91b7109ae8b7832b04d6388c6f080110a8e472470c45479b66004417d83d706e6151c70f4db3a2aa36ca2a3c08700aa0bcc0c186c30ac233cc3128546a2df0cac8aa8833037636ca419c26b1c463784008832b05f60f5c1b9808700aa0bcc2d1854684d7129c1358e1c8a8f151c05e426b8656455425983b5096209ac70c43b5838e06ec6df426b9bc212cc1358e1e867b0bac897426b865612b406682fb00220f4c043826b05d60ed470d8407067a49ba1dac5990c76195419d82ab1c050cf60c18087259d09ae223801105f60f5c1b98055017a1c7c391882d103a1f243db8755067a49c400a826a867b184c8aa82fb0b3218ec92b864524110cae0c180110d860ed419e8e2b020a20cc2458e4d23d60cac8b74833876a0cf471581050306021c00880550d8620cc71692c1094a06ec726855b1b560cac27180bd1c4e1c8c10b881d1afe1cb49634833876a0cf471581050306021c00880550d86071c4198e4d1b56388c05e8721105e1f0c1958e2700c642d471490e301b60bdc92650e38d8602448c389808657388c6f186c30d0a19fc20b85a30ba225e44be8d0101b6185c17b8d031bee0cac1508b5e9c9b0bf48714833876a0cf47158de303061b0c342867f0946129c71385d11c46168c680861724c6340a19ec3b5067a4ab43618e472496394c24e84991066488a723c48b0d864a7c17e863f216a196472584971c850cf619e83b52522060c36186850cfe033406c84a5095e12cc255929b257237ac72185d10b4634042fd83b90c2e370c6368d031b2f0cec155433d838a0ed40438d97067a4b6c0e2808700aa0ed46cb833d1b5602f47238e4d0732018c008881b8da6392c70081051035391e0c180110d861a1433f85d124464b5c2d189791a020e6436986171c02391c681433d80224a7c17e863f00c6196419e8deb1bfe0bc410f91769b2f0ed46cb8dab233e488c2518e4b0da6393a8cfd2db038a021c02a80bd0e4620743aa80d9019a39342d1839907861b4c70091b704d539360e2808700aa4b5c05e4d9781b207141da80870022015425684a70962390c7258deb1c76101c17880bd0e4620743db8d97233e109c6c38db789c64a0a6cbc5990c76119632a8e4c876b11941da848b091e124c24692c522390ed61da8de308ca004436185570306021c25784b30956389c7118e290b46101c967926e9ab71ed439dc82f0f850ed62328011076a122c2478493091a4a7488e43b588ca004436183b50ab64a746d584f10e75206e04882f701b51cee36180110ab6138c94e8087038a015405e8723103a1edc23b92af1bcd11de02a844725a50ed60e28465010e015425784b3095636ac05e8723103a1edc1da8de71ab637a21dac087038a015405e8721105e1f0c38f882d0e2612ac25780d9019a060c1da8447255238e423584670bf6002439d43b5810e071402a80bd0e4220bc3e1871f105a1c1c25984af0956060c1da8e39254a119a1dac399010e071402a80bd1b6e0ed2232c183010e0154361846508ee359c40d8e2d1bc6389c0e38063216a38a49288dab017a1c7c390882d105e1c1c3e1846707fe005495284411b2d494617e92d10c7d359e3618491091a367240dc47708ca359c6d5922325b61b0c85a8087038a015405e881b24a20e64390882f0f86060c04392b6a4a311040318087038a01541ff80151b2f365c21c481b8d8642d4390882f0f86060c04392d510364b74711481b8d8642d4390882f0f8607140c18087076a494417b84671035391e17b833c9acf1b0c94f82fd0c7e190c85a86550b32359c6f781c50306021c02a82f1017a1c8441787c308ce391a96fc055017a1c7c416870700e2001c89a4d679ace37ba19ec09105560cf406d52d98202083a6b3c015038a021c02a82f1226911de2328183010e015436180cd01b2122c6b38e2d1c4e071c85a84b11c5236ac71180bd0e3e1c84416882f0e261f0c233800908ee49369268df688ef48dc15584771ac9359e24584650306021c02a86c3038a359c6d580bd0e4220bc3e19223216a4b5c96c92b725bb468c92e52b7896e1b1c23392b723514b6623280550306359c2458087038a36ac05e92d72446004496d92d908821c8c40e875501a60ffc00a92dd09c610ec2cc8264a5bb122c94286d31b1213e494152db9bda1b4c6f852d98d8642d4390882f0f864b5496d86d3038a122c06c80cd0306021c96c52db8e4220bc3e1848b0306021c233911ca5b3375c72291a31c014b5638f882d0e0e4a92911ce3d0da639026b3c1c5091603640668087095a12c471c8de705e202f438f8721105a20bc38987c308ce00241cc873b9bf648dc1558d6708ef0ac404d44658306021c02a86c30d0a19fc20b848f088e119494f8dab0ba211dc7168de31c46071c2d180bd1a021c7c3918617105a20743e487b7099214fc9694477882e119494f8dab091e021c0bf801100aa1b0c0e280bd0e76))) (q (q (ReplayFast.packedGroup 6 0x334223808700ce38b46eb8e3480cf12b406c80cd088e0514043805508ca06a415782230dda378c7048dcd05ca019a376c447028a021c02a9289017a1c7c05a92c9105a16643e4863b0c8a14fc2644465895a03642238145010e0154135d149017a1c7c05a882d0b321f2431d8645098906a62568145010e004402a8df31bee0b9c05e92c909c613a49418d78828b060c00886c3061a09ac03082f9028a122c0d486ed24b2388c24c8465020a036c31589808ddb06a424582f9082e125423292671c9a384a232d2791c8506a6245848f0926123488e874724f238e20a2c26b05f200440a281a9038a1fb48aa92bd12f906a60a2826b05f248ac030830d0306021c0bf801100aa1b2436181a90df645541e983d707b20dcc1c3846524b2388c37682ef017a1c8c40e872d1c76041493380db011a26040db85fb110636ec0ce8d688ddb00446ff8daf1af204140b1810b01b6484c046819d1abd1196043805508ca1bb417780bd0e4620743968e3b094635f271dc0551b7a44946c346fb8352051413582f924560184186818300221bec92c8e4f1c7e0e6471d4e4f9c56388c082926721c6036a71dd0a51c091bee95c86ed242e38ac2518e268ddb0cac72784a31c8111966ff84a31bf50cae25384b11c7506a60a2826b05f2060c00881a907ae0dcc1c3832b227e388c8b784650dd90cae0d4826b00220be41eb838706e605149158183010e01541958e2322de119470f84a5095637fc72182ef0df513f627e80bc88cb105c33f853909fe11928b7c1a904d6004417c83d7070e05149158183010e01546c38d7924ce0bbc6c286fb817a464c27ec73b0e41119604386c3021613a4666862d015d0cae20b80870d8619fc25984a70a8e13fc6ff8d87021613a466682a3015d06a60a2826b05f248ac0c18087002201540d48465246202f4390882f0f8613f4043805504d648ac17c81450352119491880bd07320caa232c63f1c9a11920d4c14504d648ac04380550352151c91880bd0df638ac2528e2c8df71c8441787c3028a09ac9158183010e461c71a84a509564a6c8c98e428a8f12cc2538e4a8353051413582f92456060c043801100aa06a491880bd0e4220bc3e1916f09fb37dc7158e2324ce464c714432b8e4220bc3e1814504d60be49158183010e00446ff9267233e37f20d4c087095a129c7218e2b1bfe101c1768181817a4b34390414584d60be4030808700221b0c0d48145038a070c3f69155020225f46bf80db0ab613f404680931c4e359471481812529051619586fb04d6004417c83d7070e0dcc1e99155035248ac0c186c3028a388c31f926b0676260415088b6865706a413580110656151c71f8e2d2392389a871d0e31c5138fe91580110d86360671a855b073213c46fd4547810e01540d4826b05f20cac8d080bd0e4220bc3e1922b03061b0c6c0854723d536060d48e3f04d50cae0d4832b04d648ac9488e351c590cae135922b010e01541959231017a45fc2a3c6d325ad0cae22381a9096e09ac17c922b00c2060c043801100aa1b1c31f86450a8e0cac6da810101b61cc6046809309090cae195872a8a8f09ac17c81a90c86166431f864524560184043801100aa151c08080db012602d41e280bc8a8f111c0c1808700aa1cc43618561241225d46c041a984d60be491580110a8e0ec48aa83d70fda0dcc1c381a922ee05147114d7d9b0644946dc4145810e01546fa82ef017a1c8c40e872d1afa051490f5177896238620d4c54704d6004417c83d7070e0dcc1d891550fda48ac04380550d86111c8c58e2322ee387c25586fb05de02f4391881d0f6e1cb40d49184a327101c8d151858842004c203814b1b0945de22384170306021c02a867f0a72461427f82ef017a1c8c40e87b723261b0c8bb518b8966387c2a3826b00220be41eb83870cfe105c25984ff22aa0ec43f6922b0306021c02a86c3230a462c05e82a3249b33cc29f8ccca31712b42a3826b00220be41eb8387076245543f680550e462074396918b1b7636140b1810b09d2051a8c5c721105e1f0c0c18087233d461633f841709fe1b0c6d78d790ac213a46634547a30a151c0e2897d095e389a2a3d18504d648ac2a392310306021c02a86c3017a1c8441787c3231647ae6fb91b79c4e493c711518b84d648ac2a39231010e015405e918525ae1b4c1cc8e01095e37ea8c2d185038a385a8c2c26b2456151c9188183010e015405e91850e4220bc3e1918b1c5a12ac714919f880e119a8c5c26b2456151c918808700aa02f48c28399230f48ac70084ab0e4620743db922b252e37f28c2c54722de385a8bbcccd0c4a10928b7c087230a1b4c71b454784d648ac25984b112fa151c723d1451c4d25f60e281c71c59151e04380550a8e02f437d82ed1c2d1bee929826a865715841954547888e12b4259826b05f21c7c05a882d0b321f2431d86450992387c25684471c2e14fc964432b8d8633cc15183c51bed02d6391881d0f6e49bc93880b51c5109ae00886870cfe0cac17d83d7072609ac24585470df64a7c10b8e468df70bec711924b093a126437d92671c26085c72245478916123c8c58d6684d70cac17d80112236060c361826b0a8e25f46f5810524ce393406d8de91c4602444c085fb1bb925f6195818304d6151c89f8e2305f6004488d86c312fa386470e90b5020a) (ReplayFast.packedGroup 6 0x123c249848d1ace1e3488e4067828a02d400584b7028a1b1436380b50cda019c0c180110d8606a43d9846b24560c9439686d31b011cb605a846b2456060c03384b7028a1b14363866d035248ec192446b8f6606a425b81450d8a1b1c05a866d00ce060c00886c308d61cb40e281c30f6e25f2396c0b51b5606a425b81450d8a1b1c33680670306021c02a8d7d1c46378c19286470e5a02442cc897f226a0ac48f24d7d816a36ac0438055017a1c7c4168771035235f432384649afb02d46d5808700aa02f438f882d0e0e019c88e8d7500e2112471b4d7b89c613e49428d8c9aeb021c02a80bd0e4220bc3e181830012119a3d9c1a9096e051436286c7016a19b403381830f6648ac6ba83258d86388c7138df70c8e42d41924d75a45602d40339145095e1bb23d9c1a9096e051436286c7016a19b4033818308d612bc4be86c30306019c05a84b7028a1b14363866d035211ac85a8dab01b2033404380550f66388c71486471a0e25fc2fd82b1055637da3d9c18300ce02d425b81450d8a1b1c336846b095e036406687b3199b0aac3f6c2b10fd9201e3698dec8fdb021c02a83b922511ece05a86ed9c6a1b4c91d446b8d0a19fc72085d10e5906a60a280b500ce38247058e1503521bb400886c31bb506a60a284af0dd902d603384b7028a02d40d49177030106a60a281a9002211ac6d38d7505ca4a1c6f3446b80220c241eb8373010e015425984b11bce38f417281c722d202f44038dfa8353004470584b1250e1d1c6d387b31be502d603384b7028a02d491581810962391a05ac067016a004436181a908d607140e1897d1c4e1ede8968d7e88d7019c05a81a9028a060c043801100aa1b0c3db8e271bc642d494382e51c5237dc05e821f0e424aac41786390f8619144bf82a108d51ede1cc8145010e015403380b505ce02f4391881d0eaa06a4399826b089237e2399c01106064a1c3218599237106a6043805501b212cc258897d1bce389c17880bd0e3e1c8c416881d0ee21d540d485990c7611de322846587720c8a0d4cde700aa46cc8dc40b5828a004470584b1250e48ba033c4b7028a060c36186850cfe1b143638417016a19b403388bf1c461744396846d1bbe168c039c6171a01019e03380110d86119405a8073245648c40a281a9245d01ce25b81450d8a1b1c05a866d00ce105c0c1808700aa1a1433f8dab0ba201cc05e81c51c461cb47044073882e19fc34285d11b5612dc36286c70cda111c00886c30e3e1c8c416881d0e0e1edc3aa847709c6156c38a872d246a017c039472d8c8e11b2039c4e3002201546f8923500e201cc003816104c60dcc0ae47159c123854376c6d31c2102d60338447096e05140c186c30d8a1b1c30980b507620c2431f86430ce217742ed83d1194d02d60a284b700ce060400886c3016a11962ab897c83031b1436392a0816b019c2238145010e004402a80b5229202f438f8723105a207438387b70eaa0e646f192df225e01c4039859906e600240b0864308420344271814102ba35fa05ac145030202d494482e51bc502d60c08067088e021c02a80bd04d646b41818715016909ae0438055017a1c8c40e87550e3e20b43b887071bba37dc96f80710b32001c31c82630c8a0ecc1914181828a38246f991ad06061e343768e1080cf12dc0a281830d861b1436380672456060445f866d245e09ac0e2897d1c4637dc2558647064b38a42fd8d0684d70514033922b030222fc91792310353111c0438055017a1c7c41687c9254e388a0c0c06701b20044259818112fa4afc8c74181895a12cc033922b01b2111c20b81450306004402a86c30cfe06041e983d707b20dcc1c384ff03520c94171826b05463332192c447028a021c02a80bd0e4620743db872d230a09ac70f8325237909ae70884e91af506a620b8e011bfa35e4203914309d21ccc3de8420830312b406c8447028a021c02a826b095a019c91581450306021c02a8df71be637f417380b7880e0602033c447082e12dc0a281830d0a19fc36286c700ce19b42e881a9016e0714711846d0c8e1194704446d8d86341c3128d0288cb01546ef84650b46463205bc14500ce002c0a28067035202dc223846d0df70e646f1446d810e4b7c2d18e2283534aec71140b7828a0364033808700aa02f438f882d0e0e1f2405b8447082e13143238dc0816f377c6e48e150436374a033c0d9088e051400880550966019c05b81c712fa37b470883d307ae0f641b981a924da38020d4c0d9019a0abc15582190562459a033c4b301b20514043801100aa019c1eb8373035237b470882e5017a201c37d41a9828a06a414e846d1aea1ece1758dde88db06a400880d900ce0f5c1b983d307b212b40a2808700aa02f4391881d0eaa381c19292751bd10c960438055017a1c8c40e87b70e4220bc3e18183080e49bc23685990542474a0d4c0d90022019c1e983d9095a03342238145010e01540d482af055600c411182b10df61fb41728de91b8a00f403887070e1620b440e87b30eea49bc192859922f51fb606c80d3028a004402a8e0d1b92101c01e80710e0e20b43d9842109c613a46bd816f02b11bee06c80cd088e00441e983d903520aac1588055017a1c8c40e87552252119600880d907ae0dcc066914d1bbd06a602a8df31bba0b9405e92df24d21c7a033c4b301b2)) (q (ReplayFast.packedGroup 6 0x5cc2ce815c877714fc23243258a4612c424587c30732467c71341a9828a0bf402f818300220eec69c8da31b1e03f407783250352036a1ddc14505fa37d40c1918907764a7c32182170b3211dc6f68e451b7e392c02c821f091a03bc89a4477842e105c23b8399248111de0a282fd00be004436183991a8e38ac6da80fd0ac225d406d43bb828a37d40c1832507320eea232c4bf08410eee71580ef1b69060e0c182ed05d6378a0c1c1831bed0c9625891bf0966122c0a29189017a0c941dd84651b3212cc00884770a77351c1478e2e88ef0dcc939810888d7148c70f4465891612c48df80bd0e4620743aa80cd05fa11948fd8d9288cb122c25891bf017a1c8c40e875509661a1c33f838f225e378c6f48ded0a4604221ddc6c50d920fda195d1f70c750c9639288090fbe122c6fe8d951bfe38046d785230ac236dc2a5419989664a7a033c393248d004600880671b31004604786c300220662135c6c30a7e332a133ce050b4637720d4c6c70e61060e1788ddc830302f429d871e829345643834145894e3932039c1c9039a36244608da480cf004403380dd01d203ac03981451ac2383c046800b0612129c6b1414580e6019c0738db280e701cc70b40bb9bc6388c36186850cfe174471385a31a0102d640b87a70f4a0f8a039c39900ce03a4075807301ce02d46d88714816b019c06f8d8b24fe019c06f8d5d01ce03ac95a80731ade00440c180b50176488c031881a81771b0c342867f082e168c2e88979103502d60c1806701d2037c0758073016a1b0c342867f0946174491185a31a02185c3698e3108d902d67078e2b07324aca039c01100e6129c726806701d603a491680b480e7019c0758e1c80cf05140d4800b035201cc2458067028a0044309830907a60f5c321863f07b20dcc32281490302495413a80bb15f6099c13585a11bd909ae02a90ae84cf383424b8e108303051403981a909160c2431f86430d8a1b1c8ff41498612184c2458011016a06040a492551bfa125c57d8e00835306a41cc807304ce492c9568e2c84cf06a4039848b0022099c1358747060e49541cc8e27092a38a2135c07309160044361826b064a46ac7168ddb1c4d0c960c1814505ff1b2436282ff0d0e19fc1c742ff87ea0422135c1a900e6122c00886c309360e642ab8e2c84cf0c940d44109877204220d4c073091606a49258267093a126495686c31b39099e00886c30aae394a0d4c073028a00440c081a92352125c3c68e008353126c94590ad1c01060624591ad250e4a3205ace0f1be60c0c8fc4073828a01cc05a800a829337fc180826a816b01cc05a8067028a004418483d703520b8c17f8181094e190c13a807306120514033801107ae02d40d482e305fe0604253863f0c8a0f4c1ec8613010e015457d8ded038e05220c0c373010e37ac1c381811b0e0cac2a3810b0386099a17fc0b503520b8c008807306120f5c1b983d307b2019c0438055225e1d643a887e1105a1c9c3b880bd0646071c32285470c7d06a60088073061202d4033814504d6129c84881a91c0509ae00883d706e60f4c1ec80551bfe024417f9133055e37ac158821905ca459a039c0b500ce05140c1808700aa1b0c235807324560eec05e8721105e1f0c135846508ee1194135806708d6021c02a80b5028a01cc91583bb017a1c8441787c30e3e20b438981830b6638ac71191931c5211ec93e8d648b670e64232d25300e509ae0338073060e09ac1cc8e2b094e190c2d98e2e84d70c1c9158dff094e4a3a039c06708d6060c04380550d8609ac6d580bd0e4220bc3e1807308ca11de1cc91b688cb01cc033846b010e01541358dab017a1c8441787c303061b0c2328e27216a38a4712840308cd1196039826b08ca37c4940880688cb01cc033846b010e01541358dab017a1c7c4168771016a1cb423b86fb01a203642cc87330c361192399c08700aa02f438f882d0e0e44747208d7500e211046bd843c8e5b01cc1358e052352118c6e192168df7024405e871f105a1dc489a821907720ab4158831a88ef024466680b480e7019c235808700aa09ac6d580bd0e4620743aa80730732378c8e18e2280e719fc1358685082e17446d5806708d602d40c1808700aa1b0c0398de31bee388c04885a31a0244d410c8617055a0ac44bf407380ce09ac235808700aa36ac05e80731be2377423b9291100d11de06c8de480e7019c135846b010e01546d580bd0e3e20b43b880b508ee19fc34284170ba2060c36186fb0b4601cc23646fb882e021c02a80bd0e3e20b43838dc084d7019c2358145010e09ac19586fb22921cb41cc8de3043e4aac31c86531c5d1cb6033846b010e01540a286fb229202f438f882d0ee209ac19580b51bd638ac10f92ab08ee18e237dc06708d609ac195814500221bec71392871bed1bee033846b04d60cac05a8145010e015417380bd0e3e1c8c416881d0ee21d5439991a91bba11dc0438055017a1c8441787c300ce0cac0c18639222a4aaa235c1c503764b044be426b84d60c940a29149016a021c02a80bd0df61c8c40e87550e3e20b43b884a700aa46cc2cc86390c8a194c19183b91c5d0c96033925a84d7105c05a8067028a0c9425386f9258637dc0e291d104d50c9605a80671bd637fc71582f101220c0c15581c50fd906a618091f8816b0514703406780ce) (ReplayFast.packedGroup 6 0xc54263426583aa083a10bc063087d06a6296855682db1d8c39f41459e9240141cc8fd481c30fec36683f2816f3edc1bc8f1c80cf01cc343867f016e230403340b780e60bec05b83d701ae0f3c36186850cfe05b4070853b06820a3c31f8d070b92051471140e182da309c03982fb016e03820b6cd9900e602dc17d83d70a76035c1e786850cfe05b41a0828f0c7e1c8a0ccc53f169d05b603982fb01c30f5c0f0846a816f01cc17d86870cfe0e4c0ee83d3016e0ccc89940b78a7601cc17d867f0d0e0e4c0ee83d322aa1b2434280e1036e02dc61381a9042e06642e88e2306821b0c0b6818515f22bfa0d4cc2705f607741e982fb0d861a1433f8341051e0cac2e48e231ca2148c0b6c46d028b186c68040e181fa01cc33f86870726077488d82fb011a036c0d484cb02d902de039867f0d0e0e4c0ee911b22aa0bec36486850d8e06dc05b82170332174471187c70bf637746d78d5f1bf606742d188950ddd02de36380b7097e1f1a05bc07322aa0bec33f8687072607741e980b7019a03846d785fb1065038636481b70d8603842918883033a357c1508333116d03860668e0104ca1c846b640b780e645541da853b01fa19fc343839303ba446c17d808b01b6122c0708dad1b7e36bc02c82eb0a4617ec7118145096211dc05b8db881c301cc29d82fb0cfe1a1c1c981dd07a60dcc34280e106820a3c19587238b92388c30b846c81c30bec8aa83b507a6148c6f682651ada01640a280e1134d1c8631f819d06764544438471589a2120237dc82d0e711bb689782a122d501ce03986c72302121a2cec3db229d09961328e008a7700446a2407380e636620a5c1d101b501ce70b8073029606a422d8073029606a429d80ff00c205ec040453b8d8e011c243414ba456052a23bc4771b7a03946ac447781de03846b54465802235421ddc091210901ce6cc80731c2d0bfe181864280e701cc70d4267895e1742132c5fb1ca501ce039852105fd061e02c82648307024436486c722ba0aaa05ec0f1092202f20b9c725017901ce0088073019203540dc81731b36368469c8d930116016417881830f8e36a4913923705560abc24c8d911aae0ac400f8041017603940708da32136363a0c1cd9305e201646d0808b0372035c06a80c9028a190c6d18599091a060c91b82af1aae08640c341839b4205146d1848d01aa035c32185991b2606e40c180e501de355c6c781af04cd060e17880591bb105ce0b9818284cf035c06a863f028a099a0c3c0e5226905ce70d84651b5605cc03980d501921a1433f847703aa14ec9139237055e00d40c383bb010e004469f8d531a7634f469a8059093201042a3c0e123c5061e29d9237030d14ee0a5828f223d11de33f846502e601cc06a80c90d0a1bb491b82af006a061c2ce83bb851e17248454267866e48120b9c1730307004429d41738cfe01cc06b929f0d0a174406a80c90d0e05cc6f48e49224e11dc06b929f1c92077c92e417380e6035c94f8dab0cfe1a142e88e13237e021c0dc80d501921b243438547072e05cc0ea8e2303060a74913923705560abc0db82b10432099c37d8de71aee36b46ae8dc5080e042c0ce804101c2005c1dd80968df70de46c18d731aaa168c070913484cf00441338d3f051e37ba133c6fb04ce0a3c8d846fb8d8630940c28aa284cf00446a48d351a76168c0ce8aa28307052c0c1828f04ce37ba0b9c6870cfe151c1cb807301ae4a7c06a80c9073216748d3828f02e60aaa2a3c67f00e61b2434386c503a2077c1c783f708d6042223bc3971b0a0de461f83990772185c6fe8bfb1b2e3102133c379073235e20c1c39904cd052e00883991a8101ce6cc80110a7601cc04882f7055e009c91b814b030e041425180da829701cc04882f7055e009c91b86c70dde151c92f807301220bdc1578027244e48dc15582b10a8e021c0e2814b0cfe0a3c0c18687072e05ce37d817308ed1bee33f86850ba237bc33f84ff0d8614846128c13236248d4720414b9c2646fc0a585b30b39060e039809105ee0abc01392370d8e060c377c4850b6704142d0c4a501b5060e2a3807301220bdc15781830b3b00446a986d31a9d151e03992370d8e12fe0a2848488ef0ccc08443bb8dde1c5a0c3c6c70909060e01880270d0e19fc1c7817502ad052e0088d3f1a9a34f469a82f10082039405dd1df013501ce0a580730f8e07140e1897d1c5237dc7118d7f042e17ec0c380ba80e70eec6cd81c900e6060c6b843bb838a070c4be8d7f0307085c0cc41738a4649241bc8dec8297004429d8465077611943e386870cfe05cc1cb818300221b0c6a08df71bfa37746bc8e0500b2042c1bc826722da12bc2ad84e302961cbc40487570512371c10d826284cf1b0c342867f1bf617441338521184911960a281a98d8e12020b9c17303521f1a1ddc3990f8d0c9619680da835337d4192828f073238ba0b9cdf500be004417e81a9020205cc94f864301b6006c1dd83251a710eee080805f02e20eec2168080864b00441cc8d4682e706a408082fd00221a1433f84b102e6119469c41738966386c70f84b1237e122c0d4810105fa37d40c191890d0a19fc192882f0e421ed43a987dd017a05cc232c171042a05b422f83410b9a18ea1ddc17100be4b2a0b9c523096246fc245814500be004469f8d4d1a92101c1dd854b09c6))))) (q (q (q (ReplayFast.packedGroup 6 0x13e480d40bd83ba0134076821f01120b9402c80bd204a1874056819b036a404401f872100da0f6438387c110e2122c18490292056196c24e84d9089e406a30ec21f01120b9402c82b1054e1c943af87ef0ec229e41ec86f524660cf430e8373118502f608780ed011225e405e902702de48f2195c1bb01da0cac06280c301f24094613881981da0224172805910690cae09b804d037603b440c82b1015a066c1958c2780da00fc80842d381e6011c16981610102117c81442d39f6e05dc079817b05a52bee1a6839a95f3128c21b4a6586c61dec3cf83dc8cb7198432d86d092fb031406183d2903303b410f805905c6022415387ef0ec229e42cc86e9232e48cc036829f0916001401f844108323ca482688190fe920d6383870d0e1e1f04438874b0eee0f6441a497985c60224153875f0ec229e4374923309720a7a22bc7c122a50b4e02380810376087c02c82d308ba40a2169c047010211040f2897d05620acc056819b05a6115c4bc42d3815a06d424086cb07fa0b4a4d3c03104b5115e7d38293091e115c7d2497d81da0b8c04482a714f248cc812848f08aa406a4bcc0ed05c6022490387c10eca1d143e482a703fa0acc18a84c51f4d06860fe83d9079d02be1b980ae82ef06840bb8fb701d2087c1718ee5056a0a9c3b2871b0fe12256036803b1dc921c610f916504c60dcc1e64833a27222520d0c1a11ed51bce06183d6834306840a24477a13e096a21fc6e900e106860bc81d308ed05de7db814502ee3dac4bc821f00b20b8c04481a11cba0ad43f782a70ebe16643b08a790c8a1bd413183730e3e398c0e192330916187475382d1861219020d0c87105c610fc77281a11f3505de7b5817710663a1c07880f5028a074c046816100ba011c04086f305a225f481246f381ea0584023808101e21bca419c1771d0e05147db8871106525f623f84cb042a036c1f691730da120ce0e9883305663e6a419c0f502c2087c044872507b206bc106417782ee20cc4bcc0e31dc920ce0bb8f6b1d0e21c441948c3903a40aa419c17d008e03c406e80810de70a4c22e902482ef3edc0a288c302ee3daa16cc10f02ad05de10f805905c602240bb8e5d056a1fbc15385990ec21d948cb86f504c60dcc38f8e630386042c0a3920709c6107c2458e9f042e0ffc37980431d3505de0e9887102ee45e407d821f05c60b5416c843f07b21fbc153820d0ec2066c37a82630d3e25e42f785f71dca27a44f88833234925e621f82e31f5220cc77c42d9811220c439282b51d850b5616c86cf05a9230e7db81451ed6087c04481d301ea43d40d782b10e4a0f6410681771d0d230626886708ebf0b8c3af82a685a3013c07a82d1036602b244ac49b240d21c61469028906b080c25d83228657042c0b181bb0e0e1bec195818a9067010410e8097241a0a9a418c08905660874392482f8206083a0d0c041043a0a9c3b2871b034120963d283de85a70b4c41289ed062a28a2416c1c70f8120963048a64903b0c241ea480981c6010415c88088343068404b481b8e1233ec04c481989c610f223bc1af08ed205e0ac83958d5a0e3a1c6c38d0d060e5240ad1c108450ed61da9004817b03c405e46ed80b21bb2405c1c7228d1c961718724901302148ce40bb810a02ea403c0592269200e34a88c28b5b018c2d647fd80b646323fdc0eb25611fe624892088feb06f48ee473d837a1cf23f8c08524ed1fbe17590b0863b004418e407180aa01c2036c05500d901be02a806e84c70164131409b810a026a153c089054d062e043818a8847016c2114097810a025a210c05b0841109e02d8426884b016c212426980b209a20a3c057028d119e04584668133021404c409d810a02723f6c8250ff11e2641287888e6b209439a47e9904a1fba3b4c8310ed11f064168dd08dcf20b437347a7905a1f023d2c7a70f491e663d387988f071e9c3c1476f8f4e1dba3f3c7e90fcd1f663f487d88faf1fa43eb47e3902a200a3f0c8150ff51f7e40a87f08cfb20d433e47db906a1ff23cdc8350fe913863cd84e08fa71e6c40547d18f361f8a3e3c79b0fa11ec63cd87b08e9f1f843a747ab90121f7a3a5c8090e951bae41786ea8def20bc3d5467d903219f229bc7db0a6d13863e984e0802f1bdc00b46f38de6005a375c6eb002d1b9e37380168e43039c02a8720867b016419e47c3812243123dbc09121711ece02890b68f1b040c84b427b80c209ea157c091055d0aa604882a88557024415542ad81220ab2295c6c30a5514b6361852c8a531b0c294443980c610e20abc05f02ad057602f815c82bf017c0af408180ba0202056c08d0159056e02f815a82b3017c0ac4193811e064a0c8c08f0321065e04781968a5f1b0c297443b80c610ea21ec063087910de031843680cf118c0334771881242723b6c06120d91d8e0088d528ebb00446a747598022352a3abc0111a911d560088d428ea300446a04747802234fa39fc0111a791ce60088d3a8e67004469b472f802234d2396c0111a711c9e0088d468e4b1d7415347238c1a1b42390d22500d91c7e0e8805f02d64502385c6e50da11bbe40a876c897f0e9416b447781ea083a236c3a908d7184416b443f856a0acc76143fb874a0fd21f9c61109010ed61cc8f488657070c074870b103a1d2429881fe817b02f424885610e3e20b43a287c90406) (q (ReplayFast.packedGroup 6 0x24419d8e029c4b2444485cdf30a62242a70dd0d123d938568ed92009c270f0c1e84e11856e0acc76d4e0f904238363bd91ec9c173b0415a8f909c1315ac2c34e078196032404983d700e5381615085fe8e6f1a8439b45ab8b561a2a6ffc3a91bfd380e30582da9c031f8c3ca490587860ee44824dff849a0b726fdc6951bf537f686a88389bf70df435b8703105537e614483fc9bef13642424df38126023c2964df184120fda6f7c08d011e06da6f6c02b0192055c282815e92f70e944bd4deb845e08c43454de980b2086c3734de78932101c2d184269bcb168c2124de3821636aa6efc52b239d377604584970f81376e17881cd23a937660ec81909baf1a5c36b4dd383a6036a6e8c1011b9b075406d4dc9896210f2161c2c31aa9371e02580809b8b15ac841458d8b1a370e84086b48b1715ac2c54dc18c9636fe37f88269b7b358483a4dbb8ad215c461c4d3b9a7610826dcc5fb035136de29184669037206c03845c38b8609ea6d1c0411b4536d691080969b6718342c74db181220c0406d4daf823241ea6d6c6eb0e1136ae02b913c9b4f15ec6d2c6ab0d150876171821d05660a9a6d1c2b90136466418f4d9d8c8e0c8a6cdc1d7022a057a6ccc4f11b0312bc21e4d67895236621e6c1d906020f326aec6730da9354686887a0935f0a8430b8fe293570f0c88349a985f60f5a4cdc5690b0d26362d3879b0fd525ee19983fc92cb09341b8492b8dc21b4245ec6170dad224e44988bd1ace25ea45ecd81135e22f4361899b0da22634370892b1b0226bc043808907720e7c3cc883f23de140c4b2499b9aa22632476c6df089d22f66c089af010e022c04280890d9e0eb41d588bd11da0d341d087950dde1f8c6ae82bf135608d411d899b0bce16444d485670c05366620484389b2f1b7c3684d918f060d8a292c5450a49363e1dc839e8bd317a42c74d8d8d5a13fa6c5c6ad0721362637183410cd1361e1a583bf06f9360e1d186d09b033604449cd831125361608881909b0714d44c64d81826223b46bfd0ed1afb20846bdc77b240135e63c990d1240135de29c852a9aeb185c3004d738dc60d041fe4d7186020f4a6b7c6e30da135b62bc8577006d35ae33a86b69acf14c44c64d65811602243004d638d6e358690583de9abb021404483a7075a24ac45e82bd862a0af26acc6ef0f291dbe3b782be9aaf0d341d04d5584460aa26a9c08b011235226a8c08b010a022429a88930c22183445e89a9133615ac30188050ede0afc11d813111d9353e3598d4d904620026a5c33307e935262b586028f770c048f4400d80b21eec8e6913923aa00340c34d47811612643e04d45811a03d406d4d438d9e12020e4c1c90386350a0e4c1c91e02072c7a941c9839207140e68f029a87071c0e28f269a8333ec3da4d3f8846052403845a183aa040c2d04d3d807e11142118d3b829201ba69cc4a70c7915362a685289a6f075c08a81909033184424347ab818e031431f476582320642392c111039e069c0c845bf81ca010c04d41a9856608743af40b181623f5205ec70700e102c605880bd03521c9407380df1ed600440b080b91dc90a7e0e9821483533d243b287251f6e0bac02c8089016205843d58819035216fc08781dd02ae05648138f6b06e613e40e0829e835307840d44d3583c21562666c0ab036d309e28b85508353004425281a88f5720643d581dd0b7d1eae17580590112058461385bf021e05648138f6b204a138c0e084910ac205cc3d5851b0a95309e0b092450b7f3dac0b18f1c8b7300cc08982170b7216fc3454a798a2e156a3b2cf49017a29e43b2881894f30fa440c49b38afe1a2a167d0f5059e0fba4bcc0d504291d8617d8346841b102c34540b9a1ea06bc16783ef042102de1d5837081633f5405c872501be3b9405c872501ce037405e80b11ed60fa40e981af02f20832058c0b90e4a039c7db80b11ed6087c87a82b1054e1d8437a833d06e61c7c05b900487df0fc41f786d09187128c21c4871889a10f23b2c1d3243502e605c8fd48b6713e40ad43b58d021b020f1c35306e1068622a808081733edc05e8725076a3d240d081bb03720bec05c81e31d7a00ec036870722ca49ec19e41e3817206840dc82fb05d60fa40f140b98342455407b808d038e06ec05c81b905f60bac3b28f8300be230c0a285b3095e3e147c08f7b0b46111c3fe89b2906706740fe41a1834221c4419489589221f02419c8950e1233ec7728f6b007620ca438c1a105f60bac1f481d303c721c438388948343455417581e30e0e087c8e582a705621c343a59165067a0dcc7b580f7009a02b40cd81a09187017c0ee80da83c7078c036803f1f360a2c82848358076112440d806e9067067404c481987324012392c0bd0e4a3a1a3b2c1bb03863c1a392c28f2051199619991c48297017c0a5465f8cca197c368461d81be00ec03645b385f607842d9444f8c121b421c5c1e102890cae2008420817b02f47f942d382b200cc21b40bd817a3f520bbc38b07061a2a0a2c309213102f67a48fb7043e0b9405e82b5054e1d9438d80e302ee067404e40bd9e923b940bb81bb01da02247db82e500b2051416987591d0e02f40b081631e3a0774087815702b248f41b984f9204e0a7e19e8833203502f60dd832b01da3c740ee810f017a031407c902510320a7c0b7844702b2) (ReplayFast.packedGroup 6 0x379285cc68f0da9212e43586b910421dec29a88450262480442550b78a4e155a858c61101561222845c56302d140ae1dc90fc9f53101c2334de38386378a7d3c0d3019e017436185570eb93c263bd8362927b15a42c2491b8886111c02e8e82903b0bcc1728e8f0caa39fa00ac0cf018201747d4891b002a20742888215127a111c755c4431d0524f62888f83127937968568e84903b005440e85f70a22215240ec91b00c2017c0b0881d21160e341d8850d123e1f5c4688d3f8efa480240ec0150bee033c48d80c102c208547d4806300c2017c02e805310821f5c4838f691eae39a4782848f06f203ac09e81411eca20747b982f323b2379200ac5030029213e02e8e8c802b213c75580151a7e05042868fa7120d34fe75590b0802b3aac067891b0182213c0b082152056034c067805f0ab23c22003c015000e34fa858c50d126d40ae28687d69d57033c7d480d30ab23aaa48dc91b0dc23ea4288850d10aa24f4815505f8c0e163a7c2c3a506760ff249ec5f70be6424442a491b80be417c35e806112360e4c1a4838d07623ea406980cf0a0614342ac8f85128224dc8f788370f220e740bf852b0a6224f27c2ce4100ba111c745491b9f52246c7c28447089242be031900e9f0b246c008850d0a06417c3708907126e05042f68945215e0e9c36890b111a2017c7c286111e1608ec45550b1826242be4a08161019e030402f820f10fa07cc782491b8a1a140c48d8907215e24da48dc50320be3ea4031805d216212f485b90af1236176c48a841b1d0942de2f9896aa16324344ac90af80be01740a08e5e827304f409c9156a15b111c224900ea13b1c1c8ac8420a0bf426c286905ea1371a9c712505f8dc240ac84d4eab80c60174755905ea0573ea402e86c120563904755c4471d55426e483909b2139429630786d0a13b017c712902b1e41426e0a0893721331a94712509190ba12f4433508b8d4e3dea532c34b14c934f62008d3ca10b36444cd5067a3360c7a815c0d3019e1a942ac4ff38d2e3f8e30d90be9f53034c0678fa900ba1d742868fe302c2034c060805f205a136481586df0da2419c7f98f2120db058c7b75067819e0304826c215074e083a815c0d30182182426c5005819e030410a820f074e034c32d84d89fe701747454fe381a60344067884f1fc616647f985f10a0e1164289864110ce156430d90669fe7140c06980cf00c215647dd884f1fc6033c069855900c640b43dc901f0b4640d27f1c84f01a6033c060851110ca176c2f084d90a0615648164fd589b240b2427c511109d3906031901e909f034c06880cf1f4e213c7ea8e250d4a15641eb8e409fab213c06980d1019e21441ea83bf20123ea628185589f4f0344067806100be0e343538e2507a53e961df90e71f370f747c8c7a5107d3e1600c80270c1a184412d47d7928221540fd891e8f171f5c3c54f8380c6017c02e8f1b1d0a3e060b18f689ef7018402f8353072538e603180610aea17323dcc0d3018238e2004c70d0f72111c210800900dd0036172800c8ffb1ff40c341c5838607148704f6b89f205d40ac4f5384363ca61798186887f130c21f87cc808f011c07980809e3b1234783c46708261eb43e24f03a14210e2780c4b108713be618292be9db7031c06286429d870ba407191d48cdf1034345416b82d60562335c66b0d9619ba3f7c1ab1b091f4e238854c8c67168c04585fb043e201c0c387ef0eb60c5c3e986329d8307ec6b0cd610d713af60d68d848a5f05fc231852e9d4f118c2fe4e9f80be056401580da9d37208483f85849cc71ab43454e5d8ad61612728c5291ace13fa6b5cd6b0fbe161c339867922e935ae3bf88271ad60d9a6d8c1d31b61393e2fe91370da9393671183090c75175e2ba85d69c9718542b885fc9c930eb430880ab05b5391e1df83de9c8b0fd4186864a9c7740647478445204538be73a8fb3088a3ed23f4c7e9102138ae3518e258dc21b02703c56b0b0e36466c887f292af255c290495d811a0244307825905b9255e0468091066622ce12682d491033f6c77582b51ff119763ea84ec8a43148432e89991be614c44c245d78bae163a42cc2b91d9d1976712865d10b20e9c06680c9011a02440478df30a0606dc45985531dd23d347ec8399056a40241f48ff690b319747128df30a06220406680c9011e255c2a98e3a8cbb024c04785390a5e389432e8e451c0e1b847178093011e02440588523019202fc04785030a2225744408e2b10b1391606480bf0122023c70385030a2222cc4ae888110b2083c150818503e63cc2703c50312ad19761d386e11c4a391c3608e070da2391406580c90cba0f5c1fa4e478d4a255c29e895c9c8b033405f8093011a17dc721c4d9090538be065802d04f638bc71fc6a30d8138962718e25019a032c0648df30aa60f5c71f8e418786402271fc5450a7e25d271ec1411e4138ee0c28f4c9c73194c26c4e2f819600b42f1827a92171b8445bc5f70d81226629989748a4322dc4858e2f0a4214cc4858df312e914866f9888301260244047889905423ce42908fd49c6f41e436b4e358bbe09ea717c9110d2a04c487d88e4921714d44858df31c5e38c629888829c5f37cc09885311c2a2372716c3410ce122ee12a8590916f37cc45b8531117538ae10781f31e6538a62c38e278fbe1dfa701c3a5011a))) (q (ReplayFast.packedGroup 6 0x83a7b1cff51ec615847fb4cbd8c2e189465e519f82823c928cec6170c4a345a8cdc6171bb51ee63dc83e2a333151466a519795762ad431283d0a32735441f1418181e206028c7c4cd095a42ba6abcd5721b647b28c6c41b0b4918162b886250c09462e30b9004a31312dc244518786660b7a8c2d1071981460e2ec8590a303185c1e8517f89a612228bdc7e310761b5a8bbc61b1bad45be0e780daa2db0cec857516b8c3640128b4c3b92375459e00688d0a2bb353487f515784a2165a8aac68f2105454e0f98a24a293003443e5127897a193a7c2c5e50b953c760fd89c49df3116422685ca9d870cd416f4e118c2e384a705c3c3222e485436b4ddb8c4a2f9a6dac3030c7d10fe075843e93571a6c4d54da98d2e449a004c0eb001136862018f1c9b3f38447054d9d810a3b0a6cac0f11b39364e02c8dda8b7312c42dc4633896e18ca0a2c08d0289230602091ae9097039404c483583aa1562292c4db0a491fe630488c08fe3039441a475781de1fe23a3c48d1b6918ee0ed863a8e67076c6d545c38dc63e120b5c1d102d5156e0ee8ef888970c1c2e14323877e439a057c0df0fe100a604386c30116368485a8d9f011236549158d93235a36a4342867f2291009e36181970066065406b91cf03b201ca012c02701a20abc01280cf221a462402f805d0e661cb408580630eae00a436180d3239e1d6424a884b00c21d1c17283230eba156c27181c300e6112c8c180af07ad25761d4895c8edf0214044889710de1dbc44651518bbe17d421c40078b46001a8a7c5f508c1453604380891aad45262d185d11125451618683f891ef08ec15f476f9aa608ec3b7880491a7238c8a288d30c1223dc25e860d11ce23cc6a987ff101e451e30b8648a28b143447e860d0a02239c47988d91aa61a4c6a75143901e192a8a0c6ab072644fe34485cca27b193c6df86b8a27703a400347fd83ca1592003c0070ff944e6259913583c2155a814d029206e17ec7ed4633888e18ca883c61b0c2e32ea036c03b00d9051602e80f30289440e10d82f104c5438e0ed8d84a1ab039424980baa16f15f401b50058d1e4012857c6e30cd936d620184668f8716c4780445d81fe1174040422984521f0a036c0df1b6a01b231dc4ab216d0886110827a8c7318e406c863aa09f186c36b88390f121fb41bd86790b4d26362b4899b0c36263274dc6910ad23a6c35a4f298b463ca2813c1bf2209401688186d49d971bf435c4dab8a4e064a427c08501163b2a40ed035204e17ec7ec47bd839613a40a347b9a4161ae2394c31507c518ce827844920b506ce0d986d0884f06f439042c98c121642007c6110159003606980c10882213c26c800f001a018c030805f00ba014c29d8e851cea397c741849b1d1a072c27484010f72198c40e8e3b1cfe168c21387bd0e52396c23d865b1d0e435431982c91cf1213e007806300ba213c7424729810a0b94071872892ab1b2c24443238a72034c067806300be017401480250cfe1b0c3999293221a13fc274831d12a900466df8648801f018c030800f1f6a42bc191800f0022110403191071ed205e4802432381a642bc060844109b219146d5803f001e0034031805303ca039c0e091071f061ee4331806d20460c8c383849f05e6210c3e050af9b5611240078063203936ae00790ae9a8f15d42c7400f801e111c222816100221104031805f21c6441c78c90051a8d003e2238445001a126c22080d30182018c030805d00a644d40e584e921c6441c7d984d90f72198c71d8fef0b4603a40078daaa26b017c78c512f8436098a896c2a120dd449e30d85a4a24b186c1df8dd69b5703a417287c11b561c1c002806ca1ab030400c90d49097017442587549f4f44ec86c491ba4ca1d42425c0d300c20174014929300ce1d623f2cf6d088e3da2006c00d00be1f94425898b0836256448d8447088a141442e8fa72229246e02e8e8d001a212c4c587e50882018402e8e750b463a3c3dc884f9d563a22425c7e5109e212c22080d301820174741844322363a22427c84f1097018c88384470882034c06080630bbe136487147e59096003400a89950882034c060806300c2017c48d81790a0a04ac85690e3220e3ed478d8f6912b2238426c86630d263fc435987e50e79246e42e8063215a3e9c7c1484b80c6017474247e590421cd63bd90d88b9f1acc33e881e801b212c031805d1d0a173c00a891b10961cd422080d30182018402f805d1d1239d472f84d9037a145474684e30f72198c7418e8f1cfe100424e85a301da003421345cf9236212c22080d30182018402e81611d1239d426c8e8d0f72173c74747358aca1f9439a81691046017435c886b02f239a288fc5750b21173e2d185df0b9d151e0438546a23b119c39d8752a237177c26c45cf90ca049429a88908b97173c34085ca9097246c42581791f4f11047d3806321c64014883484b80be212c7c18445222b3c646a3c1631ecd212e00a8d470a0a212a6a3c0631a8e441e80b84452041351e02e80630882246c87187b91c76034c06084d90cc6191406783230ab24052191c06300c2017c0298445007e3ed478d8f691fe20bcc07381bd00da1c1c384870f1a8e33ec3bb901b064611ec0fa80991dc5438e80e90e1888a404a007c00d001e109a86ac1b50159431632d865f0531246e031805d1236) (q (ReplayFast.packedGroup 6 0x1a2a9cfc0c701ae08529cec35b071d4e6e8f683b921b54e6686e86d4a72f0ee48bb539580be033c1e9838ca72702840db53919c1a203a9c7c4d909114e3630b90bea7170ec445e528584764a129c4c3bf07a14e1e23c86d0a70b2ff4514814118c53c2611d8f088c070a7430153838d2e339a301c4630c054e0606280c307a94dfe11a8290a6fb09b41c9537b8ad617f29bcc2991b8e0a4a26dc54509b545168c09323076245129bbc6ab0b9143269ae837089b7136c864518d8c2a4632263d20f098d4dd65c0823b17dd4dc634d83bf26e14dce34c84ed0da94dc630b936f862a3e6a9b6ccfb01394dae7c886d69b231cec3e547058a721c122c5c23b1b22162a9b4c33f01b54d9e371833107f94d96354868b216f15ec85b47158c121c52988c57d26214d8e9588036907b1a640a0832309db20f4276536185ce03c48944e2d8c12134471652698dc649a2411d1ef104620e232ec65d103d4d7e18a90710ac60f8a9aec24504a600da9adc6ab04ea15ec21585cca6b308d4859535786120c142e5535589a24d4e3048488a6a315ec944534fa41e130a9a6c7a70e25420684086b88b9f1a542e75081a10238229a5c7ff08c635229a4c6a30bb6389271bce37101949961df861724c94d1e1df8c20a65b08ec99653458be638926aecd5d0bfd4d0e18a930ca68301146d0533f8a7a14fc66740b5897a02d20ccc53d03314cf619190dd23b54a5611d9294947714f429f8a3aa2f745ec99dc56b0bfd4ce62988bcca66f08ec70340b5816a193a99ac31520e24cce99383dca6634394997cd5106c9476626591d8a65b0d2c842532b841a085a994c0c70ab14c9e37f87a2a64b07ec4f2511188c64442991c6171b814c862318480a63f14fc8d1531d8c2e470a98dc697192d4c6618a864aa62f17b471253158d960ff2989d2df1b7e43fa2f4c6070bd14c4613785cca483181c920530f8c0e165a986c1fb07c54c2e2f5930984ae165a983c60d0042029c90f53058ae218942ff504f8d36413a981c4ab0ab137de0468093017e03346fb5301801a215297fc10322014bf60ac838ca5f715e41238594a5f315c430a85fea5ef14fc29e8bb89bdf02fc06482151bdd154e0638552a5eb12f4838521fa43e121a979c0f909b14bc612b8592a5df1a4c34a8c14a5db103c01b52eb88e600da923c607248d4ba630b90b8a5cf07940704fe38d1e3f8a972c6ab04ea15d42ec85c8a5c719ec1b252e18c0e365a8e9c6ab23a547861a591e09f373e6c36b4dc19b8243b296fc61b0c914b762e685c9096210da96dc60d0bad004600890eca5af09fc2e552d58c1a351a969c5e30d814b462f18e2aa59f471423052cd883636a2965c4bd0d2e186c29f90bea59308ec6b551d7a3ae0da2784d0ed2106208433c8f08a58f013405652c582ae13fa570d2c50a6a2b82962ccf30a662baa961cbcd258314c45eb52bf8a6a2f5a95ec53515492c0629a8b00a57708ec5af520b8a7a482a95cc3bf23dd4ade29a8b42a35b07c48d652738a7e49ca95ac1250a294ace61583bf18e14ac6355857d0d154abe67f85311a254ab602692ab81ee02b2954c5450a7a336a952d2a519ee14cc57752a58a6214d457252a1814e122294fd29f151614cc5e3529f8a622a2629a8a88a53b30b42988c22a5372ccc2988b30955f2abc2988ab0a52f15146695295a1a20d9a948c7ed0b494a3e63d928d8a6a2aea945c579048e16422e9c6070aea174c2c752898d521a2a943c6ab04ea0e5a942ce2906d14a0e5ed92818a6a2a5293fca830a6a2e7293ec4ad0cd549ee1ef8f9121cd49e61df907523f2207c2af907921cd49de2f98341052544de3129259226e375a716c6e31c5945b6305916c8dfb1bf435a4a65877e29926e1cdc31cb945768ae9258a4e7496489b92748be317c49394ae18a622b8293ac6250d2e1b522e7c34b0b9d41ce8689072a4e70d0433552718a7e1b52937c6a7071d1e6e3cd881ea4db15a43489082a4d70d2c34f867ca4d30d041fa4e279c4e0da2933c5eb0ce149967cd91c2a4c71aac1c95261847643de87b9074a1df1b7c87750af868242ba92fc1f503e227f292ec4d10bba199a877c6a721dd496e11d91daa4b315c431285fca4af0034483525586960d82929c49f12fd494619b82d6a49f0c3416b524b8c4a2e828d6c3bf23594926206857ea48f17ac2c752418aea174c2c84825904a20fa91dc25105ad48de0068940a1ef0d2c87b5235861219b2918c4a109b148be0fa81f114a148b635485d0a30f0e948c35229830a2b0a912ce0f0d6d488e08f8036a43f473c2508488a42f0cdc3355153a2a62aca909c0d707a948360fa89d6a41714fc664520983e247e2903c8230f2548161d2892aa3ff044409a51fb801a254248fc00d123d47e61df8dbca3ef0b1c1628290a3d7143c09a51e5806200cc15780d9239d392e06a80d71c95478e18091dd83b20f4a8edc34b06cd476626980daa3a709d41c751d1a4521ada8e4c7db1019470e34d83bf0dad46fe20691cea1b7436c57d51bd877243b486b8afaa37312b41818e4a846308c411185909c970abc01a91ce9a9f1a446a78e4aa36f186c1e851b383ae04540c951b1877e2e428d7c10309b146b63be90d8a35712b431f482390461ae28d4c66f239d469e2f691569a8f17546a351a58ffe203c32451a38d2e186c36a51a182fa) (ReplayFast.packedGroup 6 0x34c06780c100c6018402e821510a20034836913b0d5a248c2ac8e6ca27741b42cf9105001a03040678215227650dc28087d6a86f13cc7b7513b92460efc484506d8b3e214406080cf042a034c02f805d09c63d6e2ac8f2f9e4241b47454e6da20a401417a81fb1eb63df473691d1093a50cc89d48518b3e2144788c3b9220939060fd8f6e902b127410d8814926f003449b487d8a6a21f24a8d1eb0a2924963c888eb869a0e722cfc59f12a21a3487d487f8a6a21fa463c53f06e921d629a88748cbb157432440bd898202f22cfc375124a235c06980cf0ab214fc7208375124a235c29f80d3019e15644a8865d06ea235c29f806100be034c06785590b3e3c4232ec68d286623ac35588c70cba139c79754358c264012797c05f1e5e17948b354338b46401232ed10506f2197483b53db80be0de479046f181ce07f4378806ea46f05fc88b5053888a414a4cac00d1329215e29f885692a324941ba800d12a200546dfc50d132b14fc49b4951801a2544492896f06ea034c06880cf00be262c4de8559130e3c84287886b0282247435589ad0c82186c81a498b80c201741a085f50531261e29f896e92b314fc4844925924a1a944a0c50123f524963568925001a1a342808fa7120d24962809166921b1b8c22748e18a7244121bac00d12820dd4280895890bb192c2c4cdbf0d690dd61ba898b10ba24340318061001a25042f285888b3f018c0308fb509d23eea1bac37511c2167c48648e191c248dc4ca869300c2017c02e8299071a0c341d889870dfa24928a0c06100be264634486810725261e030805f071a0ec402e88e1053248dc4ca8341236e2642470c85d121a48dc4ca8693001a1ad44a088210bde41fc4c3899b046a4f6c8a088e0a8630d3433e53db81a2033c030805f06a60e3485983d2a28348dc4ca86b5104215a4786c81f1d0b1dec6f4c34d25c619f242ec3750b3f05042cf885c908739d42d18e848b3f003428789408b13017c8a04375801a25042879237132a50c49ed9435131650cc2d1858906ea0f422c4d435131650cc20e94310b3e4f6c12f923710ba265434986b310521c04410877b20fe1d0426f81670b12039c0b24589801a2504421805f00a602f46d6803f06ce162447089870bde095478640bd807a37a405e5435a7b648dc4ca800d1282018c03085e50b96184c70953db801a250402f93db13161794791543380c6017c78d53db921a48dc4ca943100c6018402f8f1b071a168c9ed543180c2017c7874dad9b5a01c291bc50d246d00162748004a1770d4485d542fa67608d414e82d6a85b182c371833b0cd150ae35593fb0d120e5aa14c6ab1ef5509e18683f4a81337ac157498d8d2e26326cac2e91b294d6e2ef9408a38302ac40c51a7874635ca851c5e526b538b62fa8e2c9bcf183c8d34d3b8c1a16520a2c1e10289230607188c082d7043c0b5413980ae04e20e2c1bb03891bb615186ec9017021c40542698b46379c8e08268902b168c40a8f288013112401f806e800b058c004844721461fd400980051a75378e0438de2a327464c9005425866e093414d433986720ca406d5423809202024b2c3a912c950861d4907ca83f0ea4368541d86624d9c367866ca837040c8855419875a41f21f0c31507c14cbe17e8dd0a5e34cbc9e248bb8aea22ea71cc6ab1c7215d49ad92f12769505e29e90e6a82b035406b863ea18f04c486353f987723e6a863d30b0c0e17ac94590c7280a165c2c782350d121a0408f9413006e017c06780d107a60e449fc5413811a024c24348c39ace230c24054118d9a19c2a07c153072550362988cb0829b05341c9540b869a0ee43be5409865e18dc33550c78bd6181c37190c70b1d501e355827525b950162bb858ea617181c98554038d121a041c85401a2c61c229c1c68f27054ffe2e0868aa7fb07841e9454d8a5214b42a681db01b54fee35585cca7f3459c8fd800d21ee241a9fbc1251bdd4fd61bc8f24846308c41574979818a25e29f9c1cf20f54aa61ad907a99a34aa46688cf6a1ab010c86a53f19db619b27e4c6250ae2381208ec3ab036e04747e453ef86a6369a15dc2a105754fb67d08eeb056e3f6a059c75501661cba9f5c2b315f53f26047803690b33f2442c8f8aa7d33b6c33553e78d9a19a293ec4cd24f94f8e36193e2a7cb0ee41ce53e3a76a398a9f0c4a50ab14f7e0c7852aa7bb0bdc15552118da248440db53db87620f429ecc1d702b102ce89980b3056a1d42425c04310954f5e11182aca7ab075c08a8156a7a7076483d53d1a78e0c248ca53cf86760b7a9e6c301055d4f2e9dd8b16923744cc48d53c9a52601ca7e8c393071e07740ac4e799fa239e42228fd28efb1df41b145538186154a9c1c69927054c0e981852ca78f0c243214d878d36361a9e2c3b907bd4f0e2398480902f205c1c647e58fca39a2780c8c31e0219aa9e0c18d0a554efe150939aa77b1aac9da868aa7630ee49d853bb85422fb29dcc11d006d4ede1aa8357006d4ed61ac93b4a72b01840689394a76b0d6c01b53b38c8619aa36dc6d50db61a5c1dc8c888e7b3eec7458ff71e421cf47b753b187863002668c53f19a14ebe0c7852ca75b0ee436c9215073d492e9258ba2829f1ab40a753ab8156121251dca3b148e151451e53a9831a14b29d3c1551b194e963c48838a7471a9c9ce53a18226)))) (q (q (ReplayFast.packedGroup 6 0x2bbc34786cf0d9643b440f90791e1229dc19983f527162baa784caef21da20843c8868f1e122a2c36e8a9f0786445c882817f0a3614e492a44e5956208d43068ae709ca2ba49688aef0d1e420c2b58aea89cb1b3c36586970ad23914576834115d6189493683f515de0ec49b085f321de2a2c7128a9f0d4a0d2c2728ace9c8b186c4cd87bf20fe0ec44078e44a6c34b443678341234e49a42f981d302f242a410793c7020619aa93bc3b1284d3bd68228ffd1dea1edc15a8fe6a4ab14ac56d5233853a2bea443c491039a4d82103c207110b0f2c07047f38fc220ea36ec3a303c516a630d85690d2e1f7c3f086ff0b0a36a42d3864908860974560858d8bee0a4a188cab10dba2084413881f20fe1dec3f086ff20f20c4496886e115d21a5c2c68ae70ad21fcc2d48aed0c3645dc4cd864b07620c341fa83a5288d16a69688ae90dc20d042f992770ce219a4712825d2876184c35285a91582106c56747f38dba20843bd858d15ce4b44574907f046a266a2c6c5ed2136389454f86830d02443c2c89255151515be37183410bd619a2188c31115ce2ac457786dd10421dec2b783d10b1a3834a1e458d846a0954a20456f95620c4457383c3153e15bc5458d7f15dd15be1d1831784aa078a188cab115de1a3c36e881f20f2209c37f882120fe221c44287f315da50cc53b8f0915160e8ca21864921721b5c3258491039a0ec41868311062e03849198cfb1c262a7c0f1823521ea161c4cd858d0ade2ba4403884b04ea3b1aa21c7f3287b2bb430b8aeaa8672ac43f98aed0dba209c1d2833315d6185c9535291839a0f1c9bf47f38dba20843bd87f314ee4a445459433287308d48f6543395de1fcc53b83a506820dd48c382d7014a0e9437185c307ea0ec46d883d1099a184c8b65291874a0d04371824d234e11b41fa81e303a60c041eb47f38dba208483f87f315de177c57486e30d1e3c244cd8a8b046a42cc3438d828fe70d043718aef0d1e1b7440f90790cd2184c36b83b107f629dc784944287f70d0437183fa8dbb4a4453b86dd0fe650e471286830d0242cc2c88a8b15ce08ec7d047f3a8662bb48768aef25a217b42fb8ae915ce2b042b4861b0fe60c34147864b101e204483f87ed0b0a36a420b8445088638ec74484a721251fcea198aed21da2bbc9688ae90c3617b457385690dc24a4453b86dd288a192ca23943d0b0e0e8c3f98a8b0f0647b2a23ca7704760ae41598a8b074642cc1fa83fd06aa43d43db8ecea88b203c406907f20f2266c8bb823b0762510e54583a307e950cea1985f3287150ce36e8341252250caa1dc45b053550ce53b90ed15de50cc14d91c527d938361a086e3248217ac3388669094e190c18382928dbb50ec7068aed28720d043718ae9046a17cc8778e250cd22a7c34086a50c262b3c36e858f15cd1b7634b8569287a0e8c545834d078613968f6877920f21e1433e86dd09ca0df2706d43b15d208d430d90ed15de1b847068ae713361efc3f9907f07621e0c407864b061a0fd41d19441a3da2a2a706c23504aa2a2c2f6909b1c1a2a7c41b943f878645daa1dd2d128714a461d2833328762b9c9488235287250f6444837525a21b8457483f507fa0ec40e987bf15da17cc33886690612506a3dfd1770f7e266a948d43b15ce0ccc1d282df05ae43b457792d10dc22ba41fa83fd0d2e15a41d880f503a6083c2858acf286617cc2fb8aed158245dc30d841b252220e2a19d2d1286550ee19983a504a20b5ca1b9439a1da2bbaa1bd2d10bda50ce84d942f8eda0a4a9edc20901c14dfe078849122514a9e2b587df0fc650bc2c351fd874a0cec37183f8a34b46d41ce513ba34a17f26fec69b1bfa439a836c0f1254d39b602a91fc9b7f30142988c06936f12542038420930f0fb41f386d0924b24943cf4941861a4dfa48ac0e900e1235e34990fa8b3f235c48a859e9263018c0308f84922b0dd483b881f20f2034c067855912620dd406980cf0ab241dc40f9079001a018c030805f0a7e47bc802901f1f760ec43099433071a24547c289069263018429f893123dd235e2cf8d7f11ad167e2cf896f11f700546df83748b3f0dd42cf8dbf130d167e4a0859f06ea018c030805f002a23ec34c8e6d123a48043bc907923de1b541d88613072e1a242e889ad24ea26da736c8fb069639060a083c3132b1a646fe91ee928325047368375002a144c4ca494186ea21ac42b801492634f6c7dd48c78a6a0dd2428cf912789167e42888c7002a47ec287859f10a2231c4a080d309c6033c2ac801512620dd4060886b042a39024a0c851118e00544a048c790a20dd446389410d4a36fe0068dbe928325044b74e6d8a1e47ea498c37512620054352906c90a3167c736891f10a2248e280892290a3231c428506d8a7e248a736c37510a2157c34686b7125b20ac494c7a5278921462cf868d01a6033c35b881f20f239b427188510d561564836892924ea24b2836c3730d1a1adc41587a500c2017c02e906d07be0f740f2830d0e7941b6030805f07620e32428c00d10a241b42878906a0db41b434686b7103e41e4191426184c2169a836c8510b3e143c48f4e6d90a2167c736906d2276142448f513b9cda167c428906d0d1a1adc40f9079001a0c8c2848906a0db1a3435b881f20f2248c19189089cdb167c3568f11124521461ba859f0d1a) (q (ReplayFast.packedGroup 6 0x1452898c1d72261548ea9092690bf15486370909b24de547e14283f4aa3b2d0c2988b4092ff021417182b512fd13962b484e4aa37041484b551982fe0e642968463226d19e630a864886c319e42b383611a7545ce8b983d2aa2f183c2ca550d8d521a34341950d2a2e43b4410877b23da04c45dd5517846a02dc87d8bbaaa1b543435483c32a26545ca8c91050a8a048c46b8bc6aa330f0c51d9104aa2f5434a88d0ed10421e44a8842a781da25fa0b6d481222e0a9c0b6818aaa2b118c8e0551387860d440a08dfaaa23445c1e1817f1aee4412a87c2a129015436355868d026243ec5c5550b895620d2a84c6cb2a0f1204a82c4872a0303e405653ab8c224eaaa70c6890d020e3a8c1c60f04a2460aa6fc491039a1f026e9c3091ba535be1d38d6ea99b03b4a804fcd878653327c9c3a707f1068602481a09f1b3e347e682b71f253e3615c82b51f1922560778894800b039c00251cb8b321092387c7cd09850ede01f844929c108760448055007a0acc03887070e1e472c3bb821d29be0c6c1db86190f81537e17194deaa07111ca70550185d24752a0ec6e3283953fe06e8070a9eb16c431e510b8206194c25394f49bbb07046ee45c5820a442a169c4f905a516f62de85c50d154ffe2dd93fe8e57070439554fd807e10fa958c3592561442e17e910aa9f7008404054f988860caa32cc65909b153de2748424a9eb116426c54f383ba057aa78c20d087153be27888348303191c0c054ed822e1a2a395c4910e550c7e323831ea9d7017407e80daa9d306fc17387c0a9cf022417691d4a9cb129c2ac54e383be0562a70c0eb00e1537e159831e8ebf191c3af45af9af223aa2d5c5af0b550d0e1a1867101fe0a6aa6ec60b066e52daa6dc3b9190553661dc83c317f151de1dc9476a9af13dc34554d587720f0c58c475f81e21d7aa69c221053553464f2853113cd44569da8d8a9d07445474154cf80261082a66c3b91411532e5c58b21047630b2a64c0ff2845531e9cc8368a63748045d650d78d324c6a837c1fb1cb13a7622384431d3937fe13a82989177183445d48998c1a504a444d07521ae41ba08ec08d012237fa011c023011a00bc00d802d1be62264a63811d1111531e46e853111c9226629a8898a98b0234047945e911f25dc299888ea8db51b4191525d8c124972a61c6cd1bdd4bc619b8668829300ec0a49474a27f1a0c34485c69ce73d940b18f169cb30d349784e0d8c0e383272bc6890b25164630685909cab395c7398e5505663962739c2b5056e39ca718c683227d222671888889b071b8c6c154c1819603241e94e779c5a45e2738c6ab1ce1352e1d28d4a9ce309d42e68689071d395e72b8e71057239daa5fc5f7291d52f601a803306b952ee13a83370bbe0a4a6cbc60b1b2d5146019852d28a214a2557caaf0a6a14cc63454b988e62062125c579049634eaa5bc3a9049a0b5a9b5c3b926d64f12492c3b9124a4f12a5ad221015d52ce07d8dc6a963266c2d3823504ba0a42a57ce030a411fe633c836289c317d419b87f8802f138400b54ad85ca061aa55c48f098552a613d8290801303ac00454a7940e08ec52f54a5877e37f2197c32f04e20a62a51c63728350e861a682a1074152867de8f2306f2402a927c3b320de0f7414e924ea93f0c34953549d89e21dc2a4dd3a1006d526629690e30a51525e2ec94958aea36caa49c60f04b2447aa48c0fb041d4cbe259932ea91f1a9c360548d807639b2730c0551cc139ae0748e6aa9172c4c1508be49cd703b40788e6a9cc3015c02d8e60a9131584100417380aa03a41718172a90f1b3c0db54858d861b42a41c53d217113b634c84ed0db152061e18351073541b6249906ca8ff1d4c67d88c0a8fb18342cb547b822214aaa3cc473081d3d0604480871e813c2635493111e1200daa3bc3c317f5001e24e8006a8eb037c038547386060abaa38c4a3087943a683783b321d151be13a8292a8db3e4472345898b12193aa35c9a5118a08ec47f546987460ff2a33c3090c7d51960188134a8c7042c0a35461a74204d2a2fc3a7036d51766f582a8a8b70ad4171831a8e5b009c3965459807601baa2bc4630a5151561a8839ca8a7480458a545183b60642a27c1df02b93ace04480871d653d4e37a8f52a89b3ed41bc9002a8971ec438e54498bee011aa23cae913aa07ec55a544593fa14fc4fc5443958214f455f54418aea17542c853d9822a4f62a1ec15d02b6030c00e8080943f12a42048216939b287c0fd81f51399287e50f81f3155915be303856ea30715d48c1543b80ae01641bf5255808e0a4225fc60b097d150631085410da94686087815aa0cf03a48338070a2c708241d38d72898b123426243b584aa458c1b886cf0d9a0ed42c851638d061a2436086cb0b21450e2e5845105313c262bd84330b991fa634886250da91f763618d968b53152c0c591630fb9139632487e90b090c4655883110d9e139492a8f0915de450c2d48aeca2870d042f98d7324d20a6c0e980fb234116a657486cf0d96186c2d4830d066629dc3068ae715d64e2c8a145a987ea0ec48bb883b0b522b9c2f68e250d02164a784c3110c1a3c22a19c3d124ee3702784cab106221394573860915da1ac4784525586221824558831109ca4952a13d27711794e2e3ff936185424cea92acaed25a23c243068ae69e13) (ReplayFast.packedGroup 6 0x55523d4cbd70a622f3429a8a910f5214e40d3852a8f531ea45eb8535152214c45e6812f0d8623c447a868f1fc613ac5f2852927be42dc23993bd13562e423d4cbd70a6a2a442988bcd0aba12f45d9850117821a4c0d384eb0a5516762f08e2a89d73fcc2ce84eb17d647f45eb8a0309c62e8c0fd86e797462f5c42895548cef0e9c371948489d713ac7f9859d09c614545d98bd7097a280c27186770ab212cc25784a520ba2f949688ba3273e07ec7b6467797662f5c25e8645018607540f090971eda2f5c0fd81f317462a443708621874e0fda275c59d1fe6138c10c855088470754a90441787860d444ca421997ae280c271850d17da41dc40f9079082e19dc26f84dd043249ec5f5421997ae41dc29a8a91104241fc802844111de23cc47888f50c42186c5f2812f25b62f7c08f85870b0a011420987a922b21b9c21182192a7600dc8518b90882f2f5c2868bed20ee14d4548881f0faa41e480286c309c623c447a90cb09d62e4420b955523fa2fac30d8be5256204bc08f90b7217d16762ce850f176516766f88beb02c23fcc5eb88ef11e616742888bec8b3b12f44119077200a20a431086230a6a1f9c89e856501da409c2ce52eb875a365a93dd1fd2aa937c67f98bd7257e2a442888bed10460ec41dc8ba30dc60e9c6f84ff397823fcc2828a02a11707d4a364ff39fe6422c8fec6e317ae14d48fe83a7152147f65eb8531179a46c63049484a117422c7f98bd7174607ec8fe91b117d947f60fd958923f946c68778b91236249ea8fec1fb21da401441486130fce19ac25b8564a1173fcc5e085df211617cc5f6508ba11656123fed16d23fa12dc3fe508b97ae2f9487f88290fce1c04410907f220a0ec422086b111e223d42988535179a2a442a787d3218e14145ef8a030ad21614845856503ca07ec1988ba2a1172f5c224908aa17f4bac9764ff397d63fcc5f28bc117ae568c5d984bd217e184c5f58bd7176612f447888f50a6a2a442828a032622178c5f6910521da0ec441388290dfe1f9c3278565061a07940fd80e117454c4609786a90b8e13c49889222ab4714045e04ff397822f5c7f984bd0a022ecaad0c3510e6d3e4634c83b924323e4436c53098bde4c22acfc3c31721567613882750c79566e259863ea6d30cb49b455998aea34eaac1c4432b05565e2f79156ab2b17bca3e559384ea0e32ac8c61b0d2e38daac7c61b1c6d56360ec8194ab17129c6e95589861a4742ac3c3b91ac124b60f8892d20ed50d629c9434ab0b17d45d955838ad2169291dc60f074a0ccc91d4f0d8d2243fc7868820ab0308ec842557f9fba3bb415a8ffaaafb55f469886251a6555f630b861b1a5d39ce7398e80aaf73dcc79281631d1d55e6306957788e6121a32cc4a70cb155d62b886250b4d409e0e09026aae7153c9e055718ad2468c3f98da89c6f38dc32444e58c361392ab7c1010429558ea5e820c873b0e742818b3e873b14441ce8b1b2ac62c241a589e324021de43c2956d87861cda538c25d061a0a4a1ced5632ade55b459686e11612140c5a1834d14e22cfc45688ab074e55c41d883c9079647bc41b85310f222d041ce817f219a14ac29684ab01b555c61fb83f502d60a141c6556daac62c24ab68b43024a29c2ab7c51121362cb4ab18b092adb55b44f14e279c4e266aab6d06f168555ae2f6909aaad33d5c78781631ce9559e1489565860a09ea538c53514e1558e09892b7a56e29c2a99c3b12a6555861a88740a96315a441b883920fe1fb4a5854bf963a2d64a5f8b3ea897010c209944b01311fe611d907f0ef61fe42c34929877243b4882882b0abe24a2aafcd7b106d557629c855f0a5605fc492555b9c362002aacd4e10b9155565e08ba326cf0ee48f7433186621b8c7c9514184560d721c5c30903c25554aae83a722820e2c04784b326ce1eaa976c12f25d94506aac955d2282557c1d886130bca556aaafd2d12ab14506031806103c20c2425983d722824fec9e3555d86124ff2aadc3d123f5556625993c6aaaf06f40ff438b83c20c241c5808f2aab517c1e9442782c6109aaa9ced50afe433c00f8134a5e31b7c97845558bde1552aa8c6e107460fda8bac69122e9553e04a82b510b155361068436aa97178ca4755038c2e4cea6dbc4971b6d4276a81848f2139552605f80c90425551e15092f8a7df17fc700839aa6c70d4c9f79362aa8b0e943059484aa8735b412c9516aa83083421d4bf387722fcaa9fce7f1fea11247f7553d82f65322a9dd0750282207c3ea84eea613163c9848d6caa73476c86e91c2aa6f1b8c305833b0ce1395e88785ef1cad54d602886dcaa670a741cd553183e23582216c42d04ea3e12a97c6b902ca1c0441445c78af610cc2e3414f86a6053aa96d00b1fb60e647a75333a666192a8fac3a9049a078a7c6c3a306a61b748fa83f49dbb1b3c24443e1862a0f84993864a9dab00cc01081349b9b024c2558dcc9d8b3e3476e8ec505663b52a95c6cb0d9e0fd2665cccb0a7e33c2a94d33f19e90c4629885330621549e0e794909c67076c719552383b641eaa90d0a90ab1474e14280e09fa70a8420d8fd2a36746cc8e9808f2a4e0e9c0c6818f2a42548c40b80612a52398c28a5529825e35b2a93d5271a6e362aa93d3d90a2a54963538390a36754948d9838d050a03840e78194aa4b0e9ca9091311b16))) (q (q (ReplayFast.packedGroup 6 0x18ce3198e9d1d45411e0fb91d101d205a230cc619097219227f0d04b208e17ec7f04005a066408424d90211ee240bc79180051d1954ee56d8545159d51d691582d6a2df023c8b752f7a5ee51d45e35521aa423b9c0788ed8aa43038c0728ff49d7f0acc75f520f9ede3ba40ce8f4c891b1274212409b891a130c907809a8993124c32384c8aa2304041f483469ebb3e1c7bf85a31eb953e62f6948ea9ef1ad441087ff10ba0acc2ff475f843e1d7aa79c389052153be0e5937ea9cb467468d4d41845244cc1c745bf9c6635042df482d810e20b20d9c47d0365534e0ec8764a937037c00354838186035c26c54758a8a2eea6a6d0ff1a9a4be27f2d0551fca17ec828546380ba0124a4d418189260602a2dc08905c647526adc10509b126de7968d5b136d20964129176a8b31a0c34485c8a79f02ac308921ea51b14d44fe4191a51a06441d6850325491e3e1d9878f28a14a366bf928c957f14c455f538f95ce14cc677530f958214cc64f52c39bd60b52946c191075a0ea494f5281a3062a3a91ac08d05a9481e1e982fb246946961d2921b271d438e01581349ca3090c12780368b7b0ee41e18a9683230e941d685030752064435685bd1ca224a472883a507520eb428181910d5a16f4a888f118a6a2a5a728c3a507520eb428181910d5a16f47888e5128c53c461d283a9075a140c0c886ad28b616f2728ce512a222a7a728c34d0772480472c8779033e46922dec5bd17b62bbc63d8c35235a51622ded281251a14d4aae8e508323140c1d283ad032216f49474e51952a4b0c55445bd87520eb428185050b7a2f6c577930f14b116f61dc8535152a276c1a69330832316f40c883a5075a0ea46bf8535150516f60c8868f074a0ea487d8b9c8323064429585391e2106461d690e30a020eb469b8e51240e14a427f840900c637cc0c8824f276a16f20c8c3ad1a6e394490394bb240e1b241d68d371ca24ac429484ff081212a40318df328f606429c7cd7105a906461d686cf032200dc06180a9271d16f636485bca40f0eb40bf85030752481c94193cf28b754445c553cf875a0ea41d293cea40f0e941d68503240e35fca2d5463aa222fdaa2dcc7b15de24940f894598a0a2962903c535240e2aa455d955d2585481e29a92070d2a1adc4108791222d481e9038a96a8a30ecca2a53cf8a6a24a4541537383ea4f129b4d0791bad4ce68038fed0c8e4032988c76521a60642987c1f11cb14bc622c8480a40f481c91152c3aabe0c8a2dec5bd07253d56142922b05a91f967b38f691cd23d547b687e50802011484e52c18d9e368c0238488a57f23bc63b8aeb03e2295293dca57145607d44ec5169846a45a2938c5eb04a24c3a933c4f51a6e14aa911c3b911d548363418687281147f608b94f2a3df1a2434186871bd648aca3985c8a36704640cb518f878647ba8bfc3c321cd43ae8c58cf4801f141428784370ee2031c57c800ea197046c0948036801f04a40928483001e120285fc1032b1542e634b95749caf095472b508b8be64bc283bc1e129c941763039266a0b3126ca7b50278d3249c27f9c47328a13ea6071945a82e702240b94f2d892a3ea232cc1050cb13ace30895969c7b1b8caa24e33891e53e22e3c6a90b8d06860bd81a0895f12bca7740b3a2c202ca6f2c0df28b112fe19d84be9b6b00eca3a44ad895a36d25f5c60b17d5368e22d953c9b37021475943b58bda0ed26c8c67f0d0a18e42e684b10d8642d4a3380728db742e436d4bed81c6368a134c2f304d1136e34c84da97d70e949e74be58c12463a04fc09f22fd2f7e648853f193d2f5ea6982989783149c7194bb380a243aa5d1c1c328c51fee24b85610e8e36443fd4b918d961202548c3e507d61b42181c3031aa9280e6f2901c91eb1a0434486852a8123c6097811f216d23be47781f303f62ada477d20d1451178630992e4843323c450185e104322fb45eb90ed103e41e447748f18bc208645f68bd717461ea60fd95868c9f0c3425b864e8dcf182c84445e184322e8c5eb8511140607ec28186e689db0eccad044eb8c1a501482f8579025e488a273c53f211508663d48bc117ae14fc10c8bed220a567c8fe8beb04322fb45eb87a9178214fc802861b17ca1a6496186c309d623c447a8535152214a49ef812f08e642dc9de42198a22280c5eb93390d861ea45e0869917ae14fc27591fd17d623c447a816117be2e4484d84e704324dcc276861b07622f942f08535152214a429591b3025e11cc9da421982c21ea45e0869917ae14fc10c81370f522f0434c8bd70a7e13ac8fe8beb176612f429484711b3640b2273c1610f522f0434c8bd70a7e13ac8fe8beb0a5214ac238847327b2143421b8bb3097a366c79684e720b1366e26c80ff02063cba5efc7a917821a645eb853f09d60dcc2958d9b1c792f360a0952e8f532f5c3d486c326711ea63d4850317da4afc54888f111ea2f7c87688210f224b045e6852927be14ac239817f222e2e4409793b526c91ea62818bed17ca43fc40f90790f513f8e1d3833f04160ff23d4cbe50a062fb495f8a9123fa2fac5eb88f111ea2f7c30d91b729060ec45e687d327821ea49b480e08f53140c3d48bec9be3179c84d44178282105a479c22328e51ea63d488f317d52f7e29c868f09d523ce8fe8ba317ae43b41dc881f1d8241e450188ef8a0a) (ReplayFast.packedGroup 6 0x3c32865c535145d43260a08f228fb71fac3ed933aa17f32bc29a8ac8a123048484850b783e21ca2848c9450d15422e29a8cb0a0a72aac29a8c4ea0972a6429a8c069e172ecc658405fa0423bac819902f1e46017c80b4eaf9d5e3c2c15b8f129f070d3499b4f7ba7a63e4a7adcc4f1e3314c46264f0988de356a327c64f2161173e97185ce9d470a8430a92f923924c6272bc7291c361e82728d081043135b66b68bb684270eb41094dd3997237466048e15175d37362fc8dbd852e0a4c6d8c0fd0101360e14994eb052d35b611d8b4c9a8b32a42988ca09a7f00ec3784325867e0c925d9c53515950036006916e935b00345d9498b801a39424b7c00d219523c600688f092d7003485f44eb801a13aa4b1c00d25d9257e0069542929f00346e64945801a42da49bc00d26c924c6006936286630034198491f801a45c22e2c00d0b8924760068dd29213003488a4907801a4ef247dc00d1ad90c96006832491a3003478448c7801a528a19cc00d067122de006941a91570034a0e489b801a4cba448c00d26111536006854c911700349f1487f801a4eda43ec00d276921ae00691d890cf00349ae4865801a36c242ac00d1ba121160068d448b4300342d040db801a036a01bc00d006d0346704823501a121060f88d3e8faf4b44659459f87ba14de14e830d1c910f0611a8276838b0d44a2883b31bf607141ef810b033e062c37d853686f30e9c4764377a1de2c6a1bac6112409034e25b80d284ef0ccc42b42138c2202ac16e41238dfe527c32540d388c6350a068d0b12382215c0829230819f182c84540c18d521452031c00d2191018639493272631017e27485be80bb003409693b880a709dc9bb4025821e056200ad4ed02b100360068025123e00340128053002a1b841d183710d0622da029c053004b00940068503126d014e012800d046a247c00a83a3001a1b84283859d12c6262c1da896b1c8a257a012c4e311f6003200cc57123190036006801902621f5a006d1fb024600541a08213061a00344338855212244f2006c00d0246005400c91fb066600944558053152204c4468860d25922512029d1fb0032018402f838d120e1a540298f171f620ddc09890f922cd014e8fd805f00c20e344838695024600541a0894f01a6356c186806300ba014c78d8f0f1cbe3c7c17880eb000e2172029c21306ea017c030838d120e14542718841024600541a0894f01a6356c031805d00a6513409e83791cea3ee407584bb07824a8a00cc01906ea140446340198b3e0054091834101a6034406786dd28520a2c3209037019e0054030805f071a048c36e828b07d20ec4a1480190182048c00a8333015a0d04109886500ba21ac0068f831dd62114746486b80c2017c02e9568908b0bcca4d40cf8426006400a80c102460ccc056806300be017400680cf10d625bc48e81411e36397c757803b1b6a1c2437b8f19102b100420940cf92121adc41386ff0426033c422450988022052067c2130182033c030805f00ba0dd410788e12ad23e0c29a8123002a0d04186889b0c96184c2d1893111210f561f4838c842704ac75141238426048c22c83d48427018402e829882470dd44d6887d07aa0054031806100ba118410981230a12395c2f2829110fe08d409186930d66208483f85351116266c4484213802a26b41d180cf018200641098131041e02b44aa83fc937b0d348ba49ad8fae0f524d0c23510ad21f61ea801500c2017c02e82990522262c2f785e5046a26f44d089ad10fa24741c683b10f7d21f64d689bd00ba0184148823501a6034402f887d0c82186c9fa898c90fb018402e8291046a1efa1ead1fb1b0600341ba806100ba0a4411a83d5120e41d4410877b23b6459c098887c9b07167c470c12b0a290f56030805f071a0f541d888e090cb21ac43391b710c9358e3048d8284270054030805d0666084a6b0c62522f5256630a9318922b459438389149293042c4a4494d807610fa4a4c517031525060fd8564802f043428f801690f31a4443c4923866e215a43cc61510b921d61868857875a02ac30882de842709341484015842614042cf8131002a215c422c3750a6a211242bc50f0425005600a82130faf14042cf43d580c6017c6c6401582c2033c06082150426005443c80d3019e017c02e8f830a0204c41ba81fb1e0a0f544b784e91eb50f5602f837503f63c1402e80612ad21f5c43a838d1ef60ec43468d628427005443c806100be017400691fb04260f54098812b22924c040f895691e0a215c48387d786f236f21eac87922ce00548fd800d06ea248c3eb885707aa241a491c125118f14d48a44213819e0304109821490af018402f838d07623582109c0150a0a033c060821287ab1a5435b88210ef6018402e834b06c625048e84213a56a084a00ad395002a17cc463885707aa005443c805d0d3600344a789451246470c41d86ff0c960c342f194b11291248e30b894c918f17b400a4857a4ae0f562fb801590f2034406780c100c2017c02e83d5118e141c1ba801512b2144c42b821503f655a473983791e09231e06880cf07aa003446389068b1312dc2c4491f8a0e167a463c06100be528243cc91f10f2248c27181310b3d21e646388789d53082c9c94ea38a0a167a484c6930d2a2422319c6331d52414c82d4e9daafa412a180c3012419)) (q (ReplayFast.packedGroup 6 0x1e140a0873706fe086c17881870ea61bac2b984dd0cf951e62bd842b28f14e2630b9388ab77086498e8ba0ab731b2c36682d6ab6f31141508b28ab6b18949c455b383c226a24cec9b51aa626726edcddb043156c61d1824d066625948f782d6ab5f30cc29a8aa6ab5b21fc03155ab951a14d45e955a98a023e9ead48bd3185a4bbc7d355a98a6a2a3470a8aa0ab4f2bb42998cf495af14d456b54d994260efc512541f894e18fa94bd4d90b7a3f349bd816702d207c49c246f9a4164a5a32bc60b066e0934a6e9475245611442e586f90cae507aad2c2930eda0b5a96bc45125ad51d6a3a8294ab1308645cc8b0b225a2e1a9f1c6912b11466608f88fa9997332c29e9198a6371e2c3bc52cf8c12134428087150912287c967404f809e4f8a110c34105360a641108307060a4c6aad1c1d91b0902de3038d6e80bb02dc122805c825b078427f40b7816e04b443f514386821b8c93483fd03a60f5c31b827322864d6a198c0c50186031c10583d70661567e062820eab2f07c4508558b80a200daa17d4dd049a0cdca1755898d261a5460c55858c1219da617caa30a6a30baabac9370a29557697491fb1ae955663588184aaab3854a298219293e2e92aa2cd2718762dcca4f8c80aa870864a878b14aa7b011c14a454f8a5214b4980854f0ec953b65fc8c2d0f52284aa75caa10a6a30b2579cd0f0a6a2bcaa58c68f0dad528ea0a83d6a94305fc04a945ea93f0a84444549b83820a9aa2bc3d728ab03141399378a89b09fc1c951578c1e455aa21c5771b6550a60638346a83b14d45ec541b8a6a294aa08d47d046a4892297c11f11210e8615083a10a5e1802a06c46127eb287c24053eb818e02b2123c257048e00da9f4d1fb24b14f9e2bb85791bf94ef643593bd08c14f961dc8b9ca7c702b40f493e8a77b287c24153b9a88e07c40fa8a52a76f14d463a53b5a85a54dc4b583faa72b135426680daa727433c9d05377a1da20ac3d288210f220ee48eb93eb24313a9e3098ea695a314d456853738a6a2a329b2c53515a54d8e9b98ad2a6bb18243385297a52e33ba997c16b07194ca6aa99460a64f08141fb531b8dc654ac3345319804a0e4a984c0c326514c06361868aa5f31b3ca0852ed899e135c06d52a38d9e4f9a930c38509fd495e0c882dc9bfb04cc6fe52519e3e058c744522989f238c28fdc53928ad476629a8aaca3a331cc29a8ab2a39314d455e51b1894655328c6c1e101b5065e0888196a2e31514815516f8a62340a8a4d1732791384e097887c9bfb048401b4dfb8a6633f2498c33f01c1049e3558275029a049c4984dd3956614cc6354dd193a614cc5244dbf8d560bec17e9558829b0d6c0a64d51a3da354490c4d77825e047c01b4d6d8d86014423b4ca590d61182651c3b907a132861a98875193f043c1c94c4d8796036a5d9c26d048a0a5a43ac8670db9204e11a9538901708d443a416d830a3c2c0b6878f0dc606141d38cb10a6246c4653478f830a32c45d98185196231646088cb902622edc2988ca70f1e157c7d2933d061a08d442b8d6c84ef074c409820e830b09dc40590ed10421e4462683c31356515429c853503093136876881f13561e2ca214b41874649a2405c277209506160bf81850a56327a13bc27702da0e9c876881f20f231341e18ca11946505c098878b078643b441087911756475c9308afb046a202c5a04ca3a1da20840988ca31759313637191b11b7d202e14e84be84ef445413b880b189e43b44d5881f0a7a1e2c6264bdf97be14f42a28c929017066c83a880b10421ea43bd81312635328e3bd879124b647b4a408b43046a0a7430583ad24a1202e1a8907513564e24ac38dfb104220ac24f87910f4a52049f2921905c6202a564c3ad199909de88a8bf1180e1ea44118a0b0a0a300a0b6c16d04ee3c2a401c2a122f50f060a083510786200c39b427782da32e4608813107822edca068ca70f161de48f6823504ee35b23c5c3c320f246d43c590e6932b05044ca48038f0e37f43c8878b8a721e2ca2a43c1824a05b46088c590782329c3c78a3903f632c21e0c12502da0f023c7d46d0f1e14e43c5c17f0a55188ea068ca6878331646088a39196207ec29e946c843f0f0c26d878b2b4105b610f8ca30782412c1e190ed220a208429c879128aa05fc2958ac90786441429c90ed10421e44a2a817f0a561dec1a8816d0a660d945d543c198122ebc1e18803220a05fc6bb9148843f066c6518ca51ba20f040b68d7f176905b61e183510d2a43b470991051042207c31185390f2241e43c29481222e0df41bd817f038e042c10f852b02d90f065c292c91ad60f0458d4ca58336328c88a8dd321da208440f877b0f2241e43c28ca50d2a0d44a2a839b06fa0dec0bf82eb0386042c10f91050a7214ac0b683651769202e076880a82db4414a2a8695117a146c5d592c902d932966bf8b849947328c8b74ac995920614652516f8262412a8b3c2a12a05328e65183c321da4414410881f0a721e4483c9117195e05fca0b852b1949328e34a86b310421e441e191052302445c29c851b02fe14ac6514ca1878643b48828821103e14e43c890791952445ca0b817f0a5632828b2c33324aa461a091c617024545269148ca0a22b0ee41e18bf09bd737ac1564abf8a6a2afa2d6c20d0b592aae29a8aaaa1f314d45d64f0d8ad2) (ReplayFast.packedGroup 6 0x6022d4c1c70b5138e6223909c970f0c34aa74ad181da53a244ac1c11129001e179800692bf0704a44495d8bca38e2275c89909d5061e4ae895e80331a7400c413b9cee4b6c0118f1d1cee17940c38ab30d72207c410813b170e2b4460dd2c90ad62c743498e84970f450c568413b9e3a39dc2f2818708822ff450b8c1b027630c2559c44117062e1c4f98b8b027707ec2988f710d7220a4380819b035e069ca9781691dd63d3c09d813f1b6a50040c541879cee4b6c0118f1d0d72209c410907f0f2239dc0c38e150bca08645599589079e402c7e6814123423c8a559c3ad23423c8c46589ff02822ef2465c3370c16382495382350c260a6c22d866a830f38540c3456d8d72207c3c292c90ada2ce20c3c02304321a5435c881f0f0a20843ff879120fe3c742cc8ab30ad639747048d5323de0114ac492771196061c4fa527789da497e89689dc9567008c5598218a3df08648a1c6b9208b20843ff907f207f15ac7aace0915ff08d4301c2130c064702559c02315fd15b64f68b2709da2d52208c4110ada16124e9cab313a607ec5734f1d804639dc2f282111ee24b6c95f8ec3153f56a46c18a09938e282454b81f317ed271e4e385352b2d271e54f81fb138d3b0e93f8e99a4be3c745454e778d6214526c1c6b910421dec2b585ce99432e0c5c98b0513e642dc5404aff971a2f849c48b9e864f02041934aa7a02e4084221902e94f756c42f2818582660ccc0c240238256008a193c273064e0a42052c611014a3b0a403c0210152487a2c4c61101520b7c244830d0b1102c68228e99088a40fa011c023049a02c42f288070666061402680491eaa0a424cfc6a90d1256b443f48b385be22cc16e48bb8426215c459c327055d0616126846d24560612403c02301621ac42ef861107522594343870a830b25941268291008e020445980c5241904768768123104d02c6011824d016247d48c186b1030a184408e8965026647bc43f8dbd08da0a0c28a84330b8e19643194657a8ea090602382de8163008cad8802323ea0ea4126850123061ac4347813101621b94a6e83370cae1c5491582950cd6118c03286130d66208441487ff0e024a5c1e840b1a8421a1c4b240238046176445d40238162177c01182410682469c73b8dfe8483008c058824106a61aac13a838f0726077413a85df07a6486c31b935b065e515496b8292804704ac05880230746469c93481d30e9f49a41a085df2286515a011c99f06be02c401185df0d6204c43a78aaf1fe6145430485df09a21c54244935b08e204846fe912104de201a4cfc35f133e008e05f80c9042a008a4cfc1310162177c354874f155e3fcc9ac8a7b26011d3e10883cf20163dc43a78fcc885b4f7414940b1825602c455386ab06a609d41c9842d021e0d4c3558275071e0e4c0ee80252a6a49dc09886dd046a0ec4570868f07a23714309899f194110b655383530d5609d41c7839303ba00942168d82954f02c434786b310421e444c08535026229f657f8aa72a1e29f268dc3b92a6126065b68d1b2a1e30ca151ca4d0a62295a058c12b01610906355827506a60e3ca6083530d5609d41c7839303ba45cc09340b185460d4c3558275071e0e4c0ee83b10482509c36e9535004a043c9eb83d123024414309927727a6328404989810a3202c2650d53504ea1aac65089452b5b10cc2e8542786a61aac13a838f072607740128d8386a61aac13a838f072607748b9921b12fa0f4c6c180cb217549de3618df3126d42ee1a986ab04ea0e4c0a98da710cd360ea118290854704ac1514877a30249dc991474f83e216f2151c2410d620a8c28a454f956e14d463b42a382620904358816d0b32153c6f989570545153e12086b102da1aa46c1874f0d8621dc34483550a9e11cc6fe474f95c21d3c8768e11104229b43ff916690ef1aa443b474f8e9e4a726c1c59905462b7436192891fe64d62151cae1155e0a8c536831526452b762bd8a7b8afa37f2403c8671b051866298853515b90c6629a8a7a85471a54359882b0f4a207c3c288270dfe20843c88ae1111247e41d994512176186404482a3054a0f740dd8319100d061e1a8956109be061a536ca6d0a6a2c829acc3551bf94af695e8c30885b0d4c3558275071e0e4c0ee90a3085a519c18480cd19420f4a848c3152431409e1dc91809223185c4078837284e192a28dc5670d124d642c3424182620904095851b0d560d4c13a90a3071e0e4c650812107920f2c066863f085a056228dc24112ae14041d185e50266048435c881f20f2146c7f995ac8a372b840cb85511e9e40cc28d874f0c2e30848138c1290ef42cc12990908e9f384457042418a1e0904355835304ea0e3c1c9850103ba04840ac42418bca09046f98ff3026604846fe887f10ce251443b42418a021ae44148701103e1e1441087ff0f2241fc2f2835f155e2b84adf95c1253a382411a812102661d3c4a2824106aa21de137823327ba0eec14a84550b951d3e43b8535122109060228441128a00dc1ff842b081e104c23187af1a921d3c15082a504815706a4f9451076647e40cf8a732b42270aadfcae11cba4a7433e82f10ae53f861dc8fe0ab7b4e9445e55b18c2256c2568c50111ae305a375c617204d19f65688cd28ae7294429a89d285e305041788ae7156607ec0b242f18a6a31cc9178164830f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50ec00b44df804604c455786b12932118c26f85bd232d137e8ae93b688db274c8fc41f78dca50820f3c00b00e5034606881f703cd107629a89c483ef1a54359882b0f4a20843c881f713d2527c1d990e516cd07de34a86b310421e446c19279225a2c3a0f3c6950d6620843c8877b21b2543c58340d1817a1a54359882b0f4a20843bd80d103ce07dc20e90d9151a27fc0f88e46883b064434a86b310421dec83f86b11cba38242e782351d3208447b880a5083a0984aac841f284639a220fc44508923da47b6843509b110760fc85f883ef034434a86b310421dec0fb841d21b227fa20ed0d917a607ec8fc41f78d2a07da0f3c5010179034605e850101a2064434a86b310421dec83f86b103ce382411a841d04c21844052841f0b12020429d870a883f38545d2441d904241fc70482351cba0644358861103f23b54aac85f911862a9c810837fa9920d3e2228e8c83cf43645cf40d1817a140406886950d6620843bd907f069e02f40c886b310421ffc42b8261061a079c9918c8084c30cdc30585df0cad03460c886950d6620843bd907f06fe098429b80d118f90dfe0fc834f846a38248f68b9e84c3034464041f9866e182c92a41eb8bd650ba0f3c5551b8904fe17c827a82774bb433840bd817a39dc09d93e30d6620ac3d2813f1d66079c48c8a1717fa30c459381fb0e52311429a86070a5e2a920f3ce77027e04ec2f780bd27c61acc40f882102ca079c10889c71ee1079e09d80bd027e39dc2f7813115664f8ca08416597f62fdc2b88535152e04c47428b82827f02f409f92bd017a04fc09d8c3f03ce4f8c359882b0f4a208483f8131043230c450b81fb187215b41f1830d1342266a09fc0bd02ca53ac0b2813f03ce02f473b813b27c61acc410907f1c1220ac3d288270dfe1ffc61781eb14da271c4ac83e30566352423187152b5d07ae1d482b127c61acc410907f1cba38240228235088220ac3d288290e021ffc41389c70c220f8c1ef830d05ce11b4953829d0c2a3524833846302d21c5450c4165826204fe0f380bd1cee110409d93e30d6620ac3d288290e02209c3f088210ef607ac0fc8b8d1542244c5098c17186e07c4a989047083e0f8c0b4836902ca0b9c01e813f1cd907e60f581e7017a39dc09d93e3047207e46174239950214d45c541f984221acc410907f1cba382402282350ffe354c2b5844110561e943bd8239153e0f8c7b892e308a6116422f87411ed239ac3f28e69069e10744bf41eb83ce02f473b813b27c61acc41386ff10421dec40f81f903d6306c5598b8f160a17d44ac8b9283f34f8c5c68c371b7637a20f5c13b27c607da0f3c0bd02764f8c0f38bf702623c420f3d0fb170505762fa95a4817b39dc09d93e30d66207c3c288210f22079c05e85ef02623acc70a82192b1249dc10c89f5160e05041508f2302ba3f6a05ec1e7026207ac05e813b27c61acca2b952f03f2235c5cf41f99b06544c4fa41f7a08a1aca05ec1eb03ce39dc09d93e30d66207c63f8c850ad224bc631938518ee11043c2813123420864791834b24d617d422c845f22ea0dfc26f84dd19163c7c05e8e5e83d7079c73b813b27c61acc41387e110421e440fb81f90ae604c4a448261083e15c44148701103e1e1441087ff0f2241fc96b925f09da382472e8d53008a07aa2b9d4e9026254420fcc1f703ce04ec9f181310ae607e20f5c44103d515ce35988210ffe41fc2b9857125ae3d544ff8bd303f62f322b9c6b310421ffc83f903f28e915562b58afe83f31acc41087ff20fe509c2b892d71eaa2ef20fbd40103cf39dc0f382110bde18342aa8e151d863dc20f7c5f5259d079e09d8e77156a079c51441ed950e14d45dd41e783ee0bc48e8844127c61acc41087ff20fe382472e8d53008a079c4e485351445079e35988270fc2107c13088290e0207b40a08bcd02ce079c0f78e6c83db05045588bcd02ce07e40f68e6c85e32ab429a8c5c83ef4f8c4e681f70ae61acc414870105e107de9f186b3104e1f8420f8261088220ac3d288290e02207c83c88210ffe1e4483f8e091cba354c02281eb0c524ae44e841eb82822f340b381eb03ee39b220fc5710c4e107c2d249cda7c61acc41587a510421e444e686298a6a14cc0e242618ae218a413052099c2a0862514d209283628a495f8bcca8374afc8fc520995aa14d466b4ab582764824a0d8ab5144e2f3463ac1f318e9506e09d920927722f34a0d89d4a413318456992091481545e29a8cd4a5f7183c128951725f615dc6bb552f8ae24b5c5cc44ed89da27faa88cd832b1153a68968b50a9131acc40f878510421e44a1394751b0649daa3ace1517b9515e70a8ba0a84f2efc6c18cdc9177094412588ba8a6f353429b8878a4ab0b5c16f876d24a9500609d93e30d6620843bd813127cf436410c535b8bd651f296bc8210ef6207c971926aa59b095494bcd3b11324f9a917c535186105760ad815d0062035415449e9a25a27a2567c65b0901273656789cd23f12bb655c81fb15d9061e0908133030d454e20d90208b9f43dc2c185ce98e715a496649d393a648bc8a98c72a4c31854ac186789b7f0be46df51fd8d064982754c3a51d51132607884c892bf03bc4af40538afa014a84ec2fb2a213c763708d4a9deb0e0c8fe4dad85623bd24bfc0551b59038e071897e843b0b8c10e418185d2) (q (ReplayFast.packedGroup 6 0x46847928acf2aa242a42118ab4959f078450b8ab5a06a10f4559c4e920452ac66578a37181e105c64d4aa195624b4431c812b13ae4b4437083a3156655441fa90a9087a2ad4712868306e252cc5504ab3a5a21b841d18a17087a2acc712868306e2094c55090a71bf12ace1d186e102562acc0e983fd156b0a3c5504a55a67e2952559c9a907ae567c1fe4ab195622b5c66c4ab18256061496886e107462accaa883f52152108c080832d087a083c00682ab03a214ac55883532a492ace095818525a2275c89995a3025646840f08a170a5610f4558c2a3156605047898f1b08362ac2559cc411fa62ca2558c2a116f12a8630b8e3a953f291466d81f315b12a6e2fc903694d7356c8d783fc94ab33642a29528945342b47554a1781b246520f0c1e11a6a03641eb4a098126120a4f9c4491ecd27462a88e1e8a9f04ac2a789d113d32c0468e49dfa15246ba4e8c50313a2275e84d86a706a61b743708f8d07960a0498c49d18a062b844e88535154a275c1e08ad493a32bac52a8c3119ae14cc1e08cf2939b1a8c96949c98d8642924e3c8fb10fa398a3cdc79b0d6925fe3ff932126f524be347861729ed223e6f9888e92333fcc43e49019b4e251448340d18c160342465c85704260bdca0448899a924cec20184991e0d1db6348869318c1071692c91fb24e9034619b82750bbe54f416f4017838a005c06842398c2e44ea00bc017025608e40e28017024a046c11a876d23ae2e2a3b6c53523ae2a0208dc8991a76046c09488fa8473005c09581c5002e1ae4410881f0ef60494a7582390ad61db428292e325de50c23b6c5350eda1a4c092850515351db635c8821103e0494a7582390c5315ac74244dfa59208620e2c76d038a482216ec091011a0b720e2c1c50a0a005a0e2c76d1c2a071434a84df0d6a209c37f87e1002e18a444c8125083e143c3f2811b025223ec6d98889177600642ec8bd4911314d425e90710cf24a045354629838a005c44c811b025223ec92343bd853a35320f6cdfb15e9050e1de814306f9071631484df038a3854ad541c59b0607b494f85170d2a1ad441587a510421e440e286950d6a207c83c92b88fcb43e454244df89be1db6095801689bf18a426f46578bb236ca327c30d224d18a609280168c4f08d4aca45cf879e385a2c4c1f3166515ce2ba92888adb264c29a889c8aab07c4576441fa83a2a4a152cd3b04c304bc8cc41eb9a76061e0978165823e226447d415d8a76117c71040bd8c9e215a00bc017017a03465fe8929186102f606892cd002e0a9405e815d0d7220ac3d28a0902ca29b439495ae82cb034405e8017054a057435c8821105641fc3ff8a090f4a53ac53686091c120f8c1598d490266118c243848109aa02b2068c0bd002e0a9410886b91042207c414882b0ef61c043d280d114123dc42f585ef0bb23284536904b0c1a3d9c76a8365118619d47b48165088a1ca40b48a1881a353ac53692c9047102f6068818703d603441268023017a064400b82a50d62057435c882b0f4a271c30883e3061a52dc16f876d0a0217e4a9e41eb8d72005c15280bd01a2057401181eb042220843ff94dd053a0644305824d066e0b7ca7589c70a023524a17804708c61ce456740d1817a064400b82a504221ae44108827105641fc3bd87a50ada0344130918302ba53ac4e38611014a140472e83e32ab20c3420f82df008e39a2130c2a5017a064400b86b9104e208483f877b0ada034441587a504c215543078191138e14041f1830d24a9155635c881f20f2209c37f82b10aa9098600b86b1054a084405e815d138e14042fc8f7082bb3c445fb40d18422034413091830bbe05744e98f708adb08d41288e0906d22e322aac901120613b45ff45378542189499d42a5826215541528017017a14dc2b685010d72209c37f857312522e2a2b9c5730b124ddc59045898f52282c97a89de8ae756dc8de456d8d7220843ff8b1917fe551ca4b8bfa8a6f1ae441587a50a6e15b4aa28a13185a4d0c591456d8d7220ac3d2882120fe38246bf94cb13e62c149a18b928aab104415285550d72208483f801729da38246bf94cb0f5227ca2aac0170a6f35fc5c142a5817a06446f792fb017a06446f78017054a1ae441587a52286284c61681fb253a0f8c18680ab10ae52e408f898a84c3098406842a5817a0ac400b890112060a945ff86b9104e207c37f907909db185c991918125d2221c32444eb85ce4dfa152c191054a2fe42b586b922aa2084413823520fe03440ae826088db100471c4017802e13ac236941a89d7005c2a7846d82621a5400b86b310421dec9f34017802e4b3400b84eb08da525c34a84ed0d6511b600b85eb292a005c23684eb0bd608447b895b5277113b640f907910424e243bd90d909d913ae23684df8d2a1acc410877b21b249fa236c13109d611b426f86950d6620843bd93892aa913b66ed91c289d704c423684df0d2a1acc40f907910421ffc3bd8017292e555486c95bb2a8e2c1a26fc6b1017a064400b860f04a23acc8c1925509be11b4372908889bf3884147853a88db005c208c5eb09d50a961289183032203420aec5f51195034619b860b02ba07e200bc0bd01a2137c098846d09c6140434a8dc51b86011483a88210ffe354c2b5907f2ab2104483a881f0f0a20843c8869506a2514444482a52ac2) (ReplayFast.packedGroup 6 0x55f481a40678256019a134c1cb1e99019e02e8e2d0262019a0f6d32f01c1053e2fb909a80cf0484033814f145209a412a805d0a1a146c3468875046a07b41d892a50d66208440f907f20f22b8470486f90db121d66f98ff310e907b62a881ed19a2242c1c6828112af18e44ab490b82d6056407080d501ae0a2c320895683db08d43598821103e41fc83c8ae11c121be436a861703d9146e033814f04d20db448583b10796568c0ac827707260a0413f855104d20954232868b0a36260666890328a371a3c359882120fe146c9c7920b2209255eabe906a9217369c0b5839080cf0174716806690ef0a8431293ee874706bc24340678262019a13bd3030a55019e0a7887700ba1434357895704d209146fe806706da093412983a304ee1b14345840d2a1121de4ab8269048a37f402e859d004651e4952474f8a564a922a6c5311a3d102e689853515ed019e0988066858755cc5fc854c80cf09a44ab824500ce37f20f4ce8d1ee2058c791406784d20cb4161826904a60174280850d06da0a240f48067049a0e8c3a740678856287c20586af00ce1a2a3a7c27d065a0a2c144846116461abc3a7941f29320a2ca84855110ee55f4668906a90ef1544570887714aa2baa3a7c40d0a9f14ec345426980ba0e8c36e90b306aa09a48d38341168217d40e982930e9e5592237c46f081d09a62a7890b04d2215c14990b306aa1b7453d8c3084d309a422f805c921704c42a783a30dba09a48e282770d96368c244454f8262153a3afc5311a09153e02e90b304d21a1c341868906aa1b744ab946312160c341998ff3062f4a94876882115c21e4499189810a6a29f2134c05d04d20d042fa829a84d3017485986dd06aa09a414d82910bca04c46184269826201748598683121609a439286dd12ae0cb48548855062e360c199805d21661b744ab868312160c341aa868908a637f4295840f08c62b8495290ed264620843c8915d22de260218bc05d0bca0c5a134c269062f1b741968d8321660d544ab805d1bfa10ac230941f227d09a685986dd00ba0e8c19992ad029e09a41fb83b129a607842958ae1254a44148c08a5484d31b2c0c2c4590911053e280805d80ba1a1c3628a6b21660a248bc9468825b502416a405d94d6153c27183a307b2061402e83730dba54d41a986ad046a0a2413f917901c2053c1c983b1008e020414694c902a60c5c8fa8245017e031c06e80630f6e42ec168820d0cde04b41348ad71fce3f0c8308ffd1b5a1d7a134c269088630bc7018feb1f8e1bb47ff42699f8241441349054825b41a47e2906304d2416a02ec185025a04ac4ab805d004229ac8bc8081018a030c19f83d701c106168d3917914d504b60968a6b0746443c12a868902f645e40248081067e4c542ca412d830a153c535812d051a4264144823522f2038466f812b0d520ec4a6484f7154e55646628cbf0f7e32e266fca6b02f629ac096804b0a4209141b683a3299237f43378cde825b153c2818521216629ac024887f06aa1a0c8bc854f1c7238dc14980e12aca0c142ad83d7086604b271bca6b009203f471b4e39a16629ac02491790a9e0a1c14785f9133e038418483d7018638de0bd80809c0732d465d87bf198137ee617957f073937e6337848297ef12f42b24a6b826214ec53547598d8e1222033c0730eb202cc13e806694d7153c2818bf723ea0e8c4868a6a9b77023404980bf019a390a535cdbb17ee0e8c18b85f90dba09142a783532a6a398c924950919be0ab453587d315c218e48144dbb97ee1b742a790bb012652646dd4de9853616dc1484ddbab3632f266fc48109061b2c3088aff23212fde6ed8d630a9e255c27b812119be2fdc4d6836d04192fde09590b3252e0d542fc8bf7065a360a66fc43319bd376e6b1812b0a9e255c0908ddb1bd2095412288670bf22fdc196833f1bf2520c84b8157123e13fc340840e9bf318cc0b64de992ae04ac85992970d120d549ac816d0bf2103c5fb8f090c65376e4ab854f19be3fcc6ddc0232549335e31c8cd69b4f0e3c13e80e09b0742cc14b835504f5337e56e93592511335e617903698635594618827a997b1aa44a285d085d70bcc1758fea97f732f45fd84450892410265ed03b1d22111c81c4ca18d362ac2645cc2f2af5311609f829a9883121c05184d8987f19fc1bc454f8262153a61cc65f053530de52e8c3b2a26337a5fdce9308863a522a7c12b0a9e2ad419f80fb17f614525fec1d307ad2fde14c8bd72aca30c22e1cbf70b852fe623a80da96332ff473a4a2984ea2c622a7c12b0a2a153c9a485f317f1275ea388a28830b04ac0c2454f8256145435883d913ae153a618cb2901c130be65e918498370a3c1418e30982f1dc45014bff9f3e0adc7ec4bfd9f6a111c7dc4bfb87461b841fe4bf9a13608825fbce03276927ce4f98f6c974b3e2476382b71f592e0e7f88fef088a39fa4e5d0cb139516d62da954c9653031406a820e964715ec2e591ab081d2c862518d5a96330d4c355838f07960d4c355931896030c24a51427787fa09dc1fa45fb9d4a39ec2fd8eac95ff4aac2414aeba0d63fa42fd906495af418482b85fb1fcd2b568178e8d0892405a55ac13301012ac630b8e36945311e42074a03940628a48708e889543086ca3f94ac93af2a8496886390256275c5589107156a2b3e8e48c92956b))) (q (ReplayFast.packedGroup 6 0xeae9a38c6883ef07dc1d581fb15dd0eae51681f715750dbe29a8d1e8687036413d4317a16a4702183cd850a550936533861714d108b618b89da82b73724a388666816304ac058412d8a5228ea084d423027d02c6084824d025a0ea41d58307259e019c00b81090d9a0934367836f060e0d0c1d58211026604849ad836b025a0f3c3648dbd010204fc01a822d0a06056c21d8aff0d7602c2116c22d079e1e3c9d8851529ae02c2183c133025a093408486cd0d9e17d418394c9051e4fc4040430780ce042412685f3002e0dbc9ad83a907560f3c9d885f50f1e0844099836b025a1b2436686cf060e13cc3369501090e133423186551ce613ec28a465594ce44dc53144fba4ce13ec8d444f38cc64ab49a943078bea19542798291060e08b413d44f38ca62feca6b8dc885f3115460d412d82121b341d4824d0bbe04b41d586cf06de04cc1a180ad26a904b608486cd139a09342ef83ab0d921b3c033836b06de04840998343010204b4aba424d89e6143403383cf049a019c08483a909e61b3c1b785e507560be48e28a2988b6122217cc29b052e0be44b249d78cde00da4e0c3cf049926bea828d4289e704241b784f2920b0a845ba485ba462121a279c4f310b604241b58067079e0ea41d586c90d9e04ac10891a111c226bc4e08e73139608448d083cf1ce62414a41947127c236142958a28938344547e686392342084435d86bd0d1623d4501957b29064f843698f2e935f47144cfd4c9091113ce42d8067079e4a5c28180170c724ec4279485b82121b344e688e100ce042436689cd10b525969568347020a1222482cbfb087a10ec06c80c7006a29ea42dc01706d60ea43649289026604842be89450af64284065885a90eb0834850932a83f339a40fc8f6690b718fc42d486181b2484a42dc091079e26ec46289c1276226ba41aca5522ee332a3f9d39f10691eae3f99176821304c4084474f818a031c320472f87862fca396c6b310521c040b344f38bf23a7209fc29b027e0a5a1f0c2a111890426095810884a729a453187bf14bd07de0f981f118f50426084812100ce14340fb8253048a21d400b92a4862f29640fa8a2c825b0f3c09641f786e20424286831703ee17d419b94dd24560a4a18bc3710d0e042418b845b08b20f8414d810509e516f668c853f19cd0c5e084850d00ce0c5c22f854f879e0d561ab900a862f0424280850d06e20d542a780bf018a030c9848dfd0eca14ac2de85f5062d16f62308297085609ea18bc3550bca09ec148830d062d153e09980ad26a613ce03384f3052e0a6c17c834689e70dc4084850d00ce04cc0568501234208441e783550bca29ec06a80d90ab21d942958317061a0a4411483571ce62fe21abc0172761093631c8017276255f480641f9888a3da2084c067021202fca608ab5025b37cc6f68211025a2414739412d90c214c442d4109821225941aa8dfd0d0e0934341812d03f2019c1e7835709e6140c0ad8aff0a9e280c20494990aa216f451d8fcd209240f42248e968b7b13cc281896500ce08441ab815b0d0e07a435f94208a9f2594343824d0d0604b40fc8689164218445a0925489e725940fbc68700ce07da12ac9db0a6a2962084c4f3048a094c6fe80330212019c12a91c5015a448443a860909aa055c2408aff216a280a12ac4f306da09141298dfd04aa042403382110e9e53242de865b0cbe1cb42a788ed0a29153e01983cf002e140c49b86bb1ce627c452f8a6714c60a842a7472d8066056c0ab893701aa2f5a2dec3cf0e4e1cb439c872f033a16f23a7d35302111aee0f48fcc89e704242798ab5008e03fc9a9454f8d2e3582279c37106aa1a1c09983e126a64ab4056829b0522031471a43e18cb630e2084c3e1156a030c6c287ab048a37f407f828d00ce031c00b836d02120304279843d079e402c553911489e7140c279874e82130f3c084900a87c3019c3d58255048a094c4cf8aff1bfa153c33f868101820f8428186bb0da2275c5018aeb27d610f2060c6a30181153e3d5836d00ce0954122899f15fe37f41e782110a9e0f8428181090e4e39cc106866f14065264a4193e1145328ec74b903d088a410a084c5bd0a6614d4084866f29324d1c55743e184220f842fc81e88a9f2b742a7499f9bfa00cc0ad815709f6520c890836d0eb237e21f0cfcd002e299c4f889db14d22964516861703ea0f823d5c37106aa37f4344813314522ad469d80470d0e1a0c6f580c30eca019c3d580fd01fe0d544cf83cf0f56030c062827b1b7a17e4281930904ee29ac57b4bf9a9a228ec6cf8fde94d708442de94d5241e1b4cabf499f808e030c3b28067079e03f407f899f0a2a4c2413b85e314d62bde99c8a552011267e4cf82870b8d28a61b883551bfa1a2469d8067002e2bdc5148aff879e084488a8e73139528a61b8835502662bfc1488b41145209ec28180c501b2136421e8a0296830a6c1b886890d0e019c6f485e3081e280c372938695ff1a240998b2115fd2c8e06c942896432c842378d5a95ff280c2048afe95ef0f3c8d082d924ce140c27c94830f1e2fec2de853325652bae2418d67140507e612681f90bbe5092096cab5008e03f4062812c93e727cc7344ad781aa030c1a34a7da772289a53dc347295129ae76294d4945317e46228dbc9217347429f8cea90eb3fcc6f980368a37) (q (ReplayFast.packedGroup 6 0x120a083c07f020d071e022856927c6209c37f87e1104209a4536861510f235349308679038e169417180f1102a0c6c3bb87ae94db207c3c288210ef6514c3fc8a6d172656845e14a81903e1e144108d7b14022e3cad08bbe84d343ec10c41c78ffe1fe4159933b0431070e0e182691dfd070e0e181c71e4129b63ff87f904322814aa38a00937b11c424145c5a82a17148d593aa91431164858478f9042209c37f87ff26f619243258463096e0c3424086cb07f1150607f910089a719fc36844c19c12086496489bc820f028c19f84d3020d0f1e5898b0f162a228c4508b0521da207c83c868f0a8245ac30d9313236e073442e84c1078e44a227dc5df08c9079e00b80230f1e2a0453683a521da209c3088123103e079c29a84fb0159079e876882120fe2a04704823514da0e9430887ff104e1b8c19d84bf254e0a743098d4908c6079c227478f8d1e2a0453683a521da209c30881230ad6207c83c882118660e94308833b1c7a4a9c3098625285a177c3c74c339d0a2a4a540d0ed103e2a04917878b15c12ba61d892e6950343b440f8a8115c12a9687688210f2241fc96482190ad63824497954317252a063c58aa494db008c5368a81186629da540ca6d150229da536cae921da207c5368c33a1da20843c892c90a6a0864a878b8a95d343b440f8a8114db1e2c5364a81a1da20843c892c90432543c5404a7795d214c42998a7695d32d6c29a8a74954714fc566478f95d22a8c3c78ade9863266c9b487ea934f01444d381349837177c2e14bfb87623b2a5fcc2750afd2fce1a085df28dd0b0e01782c297671b0c6b148bfa38e22fa5a0c02726212c8602b94ee92c7047c4b14477804611da395d1e728b903be077872a96070f649dc421d81d2087257fc1cf0a5526f64de8b768de7031437983f889e7127c2794af7874e52124e4c3ad13912bae3618df3120d16de2db91fc8137039404d4ae38d0a165256ec0d9221129fe1d3820907f9276e3928276902f48ac90682af0062205a266c4cd2601275e01b843309fd26be9ce94e3071905c6070817107192216102888492670ccc00547dba28a2f3a3c7c3c3282d186607e82de89f71e2c61944cd8eca09da242d4b50c390ed63979115083651da1d4c21b28fe3ca21b8cccb0c3629521b7c86b0911017e440805e84931f6c7044245890611c406d41e3a13e26ca099c3a906e209246fe4127824e307c34e8c42824f1a7c3508ce6816318649c7406788e2356a011c0b106a6008c13a81270d520e3c03394c100460d4c03386a904ea0e3c931815522e6054c0998936824f008c09386a301620d4c13a9263021e05bc7e841278046019c0f186c301620d4c3558275071e5304093835324c61aac1c781dd03df4f6413b41e382620dba011c0230a0604c405880230d4e0d4c8fa83b5024204cc0958fd104da276c0f18281291e1b144eb40adab4e14d42988ae280c729fc29a8b6e809f11cc2968529275206ac9f08484804704c43c780b106a647d4011806715ba1ab40998d4100c6078c05682710502013c04980cd298224cc4dd86431fc1013e058806303c604cc056827d04e2091435692cd0c120d4c8fa804f1bfa4e542669501090e0554321866f0016362a056c0b10d5a4b34304835323ea019c1c7839312fa53040aa80ad009e45cc26684fb090d018e09981210a0a02c435692cd23ea07bc30483530d92276c4d7802d00c52b7609580b10f1e47d40f785148f1f1e3c122836f1fe637cc6fe4abb9ca61b4254dc63915351e3e9668133025602c41a991f500ce0dbc7f98df31bfa09b43c78ab51b99275e36595092826275a1bfd021202e0dfc5534a7ba9923a32185c27f06160202184c3090f51273605f8080920b09fc1c648678a56077c13b40638162018ca64886691c32414694436f80464a92151c36f1605008e01191f5016102ce90f804d2a0202b424080c7237d008e966802301620d4c151806711c202cc016802f019203342bf91491cc502ce282813103de1ab430483530266048402794c92a02219c01a89db090e078c33784650cc60a04059838e90cf00dc433826d139a2eca027c121026604c4356860906a6019c031803513b64d4c0f180ad009e0a04185c97d071d018e356835300ce00dc031826d0d9a0e3c185839291c30a8c09881ef0d6223824edc13315d52736331829086170554903414b8616052a496c1e914751ea68ee93fd0a551e3e56b93dd2436538411942a38046019c09882a3046a24b43d4878f1ba51ea61518067125a08d44e681310f1e37443d4938e939b019c49681310a0a2b74557492d8546091411a80b10262019c1a98a7b0d1a1ab43598821103e1ffc83c812b139a276c496939715ea346c52e492d95e2296c4968cdc854704c4033812b15762b8455783b9204e0f4415187a929c92b7634786b3103e41e456e496592ca0a6a575c6c9135e26ca56ecae12056409c52a4abb816204ac090813302620d4c3588df31fe637f41368dcd0a023f443408233055644cc06a8816956b0a4c22f82908cab07ec32a4a7ba6024924a4c49af8d9e19bc4d74a6b8d261a4466e49db99022cd463e954718fd1e3e3c789cd8d663714410882b20fe1e944cd8d2d16ee4244642478f8ce6455235dc6792222353a336c6490ccf12dc4bf465583e229da2d4c9e70a6a270a279c10b0b51) (ReplayFast.packedGroup 6 0x91435392d1190a0e4c1ad83c901b601d409a49b39b1a0a42122c4cd07960f2484d86a70b3643bc96886e107020a1c140828513663f8c06d878f0c7255041d883d9187215443459249096a12dc12288319d163fdc074883097ff554c34549b38d4e4b4426683810b363b544d9439d94060e746178bdf17fe3bb2418c81d1fee3f644188f9e87c30f844dd4e1184fa0b6a701c40f211a13fa6fec3ad0156470402781b7255219ba6a1c3ad211252146a14aa3aa7614f45514ae9886211ba327c64f15d137b636183749bd3262c16a4cdf8d5a337a53ac60f04a248ec915916494e729d42a28a729bb7287ca3884809b9b4b7c2ae91a292bb38b46e645d78d5625742eb85751ba71b1c3454dcd8ba637326e8c6070bd64a2c9859443006d37362f583410dc615bc82e84a70c863b6c9e38271065e05c49bc4dc59b8a15e46d94dc5a88625ba5fbc5d90aea510ca034ae9a1da20a43f3910515d22fda6d6c5d90aea4b9413a93fb096236b4196863e9b5b09d42ba85d925ca4fec258858f28ce54aa6d3c03f0e4101de03b90a69b3f1a9c2ea86c10d96351a6c6c6a70a06166c5364d838d4e140c2cd812f04b510e621c873e9ac74e549a9491b8d56246a6b0d5152275350e2a8875c86531b8464083a5015618441ba8857042648441949203102d2f969ca8be5090534fe1e5815507191eae3d590b89a5b1a9c13a85e3071a4e8ca708e710b9213e4a0a815885831dfc3bc86ef236a0b04a5088ea9a373c74499837499bf0d6ca074cbf82aa07546c64c85802a433c0ac4b41968209da266c503190a1a9c2cd909b25a2008c76a857f197e219c266838d156a474a65fcc850dc2426c877814f0aa232fc07083f7050a1b3c93783c72366520c06b8ddf090132fe59490a9235e473c65f81d109020e34142952a997f0c944228edd07e907be0f784cc990b1b8464083a72136547c1e3424384861404433810695ff1b2c36783fc827717d409d46d9a7061b6255ac42315fd20460978477156920268518e12878f4e8c97e41ef83de2642122cccb2b222952083c501187209b41c683c9079621ac13b89db0356041c12242438d8604bc28a86ad078e202405588cb1c9252e4121887d0f1d20261e386ad2b0a066c36183d9004637ac6b688110c7255f42fc8fff05363eac7f582e3008e202477e4811878e1ab409795850d8609d49588291008e429c040945f01c203140c788f102ee2042640c3a707964c9a1eac3d5052131162b4928490cf4f644334c39825e047c01b84730a5214b49d481ab27c2120a619c5e504ea01e4028829693af0d6c0878a80902300dc4eb84331bb51fde3fb87ed12fe204425b8678971f14fcab84b2780a22512582c771090d2a962f28dfe950309d49314a6d80a2096a48dd263021e3f4245fc3a505ae0b7c0d793cd01c1228631c84b490f3024404682da8fb709b412182928f5f1a1ca0c478fa79a48ac1c7466d8c2e19b23aac0d501ae190a333c6c31fe64ac44b74633812248d22cdc03106b209b47e8454185ae48ac14845218dca506227dd2211b69130600b84af8046002a21ac5d108a617221fcc617117a2ac43338836878f55cc134c7d30649079e8a583f68017079c005826901560e9c371833b089e45841fd426983ce09a4102800b0d7220843ff877b0c224704858941308c6128419c8e4910ae0a7411a8d4923da0862134c1e700161ac485891c1094209a42808d5b09b2392442b80c522b509a68588da3024a02aca2f93d507b2066c95a8441114203067b88e8d03d23c8c77581bd1a7d002e0f383a70d62002c06086090dc619dc2698609035e1c7c9aa9353090e4ad484790b509fd030600581e7035e1ae440f9079104209a428080c10912121c0e3c4a1235d03060f3800b04121ae4410881f20f209a4280871f035e069c097811f0a42082c36381c7018223c449b87af297a0f1c21a84af09b2377c24143c7a45a50d427f43318a724012134c77b0fb62a941348e111afe2c12134caa528a508ce2a080808017002c0f3823304d2140428283a7025e53143718331089e020427d42698d7220841e383b10ef61a3c55283d104d2185ca2942338d1e079c00585010a0a0e9c09794c50d66208483f84c104661b8c198844f01020d041fc843992361d52119c00b03ce14042c095590a0a04bc35885f90466285c88c859b01021364232863329ae52f421c42338d1e08cc359459b8d021a243428a172232136404094f10c65002e00581e7074e1e3c371859a8fb708643fc8b6b16aa463c593478f8d72002c1e3c68f046709a4410877b03ce0e9c55294530c2e1e3a0e3c6b9104241fc40f868f07b213040e385831d0a2a941e341c7927a39745528b7680171ac40f3800b1c5a4ad2005cb010d621a3c899800b03ce531408f812f11e209a46e28235038e1a0c95a87db07ae0c14119803708563e123edc6b10d1e1acc410826903ce0e9ca62800b1b8a071c95a950d1602207c83c87ff0ef644cc0f083b103b24f040db87db0d960fac43c846308f635247b182b3117a514a43cc48108b240a23edc68f04d2079c1d3853121f61f6a0e3c8f1023e2c040e388bf0f5f450434541c78b92174422992b48017285c0f383a7278e071c371844f0682002a0e3c3b10f5e1a3c3598a8107b23a6c34786b3104241fc0e384c08f5f04940f3431b835e)))) (q (q (ReplayFast.packedGroup 6 0x469475e84ad04ee01b47398f2f17be1b4c71d406d94763a2c774920f00d904de13a82850502215c30885150d4e1224060c04d02d604d2034c0690182011c28a86a70d821b2c4cf40c18a2a1a9c36086cb04e209b402f80c114da0a6c1a3810522010306138826d00be1a9c36086cb14da2592034c27104da0aa413a85f90d4e0a04142828700be04dc35f816b187218e40cd86a70aa21c840cb868b06920e041c281c300d206d4368847d08fe0304a9f83650ef241e44f981ef0aa218e44188a3b0abe55ec8ce8c7680d31c842a8863903be520ca38907b1c762e0c0e481f9048a0d943bc907900d207be1ed8835201101a62a8929b03de39547578a3b00d2109a122c55124964bdc1ed900883bf154431c8483143e0e720e1c5510c724e7c0d791af087a0e720cbc8f51406520c01283d3280505ae1ad90d2826f09c413682a904ea17e43538285050e017c76a843b0afe18e4345887d009a37ec5018b8329062d0455780ad062a29da060c21925ee207202fc0070182017c2f784410b020f641b985d71d6638b431c810728fa3ef480b90371fb60cf43a986f50dee1dd409b82891ff2365422d902e826f3a3401f8414820f4f5c21640c1800e0304143827f28f90306003805f0bde11042c0947d1d1a405c13e803f1ff203a403887090dee105202fc0072ad61452003c245000e01e402f90a304ea21f448d405f848a001c03c814f00be0ccc1a08283051e03041c683cb026e047c083832515220fa41f2832d068215449e9886b036e115431c847d096904de1f483cb051204d46c28665006209dc3db855120663d3c7758f7127da067453940c1851201942208137004a219c08794e301ae424c22a80c119a228ec347872c81833eec7cf9035203e142480a405f848a38b4122800700fe030408f805f08be0a4c0f683cb004a26441e480db07b205ac15887db131610a422d93cd0c72258c255847527a63ef48198ff91e463d0481782eb164105ae060805f048a001c0a7845f052608d40f683cb004a204434681070aa20dbc35a848b2065030602f8245000e053c22f8293046a07b41e58d8504ee154495283ed2065017e122800700fe01e4136827100be0f2c1c083890ab6036c3459553023e00dc43a845b0cde38b431c84b5020e154202fc27f050e09b4a9580e102d6030444288bf034e06bc22d845504ee08a42a8805e818303841438271084642a4a93852b01820fec320845b206640dc7fc902f0c8e2952060c2292a59001e12280070d5609d455285e50b360ccc14b8c3304b5001e06081c3068209140a78007079600940cb811f03be0a2c083819b07d20f2c1ec855120f612ca0efc1c3048a0304003814f06820f2c0cb811f004a0a5c08383eb210e0c941f4832d0682154483d945f10d611f422988a0832f361413b83e706dd001e19f834106660c340a78441071a05ac0128867021e035c0ef9093032e32043658253281a12dc226800706de44f452a42538882114c0038cd1199629540d1c68f0c362172003ce8b1ede3eec81a901f01ce001a0cbc0d71daa4b1c09a8051052e473c22c84828183070c13e828504da0cb4199824504520304097811f006e065c1e58381071208346524197825e047c01b83410882065c06b81b9040a320484986cb009e15448058f711d1a3f6c7d09033206e0bb40738089007a127c7364197825e047c01b832d067e0c9401284292806258c48f846081830cb419f8333258e03041e593bc81830cfc19992c708820f64129819710ce3dc406081a31dd5065e0cb952c84a71c94a964217a94e27c20e1c245029e0b1c14c85f5052208d410b83cb07920ec42208025099a070c08383730aa2094c39e868f0d6a122e70792f683870094392820b035e09dc06d85510916070c28d83ed19a1146e7458fbb1fee3ba417280e9010a5232266c2351b0a09dc1d892a5220a0fb6665926d0df10b1e10b855b07120e0413683cb048a0f641638aff07da066c1d3812f023e00dc43a866f25e20a6c2308a6d27c2457c29481ab0967070c49681ee87db085c1c4838117fd094e2a88cd11e5e094a1f3c68f102d0b1e10b8389070209b41e583c9048a0fb41f3907d058d0dbe31c855119a2146a163d0f514da0a6c5ff812f0416047c06d90a108b237e210bc0e1265e0914259940301c20dbc26681cf105e0a6c10b82c72a59085e25980d7110a03841588ed5042e39840ea81b9202e402c7fc8e8d204240cc775804301d20b9c24d80ba905f03844428ab52a56053c1409187009a25449d0868d254a205e87d929e899b09141b783a504e254ac07084cd105e06bc40b82da905f42a476a882f042e1182266c281230e06bc854884486df54ac07090f506de035c44281cf03aa3b546ef848686df038487a82712a560dba259c16b01c1099e259826687ab3ed424d8fba848b145401cc6a721de4b4426683cb048a00e431c8c851a360f52390c5510c7230bc5ef903487ab1a9c1c990ef25a218e43708fe32846066c2cd83d91b0630e41ea85511b5e070c0f78a3b1996295430d957a83df3a2c80a8f6f1e5e369a01cd0ef25a218e468d82450d4e13341e592d1190a0e4c1ad834921de07bc0ca85510762426c1ec89b3067e0fa414792c7026a00e439092f706ca437441a472183863a2c7b7920f1e5e1c824d9c2451366508c06384cd0796) (q (ReplayFast.packedGroup 6 0xe8668c85d702622fa49008779236a41e43bf87e30dc614c46828d2f2afa0a841d085391ab9090e68c85d7136214c468281ef048517a631c8fdc83db48ac1a986dd0446489c3c793cd0d5a07b22ebcafd0a6a34622e5c02317d1141e283805c8b2340d45598f248aff374c2ca455b804608622aac4031b6e4d3404c451b894a4632284cb9d17b20c54587438b803e51920a2c1450715002e624800b1875133647d8db2896b00dc43e937c884b0cac21290190b463eca259c5e90a29122e35d8218865308d4538417d82fa0ca46bf8cc488eb436c900442d8a0a034a194c3290a2228da194c32902f90dee34d837b274a439a213c34b077e4cc2194ccaf069a0ca42818c0f1c82034a194c32916960d3465783ed18ae55ac65b933719810ca6657832929f21b842134329a17e0d3465781610652109e62b83ed83f6095c1f4c50301a50ca665b8cc11c0e08d4194425790a24d9a0bec0231769034e213842d07d2312c1a0817d192a1b8c82e80d307da383412b95010bd615bc59f83bb11010fb61f6842c81a70fa4625842d02fa3254863812302fa325421683e91896431c6f88c030696034c64b8b3f193215c431282a108630f0c9f7442d81a60fa4625817d192a325c64d861b085a10c459f8c990ae20d3415093ef078655ac60144558c72388a218c3e9189610b4370817d192a2b3c4e48c910a62324a216cc9b193a034c64b90ed103e41e441386ff1b9a324a1f6c17d24e232521f4c0d321ae0ee41f4955f0dad0fa60698c970c4a32620bec17d07da08ec1f443ed81a6325c0be842919360fb459f44298772557c8bb43ed926a24e40698c9721ae05f41778c9d21de033c60183eb8c260fb2177c3b92b0e46f496483d1220a1bf407681c105de186c929417d869a034c86b8c97127224d4625817d193a1ad48eb92c91042209c11a8b3f0f221bfc1d28183193649a4a9984be830745ac30d864907a2221c6e0417d869a034c64b86e102fa326c30d908504762cfc6a58e4d06e905f60be823b030505f68f6877f0fbe05f20c1c123167d05f6069899b192d05362f98d7302fa0882091c5f30b85034e0c180d325a2312a069c183029a048c069893b0852300c01182750bc60faa214c0d30c260fb4213c02317510fb620a91c28307048c64d83ed0562034c3098939126a32743478dc107a2401435a82e7039a209c37f864907724dfa091c3ed029a325406986131932060c64e868f02460f4435a823510421ffc99d829d097e0ee4625418387da0cdc069863707da324c29a8abd075a02ac47681831c910fb60a68c9501a6184c59f8023175208ec1f68c032a72312c25792d119390fb659f80231752053464a80d3127609d49648c9d0bc643bc1f5cd9102eb1444002414d97ee460c59f85d31936053464e92d11896300c2ec85750b220c540118ba9046a29920a6cc03004656648f08ba881a7008c5d4814d193a034c0918c9525ca43dc6014123a1023262069c14d193a32640118ba9046a566464a823b167e43b441088270ffe1bfc30881750bbe326c30b86490246034c9bd4175993a566464a84c104ea1aac88985cb28b21dc48d883f2829b32640118ba912764b4462583ed07d6326c30b814d046a05d46018423a63a105639a883682eb1a8c2f182752226001414b85c902ea26420a6d2d118961a8c2f18023175224eca9c8c0304ea444c7d180050b92053459343eb87da325496880231752033c59f823b07d50fb69688c4b0d46178c64c8023175215d48c192e50b922cfc601825d06960efc85e83e70f0e326c3bd91db046a08ec9208c9487d72cfc62583e9a77e32621f3c69b2b7a0dea1e3cb8504762c6a1cec01b13990e4e0d883ae870b1e0c900433587723162196c3b9172d0bb629f8f9085d70f0c59542cd85ca44ba165c161288e2c0c63a42c795da07cc2aa8c7885071304355825284fb35ac728425389821ac43048253282623c2129c5df04ea4fec304812f024a094c23284550465094e09785df04ea4fec30494130d16241c40484090497103c21992b4848b3a1c74585231cc90906111802304b507be0559579049635da0efc23b00462e520e4c2a113e1070e2d88dc8832f45f48ac84e90936533c3de416b807e01bc00480e71eb104de9cf91ae818310f421d80c729f502967718e5b088a3b82036ced5087501a676a813510fa327a002c0050a2a1a9c87780691a5a178c48d86891c62516496e843128cd01a6002851500be01a40248081018625f41e3406980be001428a80690d4e166c877806d014a30e4a0c86cb0d7e0a6414b83350596216c553872080db017c00285150d4e01b476a80a50182262c3d98c9e8183145414b82910d7e184483e82cd243d0296353859b21de29b41488ad724360f1a036c6a710ce0e341c994d321e614aa034c43d01b2035c1e983c6800b00148778514800b01a428a86a704da017c308806d0d821b340528005050609fc12040a58c221454353812f023e00dc85894831baa37f2002c2750a2a01b435386c10d9a09c402f80052906009405287b302d502963088275014a030442d40059daa10ec10885150d4e1844244804d026a043c9d0940327fa0012036c2750a2a1a9c138805f050e0a1414088571daa10ec09b948327c20094036804d10fa05ae1e9839080db009442b82110c220ac416f82d51032) (ReplayFast.packedGroup 6 0x1c3c0c4c1c301864734374848d20b237942718f0f02c2009208acf57010a03e47dc849103860374077c8950311026e042805b01f23ee424881c301ba0ba432384c901de1f2c3e48f5719f61f04a6f882d01f6072c7d88f371cea3c3c01d811480ff03cc73a80f91f723eec0e18fb3092253f2001c0f91f723eec24880031d8e03cc73a84950f9a1ba403f40039f7603e47dc849100061c743e3849480073eec00185471f6e102405f809b1cea03f47d782e31f5a42d44608f8928f6088cac545ab8dd236d22a3c0f91f7212440e180c3092a1f343e586e90e7633ec2a38faf01ee040407e8ec71cea37940b0956909f200922a3c0f91f720b9c7d885471d8e3ecc3a3884b0a2e148c0cd958d1e6d151e0798e7501f23ee403fc3b71f65000e07c8fb91f76124403f8ec701e603d424a8e7500aa3d5c07c8fb90922070c06e87c9000620b40b095691e6e13e49ec4495838603e47dc80dd0985000e02a87cd0f921ba444a800300dd01fe07c8fb91f7612440e180dd010a01fc78780570396425203fc0f91f723eec24881c300fe3d5c07d894d1ce9109673a809b807603e47dc8491038610fa03fc08501f23ee47dd84910386031421284e3092a225402a80011cea03f47d7807f1f6e026c263c2b10572126615a8f891aaa3eb203fc0551cea01fc3b84495838603e47dc80dd031110967dd81c1010a03e47dc84910386037484a81c300aa39d403f84f912690c0602b8f0e85ff12147db41c39f7a0c0422080f91f72031c21281c30b6213e427887bd1ace3c3c7dd80fd01e603ec42780571f5e3b1c7ab81970e26225417182ff1f5910967df8fb3084a3eec07c8fb9092603742248e7501fa03cc07d8faf1d8e3d5c32381970ac2131a212c0f91f72124c180844101ba031c061949d09e23ecc7db84370892022c01980211cea429c07e80f31ed63d5c7d78ec71e1e065c1748057037a477a180c0f91f723ed42218fb285a70c042d58eda832f23041468f8881f303e407f8ec71cea109430e82d31f7e03fc06380c5032e38bc7de865329e912160cd819d1e6e04446d5419785a63efc07f81031eae041424a8197089a12647db84851f7613c40e18298893304140818f5701fe0b4c7df8495032e113420487c3053112160818f5705a63efc24a80dd01f23b1c07f8e75084a1c343a5870700aa030c6ee848503fa066c0ce8d851e6d12160828faf084a03fc73a80f91d8e0c3c2424495838206fc0de8fbb1f623c3c27a9076832f3ed4386874b0e0e45f421282d31f7e03fc73a805502063d5c07c8ec7020a3ebc06e80c3032e12541ea8fb70932138c27a8f0f174618ec79b4499a0ee2f047d88f3707b620ca0cbc70722b202145688fb10932138c83b8fbb032e3c3c0b78024884b03fc73a80f91d8e00ec08180c302c255a401284e309f213d47da83d5084a53fc383915909330cac7d9442581fe040cab480c302c2009427c8e2e85a703fc73a80f91d8e00ec08180dd084a3eec1698e2f093201bc24ec161248a55a224cc2d31f6a12742128fbb020a3ebc17480ff1cea015407c8ec7010a040c7ab80dd0e0e200c3e081bb1e6d0b4e2128fbb020a3ebc17480ff1cea015407c8ec70076040c7ab84f1089a0b4c3b88fb70932151c79b88030c3910960828faf05d2184c07f8e7500aa03e4763803b010a040c7ab80dd0186127c0e08d9d239a1ba47de8459084a38bc89182d381fe040c06380c302c20b4cab444259cea37940b09569004a138c27c84251f69200e3848cfb0e0e04147d782e901fe39d402a80f91d8e00ec04281031eae03744018ad10f823ec40de8f0f022b045404c819b1bb1200e24c8fb70a4e42aa3edd3a113591ef673a8fb908923eca3b5c2d92ad119ce2b580ab091212dc6b0439b8542185c1cd93ef0f3219cc41f88bc85770aec70d876a8cbb185c32e92e88b0b1a7c30a856b0786244489b86d7156241fc41c883b0b0a1fb437f92611b411ee631c90368b3b167402e47b7a5a2048c78e863912651dd689e85630f710ece1d982128ebf4ebc01b473d869a0ee431285711bae4fbc41b87912a32488a396c61710ae392411a829d2a0645ec83988008b8b15ac8bd867527dd0bf639082fd0b891c8642b88f31c911bf61dc82128df31a6c1e188028dcf510c123947c8db34fa43f445bd84a216f4a3e42c7858e49ea165c2cb14f916f630786d9032216f236cc5ed1d6609442e5c11b0a2916f62bf86d0872b21f41ca457f8cfe1a1434382510afd167ea6f8188870b392c8864213a4021de43bd91b50f3e167c57d41ef8b9607bc644835f0db20c34109939b053a0e147248b7b054234ba109c1ef19120ee41098afb0f321e443cf85bd1a31084e11a86d9053a0acc5bd821306be0e1236cc1ef19120ee437383dc8b7b07bc644883f26ce339c1dc90e50a0a298a1c2c1ef19120ee45f48afd10820e14531883f0a0a16f436c45d78bae1b9e6bd879e8baf4f1490c81e5061a333442b817f22d1147637186e687434e548b641ef83de175a121c52f218d07be1d08243136234640f7875e8487349437c8d2f0ad6090c62183512afa1a6c1e186d7106e1e443ff874126f6118c28e8d05246e14b237ccd19074238f43af4243848604942eb424384860e865bd83a11a32175c0988be924021dfc3f183a70a62341436195851a5e1c8c69891671a49))) (q (q (ReplayFast.packedGroup 6 0x1fe0018ec700ca079424e9569021e05848d085b309c63ed41ea8e2f1f6601f620081490841003e3888db4800701940f2849d1f760704ab4810f01ce01540b0800303ba075c79b800f234216cc1ea8fb509c6021c7d880d5009a0234020822f006e0ffc7178421239a47541738faf058a0aa2007c1d71e6e07747d880d506b2003c020c3991f59003e8fb82a88007013404686890d061274ab481611bc21dac00a838306b20e5427184f91f621fbc1ff8fb507aa3cdc0438e2f08424734a7391d51f5a0bd4a398fbe800302fc06180030d06026c0008ec701e601040cd800f02c21dac1a9804d00d1003e0008ec701e639d402a80f71f5e003c7dd809b1eae070407c8fb90ac201fc2488003038603740618dcf0e0e1c34388874b0f8e36bc10187571e6e0c4c416404180023b1c0798e75013603e40e180410e921ba403e816b1f6501f600180011d8e03cc73a80f71f5e03e47dc800f1f76124404d8f57038201043a581731f5a08bc03e8117018603140b0876b06a6013415480a1026901060008ec700fa03dc7d780f3001e3eec04d8f57038203e47dc856100060374061895f03fe0f6c0b08fb107061daa000c00f1f76026c7ab80f91f72158424881c301ba021426187cb0f921f3c67d874b01de257c04c8001008200ec44a8f891cea0a247d7830f013903be04d8f5700fe030c0cd819d0229026e06180c5018e2114763800f1f76026c077407f801e145c295807f0336000c061876480ff01fc007809a80ff03d47ab807f1d8e003c0778fba81eb01fc76380f91f72003c7dd8491038603742b08fb3269e212a03fc0f91f72003c7dd84910006037406180f301ee03d473a8faf1eae01542b0807d00fe3ec407083db05ce257c3a2892729bd01fe08b81c11dea0e0c27181570a9605843e8874d03fd01f607c8fb9001e3eec07a8f570ac203cc06e8f0f2ad2555c3a486e9032d003e00181c301f23ee40ca807f1eae06fc7d9807d1cea088c0b5803f0e0e1c2437d8cfb02323cdc007884b0de2042c763400f832a154c07e8ec700fe013400181131f6601f41118189038603e473a816b0e0e1e9c0a28fb9017e145c3a38fb7081221fc007813482333ecc0e180f900fe01f41118e7502d61c1c3d3814500063ee4061811903261ccc0e540fd9f66070c07c807f00fa088c73a816b0e0e1e9c0a28f5700063ee4061819d090a3cdc7db81190326145c3a3407d828a01fc7ab8003018603cc763807d033a1d9479b407d9f6603e47dc80f31d8e0514001819500fe3d5c0df884b0e261bec03e8ef529a6154c78789491e6d01f607c8fb901e63b1c7d9884b0e321d2c07e8faf028a000c0ca807f1eae06fc3448683038603740618de11f62038417183db00fa2ab40fe8015135e3c3c0a08a96828b01fc07c8145031603cca4391008317051479b819b1f66000c0ca807f1eae06fc0e180f91f7239d4111816b007e1fc438386f11d8e1bec085c0f71f5e0f6c2a98fb10a2e3bd40c5810b1e1d05160cd8fb301f23ee40a28e7504461fc40518ec6828b066c7d98003032a01fc7ab81bf0d121a0c0e180f91f7203740618de101fa03cc7d78ec70086212c0dd87190e361c743a587770f8e41b47df81451f620f6c173820103fa0c840b084bb002a0c0405d42e39f5e3d5c7d880e1253106fe0df81bd1f623bd4787422380fe065400186890d06030c6f08161002a55a203fc0c3018a031c4228ec701f639d405f88551f5e000c03f82b105720ad47c48fad044a0aa20e5c517039506ee0018683018a0ac415a81ba83971d1c7db4195839606542788fb4832b3ecc0798ec7008603e47dc84e31c661ed439d8cfb0329072e2718fb301f23ee473a84f11f6a00fc23641bb8e563eb20cbce750386373a0cac0f31d8e03ec7ab80dd018602640e5819b033a145c08ac1951e6d000e00181151f6a06ec76382231f66065c169c45f1f79065e07c8fb901fa3ebc0e182d31f7e191c836817d0f9619ac67d819685a7016c07c8fb9091e0b8c7d882d322710b8e07d8f5701fa3ebc0428ad10e26065c7de42d38802070c28b82d31e6e149c7db89b709c64c22169c0fb1eae070c06e819d2895088e0dd8ec7022a3ed473a80f91f72123c0e180dd1b6a00ec384871119f61f1c04c85350985072e06e80c301323cb417f41bb8006045407980f5093a3ecc0c4c0f71f5e03cc73a80f91f723ed424781c301ba031c062803f031234f403785990e0e1c4437487c703761914323863d1f7d06ee07c8fb922b238cc27180f51eae03dc7d7848f00b6070c06e8de1098a3edc5e08f37010e06ec56894cd28b63ec47df82d31f59062607980f7053104566f080c700063ef427884530b6a3602001c09b0005040622984f70b59026e7dd80c3018a031c07c8fb90ac23d5c4228ec702023ebc26380c3018a031c07c8fb90ac23d5c4228ec701f639d403fc1c309f602ba001cfbb00063ed403f8ec701363d5c077c0fb0849026e042805b01f23ee424881c301ba03bc04d80f91f72124408a8e7501fa3ebc1718fad092a1f2c67d88c111e63e2208ac0f91f7212440e180dd0e1e01940f281c301f23ee406191cd0dd237940b09569004a138c7198fb281373efc04d8faf01fa39d40808f5700b6070c07c8fb9022a072c3ab87cd0c6206220e5c09b1f5e03f473a80f91f7212440e180dd0c3e) (ReplayFast.packedGroup 6 0x32c066864282270ee459e410b83be30f2080c5051da903f630b86110ce503e63dd82da81ef074c594949117ad03d6aa3821881df3894075c6811b6503a60c38db281cf12f49c640e59b86086206fc41f21da20843ff907f0432037c5f084c11cba382481f8b1505424d846a4919b0c561894201827517b214c423387c51ea6000206fc8f904c234ec11a88bb162a43b440f907910421ffc3c8876904322f64a8782a10a622e4c15f8bcf012a1b0c0289579038a241c5f340118c2e004205cc04d022206ac09a4013817218945008013140e0a0c05040138d9a004a05cc0a10d921b341d3941913ea277415080af8772171204ec3d90137005c1b9821913ea1a3c8768821104e207c83f87ff0fc241e404e89ff1c1215ac04d8a010c4a42e46eb92750b4a4964881849b080e146488e409b8432026c4ee90ed104241fc4fa80170ffe207c83c809d13fe38242b5892f140a005c35590ed104227d43ff881f20f202744ff825301434a344e2409d813a280497286131945027610c927524b214e423185190a5227ea04dc2b121da20ac3d2881f20f21a3c10c89f5109a21241dc9587194640ac90c88bd038218ac31682a681332b6420d8aca812f1a443cd85a6811b00d4010825a80ff210c747407d83a65242038c5710c4a0192037d3d5289e14aa032c2a106a210c2020d3b11ec900fe36f80138bbe38fa004c0230269000e0bd9422800301047dc8fb30002000c1698e7480070194001803f00121c2437b881500e23ed2000c0411f723ecc0328003000214140bd8e75007e002438486f7102a104c7da84030ee23eda000c0411f723ecc0328003000228bca118e75007e0024383870922fa1bdc40a84131f6a004c2018fb70ee2527427184f91f76150c0a38f0e80cb000422184491f6a068473a40418082000c0008de11b4639d47d9803f00fe019403e8fb51c5e20543d887111bca01bc76380e901723eba03ec44d094646bc304844f036241341088265039e074c02e83fb0a563b5487a921e80cb3ecc6d18e75000600046f08f5701ce01f40328e2f1f7a128c26c865b0ca6198c7df8faf05d2023427184f1020206447dd849f012e13e479b8de31e1d025e1b581ad29a603841d7408d8a2a176ca38407f9f66368c73a800102f214142878f5700fa38bc7de84a3223651c2020c04102f201fa020c04100ff3d5c0008da31cea3ecc073806500fa38bc7de84a30cc2136203ec0e700ca00fc001806f0e0e1c248be86f7102a104c7da83ff0026128c21b84e309f21fd47874065807e000c220844d00de3ed403f870880830264a6486cd0d96378402090c5235d010625083a32151000e0468ec7012e39d40328fb900063d5c0b080010082083c13281d11f763c3c04d8441089a3ed41ea8fb309d201f204dc0971cea000c7ab800102c201947dc8041041e074c1088b29011a3b1c6f094830c120fec1f78faf013602bc46084988137000c7ab800102c201947dc8041041e074c7d882111bc2025c73a94830c120fbc7d782e704ca3eec0dc808d1d8e037c02a80850e261f0424f8fbd22163efa020c19b00063d5c0328fb9011a3b1c04b8e750076037c6f081a703623cdc7d990c50082110440d4041811a3b1c04b8e750076037c0328fb90002425c26c8fbb0942010204cc4591f79025e0328da31f7102360018f57035e000c7ab81610002083c04b8e7500aa01947dc8fb300063d5c0b08de10372073c0ea81d31e6e3eec7d8808701723ebc23d80e905ce3edc201849709fa36da032c099011a3ed402d806500063d5c0b08001041e08440dc81cf03aa074c1ec8f371f763ec4043809b238a199415884eb1f5d026e0468fb500063d5c00081610132083c0e88f0f03aa3eec27481cf1e6e021c0e98fb1037242a41088b29091e016c03284b71bc239d458c80eb21ea0b3c1fd8faf03020b9c7df91d50c8247348e5409980ca000c0d78f56812f05841698046811b019425b80031eae058400081af04ca023420484a9041e073c6ef408d87e643d2038c4531f7901967d98ec701ca058400080650882110c2248fb51cea3ef41468081051e3e240108faf057223043e1871b1f7e1ddc174831e80cb3b1c25b8065011a282473a804300063d5c03883b7087e1c2467d85351095003e3d8800e811b019473a8faf1d8e16ac38b87cd015e230483682b1056a3e247df83031f59019676380650042012c7c48fbd0086117c1478faf11821c5c38e87ad0f8e41b47df87c3102a3ed2032c16100c901c624984911f7e226c7dd400382c2000c73a804900cb00041698080800707940b080652ad2043c24e8fbb000601c427c85b302b24f6448d80d71e6e287c21e8fb31f6e113429187fb1f7101c60328fb31c5e3ed401f80e700fe1c24038407f8dee2052020c5551f6d000e03281e5093a3eec0e09569021e039c02a816100023784341868900063b1c042803b00fe0e0c1ac83531f623ecc04680991f6a0f5404d80411e6e023c8988d3703ae4f64294819b0586247c2718097135a3ee45d285be80833eec0e080e7033a010204dc0d505c200548ea84e3239a0caa020cfb1007601540208097810a0aa4a3982b11f7e025c17a91de813313e49ec8f37033a15547db8a1f0ee210d4a398040811b3ecc01d8065088238bc22484f90ee23ee457c93d91f6e3b5479b819b0aa9)) (q (ReplayFast.packedGroup 6 0x3f6a111d1ed286208d42b38d3a838b35fc6618cb124021dfc3bc85310fc641e46539497038a07ba107ccb1159631640fa8256839f00e40e780e92095080e1d3892a839f17ac2f685d902fa304460590ed22d6209c37f81ce83ff03c4248859e839f4b7c2ae8c068073080c01c8d7f197100e60e78c51007243bc60482231951073e01c81ff024607fc01c86e319721a3c35a91d7039e208411a8791246612fa0ffc039168a07fc65c816d0d1e1ad48eb8821046a1ffc5f98cb31f9232d20ffcb4503fe302465a80710fad07fe8778039995200e42818cb90d1e05f435a881f20f2209c37f865d196900e60be80d30d3200e465c86b5103e41e465486eb196900e66a286c3041e30240ff8c5100ba251c28880388487387c002420f99520f0c1b99559197207fc628805d175e0d2c107422380462ebc1a583bf041f140c06989950a2228c2101c023175d07fe0118ca9175e05f41a683b90a6a2b0c1098b45073632d20e7c3b11a9506760c18bdb00da04745ec80f524e22f4c60d81ce830701b408e8bd9024603d208ec21900da03d40c18bdb023a2f4c6f680fd253d060e08e8bd301ea01b41d28182823b03d48c18bd5023a01b407a923b2ad60a746a68bda823b01b407a811d17a606745ed918324760ef45ea419d81ea04740ce41bf866648ec1289436823b2e2c08e8bbb0d4203d430883c307f1047603684af03fd01b610c81d717b2185c07a8611173a01b45ea918317a603f40df8191023a07fe2818bda83af075c5ed801700da2f545ce88e503fe4a7c3618ff32562561c4b78e9883ff03d445d828317a5075e036803f17a901b607a81d700da2f6c876882b0f4a207c83c8b9d0562237c47193e507a243f43178631278a526c90c41d780da2f6c876881f20f2075a0cecde717a501b62cc8b9d01ea06745e9850d175a22ec2818bbb083601b20cec50d033a2f645d681c303af4f948bb41c38ad2186c41b8839107641fc3f686ff127a36a42218648833b14342f98503175a2eec20d8599033901b6288806c833b067428889fc82eb17542c940f583862f6410c80f517b605d45c581ff02ea2e2c0eb8bd303862f64587821917aa185437c4201877e4dba0bac0f517b6070c1008bd904322f5430a81d70f7217dc31c85030c2a2f6c71188e502e9080607a8bdb0a1a03d45ed81d70a22552c36288e50361075e07a8bdb03ae08046cf8b8a840308640e18bd901ea2f6c0eb81ffa5a214249328b9c83af03d45ed85ed17aa070c5ec8219039718543dc41c383862f5407a803f17b5070e10c80f517b62c3c8778071171503d60e18bd50d222c3c0e58bd90d6a20843ff80f48397072c0eb41fd8386073a0e5c6b103862f5434888e50d6a20843ff81e503962f4a0f2c6070485070ea4b8bd30386075a0efc3c30735075e587821905421a3c94f81d717a61ad4a4c934b1041075e587929f04320a84a4c846321da20843ff8d7524b22f642e98bd4839f2f548768821104e207c37f90790ffe073c5458533178e1b6410c41cfa4da08d40e580ab017a2fac5ec41cb961e14dc10c41c3a1da20843ff91ef161e0a0c5ec81c1a2ce08620dfc1bf19462f6a0dfcbbb0d324a7c1ec86450a1a06fc0e085fd08c614a429c93090daa425c41b883b21861bfc5e9897f0c96184428441c18d320f643f1883b27ca1b5a0dfc56b0ae22f4c96a8bd48377459c11d955a8363140c00241a1927a41fc40787eb20f2186c8bb84e523464494948864a833b058481080c128e22b520cbc7350f0d062e7bf8f79088a39ba0c4c5ef01d1042e0858b2a82f3143c286817904aa143c0bc850d0316008c0098501148a29640c4860b0a7e1bf451686e31a86117c22d95368313143c28681790a02062c011886d0312065c5168013042e386c41c8a4526ce29620cbca59032714c4ac28a4e8317062c0bc850f0a1a21b40c98a5f04c20656306912a8327143c28685010316064c0bc8a4514b2299c2b58a69049a1a643758e4f106e118c3ff91c10392540a0c9c1790a1e14342808a450a7e29620c5c1790a1e143412a41898c0e14ba0bcc50f01cf008c07341738046004a0b5c68f0d66207c83c88270dfe1972073cd7f002502868c386e4813b14d44e7409b8a5601448ff40138026281404e89f713fa026c4fc94450d32039c10c409b8a06281c0098a05013605cc4ff409d802628142868a07013605ac4ff4013814205e4286818b13ee27fc04e801282f3281c04d89ff0ba62804876881f20f205e4a2287e90431004e22094450c12062410c818b13fe004c47687dd0aa204bc119875c8317179c0744189940e431c04d89fe80db01b41088e991ed105e64fe809d13fe140428190c70839027604d8503140d026e358809b0d6213040bc8a01043215ac04e8a0522aa08d45f9409d813a27740c3c3a50432060e308811c813b1ac4158809c8137026c50341798432281c0bc89f50c4a328a0bcca0721fe209c37f88210ffe08642b58691210608d41ec884d1092027431282b10bfe0a7425f81831409027650389dd013a27d425790ed104241fc3ff82190ad6382411a892f140a2fcc29b8a00813b027450341738d72209c37f860d292e122c500416ba5b6280434886b3104e1bfc306848a82af165c2c78577048d05261848396828f017410c414580462eda08cc6250431045e2bb8594822b) (ReplayFast.packedGroup 6 0x50f402380c1020e0a141ed83c301c6408c9e8900281c722bc32284191ff23bac7ed8f23027a038a142c0471101081602380c1020e0a14102888116390a1602388811649081602381071102454c58d4191a69243bc2f98221295e0d04371834508b619c42f88aff2a56285c48e41078452041a07cc53510e50286900819c80e70ce41064057801201cc02b83ce80e703e402bc6110a0201cc28e80571d5202ac05040f9832214042828057025e03e403981310a06002400b93b120023a041028449088a401c80184a309ee13c4ab18ddf238108160688c59196230442138bb681f345e404080f3036d01ce2818057001201cc00b93b10b9d01ce36186850cfe01cc56493cf040a1c7c70140738d860c5a02bc5030262047c097808f0a0a140400480570d5225140398db10a764a241ae8225119501ce0c880090356069c02b8073002e0f3c07c93b11c2d03e6047812f023e2514354813103560024944835d044a4b0a039c0e115fe03e202bc073034e06ac097850500124f540478501056218e416f828505b636c481b8f231dd63fe47b89017205e015c0de82e921a90b6e1428073034e141400493d50a020f3416d428580e6069c0d5811f0a0200240c89483050a4434724907d0f76101a1e6c501011e01cc56a82dfa5f617e216dc63919160342142c1050c22216a050c85b216101ce19b860b0356064416f811f041a0b6c0508009079a01cc36f86c5046a0f34097811f011e00dc098817f05090d666008a1b03f630d2142c017053a52f4a3993b126a210748064073a1120b4c03940a19c7a1b8c19d80a0841b48e416f40a1a7e63dea020c3cf0081002628085050012028428183590d5a0a1416e83ef0806078c106851d051317e414444038d8a25eca59853a87df0b741428505001202841ac86ad054e398c84f924923810a26144841085bb0a14282800901420d6416e83ef1cc6008caa943ef8d5a0a9e153853a85bb0a14282805d05ba1b144bd8d4b00fa14ea16ec50501420d64aa98e62850b0024127827519be0a140c8861106b224dc39888790cbe37da142c0090a0a014414282dd005e00cc29d828d04fe234216ec2dd018e371c29d42f7a84614ea16ec6c30d0a1ab49e4913509fe0e1c29d828d0b990a1600483590d5a13e4a26853a8013141428086110012007c0c8804d1165002605083590d5a0a1473182dd001208ac5fc400980120d6414289911cc50b7614283590d5a19bc01191c11da90a160c8822d0a750026004812f032208b405586ad0322495c16f82f70a765022004d267100e054c00440a18afe183c281819104a20a1498590a5009a0282142c3590afe398c2bb81910c1e094416e89c702a6362c66f90a507de0a14a3e43ef84a215e49e695b886b30d4c1ac835b07de1844a0984130a0a00dc09a840923810fbe28283ef06b60d641a986890c22504c2098037026a103c5648473080510760f78d5702310fbe1ac83ef0827064430880a900a222ca1f7c68703220fbc83e44118bf2335a1fcc36305510fc61ac835b006e10cc2e385b719790fbe365819107de21f443c83f108210fbe1a981010d961a1c1fc83ef0a021b8c3568191035e0b6ca0480d9235e42c21fcc5050d9606441088413035e0fe406a815503a64834708838c87f30854ab780c507f1104e28282110d0e1ab44654411a7ee5522203c0e10dc90cd662c8335176e32c40fd877c88070d6ca9193a720f508b60238619010107de0fb822c87ff15dc20743f9a41a0b6a1f9c091011e54b21f6c0e1209a0fd21f5c2051f250f9e062923e868b031406384d7068a4eca1edc62516a90f561728bec877b0e946cb43b7828203421a1c43b087a00d41a143a380462efa1c2c6cd0d9e1b2484483a504210e0e16a922b05290dfe01180de86d7166c12d432b9daa02ca190c02303390c7e96784d1242d0c4e18989c313c207d44f343138caa1624537430f9c120862185d19d1a290c0e3fc879f101e4d7a180c5ed01d10bfe2ea80e885cf008c281850d00090b8e3db920485934b44aa583ce8377070c8bb40d181a228d20bac57502e903460dd85810046004c12982e3143a03442f682e702fa00fc8788a330d02189440982c885cf0d2c1df861724ca0f9c194953885c703440dd92d1037e55ac51982e313c506ee011801301a200e42b581bb05ce0f6437092d102460e9478e8333146618e4617817d07623fec34b8e450f5656448bd80f1122208fc3768791222e0bd6ab0851f0b090b9e06882e7139628741dc8023002600e450e82f502fa185c0dd8f9b061a1cb217aca1d0046004c0dd80d121de033c1f58a0a85cf1a641f441bb8072008c00989e3047606ec9df8a1c8377008c009803905ce06ec0be42e781a24b4451990ef05c701c450540d182e6272c171817d0822272c51c803921da15ac26091552592209c11a89e3075a182c19b80d1254e189451942e3947243b4413881f0dfe41e432e8a2e83ff43b430b9323104e14d41e8900505ce1bfc0ff864885c307ec12b42d38d860e12167d2db17ed0b162bd8ae8858722646e24127a7c6049a154c0df17dd0a9e025830a851311041bf41438d42050a132c9950cf620f2129c03904a6073a01ec03d122a0b32129c1c50bda1444a7c86cb251655ac8ab82ad04ca094c5a18b2d07da278a132ccad146a0fb462a42538542))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec05b89268277022c0448d75100a1e640438d8e81070964a204029805200d6011813b11f900a605b8029010e022c0428ee503563d22014c087005214e40af80351206445c90a917e806b008c0af80290a72021c04480350296232201ac083005214e40af81b3079e18ec0418087010a02246c793ad0772355c3cc86970d363ad411a823b107e224c487847d122600d42ed911e8367021c04481d082bf00a429c8083010e008c0fe81b31146057c49241fd827623320d9c08303fa43bc0d941fd810607f441b90ef006b0ee49b3803483fb021c04481e38f22363a0afc087011222e445381fb275a211c34c850b116100d60438089073e1e443cf87950dde021415e93c507ba07ec4b6850b006900a60af8029035609ba0afc029010602148f382290776478c15581e301aa063c6f586a50d4e1a8c0af8a1f112606ac0fe820d0da63b242d18eee841b3bc477b8eb109d21cba01ac84710a60c544344029810600a415582ad01b200d46ef41b3810e0214044820c8053021c0448f3f005206ca106c9271172264c6c78d59057906ce04480871e8606cc4c786d30c2e189479d899311261b7c16441b3810e02246cd847b0aba3cf2014c08701123cfc01486bf1e8100a63098d9b0052021c044847b1e7a08342b081b31e610836043808b0112249c4c78d8f1c021802041d1c10156083411083ad010a02246af808311da0bf2110c0ab1b36088490e8e48844302ac1388220841b08348dc82731ae2078c13880ab010e021475b8eb90da63ad2139c20d1c9509c605583ad04e2076c0ea81b684e30834055861123e6155a137c08501123b3a110c08501123b5c76986d31da1083605583ad0106184428194b9040a04bc0c78037041a0c340988220816b07ec05a42218276067446682ed11b108160db852b03aa09da0fececd1df6168c77941e39c96479483d40ef8116021404486c3005202ac6af80ef1ad10746452814b8d364eb2077d1e505a5009e0138028816f03bc05b80230a62236c09dcd79229903be05b8997004625cc281895b010e022c0c1914d0f2e1f6429240b7816e008c077814b03a204ec8a687950f3220fc3f18503011602246ba8917231e25a209dc6e10275074604580890306263c8a681919c0235d20a5c5110a061b0c041805e827b144402f40ef827a052c011808b011203bc0c1898f229a1e543f18605007e224a077c6c301de14d41de876f10e503be2f380ee829715b409ec6e101160e9ca42813d132626d40a585070b3a25b493988928297234c8a687950c1a1f8c4ce413d8d860de205bc6c30116022409e889f004623f44dc914d0f2a1f8c6ba8d53137e02dc4d1413d8a6a265a09dc8d3022b2bdc07c41078c1a1dba072c82b0f4a207c83c936726c5014e0118b988097008c0838053009612bc87688210ffe41fc964868f01ca0c3c10c82350b0624bc5498bf30a6e2a3a083c10700a64b24158813103fa43b440f9079104e1bfc41087ff043214c432e853701be0a0c5e5410780a64b24158813103fa43b440f9079104e1bfcac280db81be01d632e821880a701d402992c921da2084413881f0ffe1bfc83c802300da14c45cd82190cba1b6406f82831741014e01192c900a501d602592c900462a0c029c9290339012e96485350641007e0b080530096007c29d80db00ea177c2f5834124d20fec1d3838b14da0a44594827a81b714ec2f583410dc6036c1fd952b210e43d41c58ed514da0a4413880e300be42a48a88cbf1ac5038e00d90e281b714ec03ac609130d014e00f853b0096177c2f583410dc605846b9897b01c20e9c1c5955314da0a44ab2838907021a2a00fc04b0bea0d040b0801f00a6038488c942280a7012c2fa9178803f17d4023839d0682007c06c80d717c9007e14685f5008e2fac1a085df00a6007c1568075073a0a1c06d80e301f70f2462640e381c2052c1c640db8bea011c32986510911014e1ce845d0102030c06380fb01c24f1c455404b8b8604542e9804b005a006ca57825b17e5012e0b0811501c6174c2e1810717e6012c02986350c6e012c13a86ab011a096c1b5887d0afa34fc1ca80db08d21a2a029d2e500a6096a083c11501c60d043718161020e19a4335952b027651542289356820f04541a080e30dc6058431b813b0ce203fc0838e2d26f1041e07181610b86041c1a083d904fe116c023813c81c704542e180e306821b8c14d82991bfe09bc13994af0276362433885c10b76112c0c880e1118e16840e8816109fe12cc53641918a7605844b58d73074e3b543ed413b95fe2ff4a9541158b860d040c8829b04420a64136813b003604542b7825a82770d040c8829904420cbc0f183870712058409d853b0536170c371805f040a15bc334866b011a2bfc081851b1e0213fa102c19104420d0419786e30c86129c9ae41e3868249a407083f325f24a8c3aa88b6827714ec1a086e3068a04ec93483ed0eaa4a8a09dc2050dc6088419785c30682074c0f18d89022a04ea0f1c29907020e2414d8607011a078a0c8ce2d032108161a08d7301c24be495184cf278d06461a081610322371c06280c701fe4eca0c8c161008e170c083834107b204f67fc8eeb1fb63ea43b98cfb11823e82071c34102c243bc9a490f10be6048c3528221032250f410290c902c2011c08380e311022d4a071c0d302c2) (q (ReplayFast.packedGroup 6 0x20843b48023017a00e446a819d161208643f285311756098409782a11a764ad411a888b057e0254abc4145817a00e4018801700ba073c34a86b51042209c40f877b0dfe41e40a290c702fa385403ac0750239051686c87e4817b00c435c88270dfe2084011814502fa05b4308866d04fa32b411a8535017a2b1a0b6c6b9103e41e441386ff00962d2432e8b42828b00c402585810c1205b495b951d050619dc0a2416d8062130435c881f1042008c00480d30d2609f411a816d195a14d44918ac682db1ffc83f903f0ad63a143f24145804600e401888a916122d1c596868f03e100c6018814482b334ec08f824680630d348458acb0062056462c817d0772084c5a6839b19850566785803102fa01745db834d02b22d340b685811986077c129416d969a00c40be8039047647b43bf87e322ce330a0acccb100ba254c2988ca700ae1b0c45d8125000e05b2019c05701a500c6311814500622d34019803904763c2c1af834d23da1de483c8cb12b0a316419a9367085a020a019d0c71e1500c614280d324e205b4018803300462edc30583ad0156175c62c86e3067629fc8af87af09a639241f5815924560e5a018c28501a600c4019ce3d041d00c6019801d0062254c1d680ab031e4f7c3af950b036d0a16938800902d909ee05192ff036d09ce2b485711a5109c660f8b59265a3382137cd13188a067204dc85901363afc76c426b8c1a34ec08d832a81131ac404480de84b323ac5c695a1177909567508f2b02c63df2075c5e70dbe03ac360424d83ee0102124c0c9019a1562120d1ed033908865f3819d0a622f2c10c948b0d72208440f87ff20f2557210bc3a3042e337405a92010f0620ac120947d044216f2120c21719ba094405a42218d7e1ae40f74217844207bc35c88210ef6008c5df80b504820cdc10b943910ad09066728cd500462efc0df8c61044207bc6b58235016a1dd429a830d10ae2b4a110c51104421a9c0df80230b0202d44b3850d0b36001436386870d920a9c29d8e21289222ca110ccd5183213040f781bf18c20efc0118bbf016a1054191941719c609ac98e8ce50a6a4bac56940b5874602d41248cdc816b08841208a4116a609340df8c6100462efc66a8427016a3062126c023177e06fc63090ef19aa109c60c42418a2208860f78221074506fe66a936504821b841d381bf19ba4c5c33f8722837f008c5df81bf04932d4c7c18ce2837f338c120812319ca06fc66e8cd501fa4d92120c1ef1afe0e8a05acce506be259c05a8c610a22338c31c86171c46017a05acce519aa0c54288850d148202d4069422192ce085c35c88210ef650e41524217aa2e2b4a0d2c6970c3615a43ef87e113360b342d341a38c3615a41b986b9012e45ac0d1926d07a2209c16687e10dfe1bd46d492df091e03c40d2420d833a347415d8b6e83ff0d241b341fd8d0e0a9c6e541f58c1a1222013c02703fd07c601382ee83c7009c86041d1804e13b20e4c02708ad060601381808367009c9bf4139804e04e20d2c0271b25068600485148327405c1a79020832307dc189804b13a5057ea4b85eb24e20b0c07492cf0a29052e598932516b504ee95d8bca822b08ec71491da820f041c0f981f118d1041e51081f5148d03e629a8acc81df3fe432c902e816f094408d40b3a60e059469d409b90b22e1c15b8f8e8117102420685d081130d341fc40878d36382a041c083145a021c52c819304a9021e12a808714be09345348a67004603f410b81c90491021e1268a6710da095445d82611a7607249eb94970bd1021601381a08107008c009808313e202140438a690112085c9df8a66811321b40f2408793e20ee40118013069a0e6c53340858046004c1ec81f71cb1020e12a83b90046084c009403596521682014c60d0b2e36cc0749443013602ca013c029004e021c04490ed03c62082013c0270d7200a2013c035004e008c4108791229a00a435882a910421e448a6819d0dc6234c298811511b5009e01388210ffe022c0448d7510421dec48b802327cd009e01488210ffe020c6a980272592156a013c03510421e4404180851042020c83f80270ffe354c3c8914d0431009e01383530dba08d44cd85871126159c6d2402781de009a042c581010e0214044914d114654d436e82411d9e3ce43f781ab2241020e0118821010602dc10c88210f22453205bc7ff005202246a68d650bc2224a041c791004645344734035804607f2014c029016e041c29a8926805300a404181070a6a22e2014c0350a22041c09d80290a6a217a014c023005203e408381f1006a021c04281a50e86434486c8535132643bc487413b820e021404482bd0dde1e8c29a90b710bd041e014813b005202dc43d808310de00d40428089020e1b7c44e82bd0ece46d40a54107805202dc1af8083004e041c1d786d08277008c43940838276057c0418535131d020e09d815f016e020c29a80870112363c49340838276057c04580890f2a1f8c6a986051126020c0c881d0810700d40d9860f0105074601480f981f206720c8c191036714d44c44191806a021c044860f288208d46ab415f806a00a4043808b0112225c44e814b0c161e543f18d530c0a223444985e72882524c11a8d5710e504ee014808b011204ec29a88970322052a09dc13b131d052e01480b7010e02246c7887a8277) (ReplayFast.packedGroup 6 0x29dc08681432549051e586804b17910516011929f021a4a94042800914ee04f40a1d2c9016104f608692a50d1e008c912823504d50436288808521de02140a780310a061b84aa594f90aa204f40a18883154604320a1c0230a6a331c0508cf119de1dfc3f08c72827b15444c18a55021b387c1734085810a008c0868e15253d043654e80f98a6a308204ed3371a11021695285110a06021407c8cc6810b008c08680851712105c0094085821a027429f86990a1a00c429a8a9d028243643bc87d509de106c042410d8046060c61081a5148d034e66480eb199d03465708617015902169688ade80ef34340258b68807318948f840338c2202acabb40318382034c01c8031004600cc5cb814d05c20342019c023010a00c40a28bb08063021401880770a0600cc3618ccb13a100ce0428077006600c40868c530a0614444a580cf8046017a03bc033006201dc067813d213614ec1468dca827b033c361810d1eb5033e08680cf006600c409e909b0a222484173413d8bc600c2067c0cf006501de0198077006208d4a208142821b00cc1b98031021a08d41298581027a050e288954b0bc609d43628dbd00360b9a09ec10d00660dcc129823b007202145a383b90a6a084c562410da3da1dec3cf80310072144406883b921c900e60188085195601dc0868d47007104364a18085195600cc01885810a22552c36282e6819f367c01840338062033c968810d189e2aac067803100660bfc01c4033821a008c5cb8bf1189e3c64018878b0a221de4068925b078200cc596410d8062043409e81431582008c0c191ad02d9050e0188503021a00c409e802303060d2c0a3819b127e034c0be83bf0f0e1e7c41b90bd0e6e050c1ee832323860bcc0768549039105f6018813d004635ec0c14147827a04341df80cf00620f7c3cf87a10ef61e24011818323b6361c11a814702ea00e20a3c03124b62d0c02b8511076e034a09ec10d029a03440fd946d0a7e0704069410d829a301c06881fb021a301c825805704ae034a086c10d02fa2c6c18a8023039e2e141e38d50821b04340118b84821b043458d8031181a03ac01c812384764efa086cc07006201dc29a8a990a620eb43ee8c0481e307eca3640cf810a32ac60580310382034c288841701a10216042812301e201dc018802316122e14877818f02fa00e41718b97065a051a042c12301e201dc018808501d605f430d943f010e20dc41f80230f221e94584813d278a0944927819f075a2a12042c3c306a2048c0788697006200e404281c101a6008c2888b0901a2033c0a0861306fa4e946eb40858ad20f0c078869702fa186ca1f87bf209e021c41b805904be55840428405021a01140f141c18a0600c2091c0310246144406883e9034b0f0c0cbc1972b4105b628880d0824703c40b6817d034a00c48778123019e4454309955f1bad06961bb803082db03c40b681c1165a4adc03b8031034a080a0e0c3b9028e094a0d2c6c32a3905b630d86450b3201dc0b681a5075a115436841a5834a2afc98741a5806237b40d2416d80621b840b681a58852414a0b6c0310dc21b3445d803901fa175c62a41478ad2186c6eb88252666564441c883b01da06942b187ed0eb636a43e394aa81e303c40a38c4504a503c6011816d02fa186c34b8031036e140c06980f1263e0672078c8370ffe551c07841b7862a4fe20c7c0310bda03a43f2416d828e00c401190ef170a0d3401890ef00461444068801f17e20ac40758039078e2e141b1877920f2140c0699367180d051e0b68147007215a401186970062063c0be861b265a233c1e185031bae1efc1a8808701a620dc11e82370e82043426e907f03c624f20c7c02300621444068801f265a2e5a0b6c023028e00e42b481150232051c01c83bf0d2e470c7cd8c31106e0acc3c89480828f1a5c01880eb02fa186c100803101d605f40a38703107e50fa0a3c031027a051c0a680d107d20d2c1b991150e6d05362888030828f00c42f68077262e1a042c7413d8062008c03b8b970dc24c5c26983a70fc903c60a38c5480ef184409e803900ee03c40118b9716120ee40a6817d062a0f743cf87ff038104f636780310d8e4b840be807701e21b2c0118b9716120864150831521d253e45c240f181e204f20a6c6cf0d8e23b401840f18c2201dc0788b2d1f063152078c6c700621b3c07888ed02f903c630880f1169205342118b1a829b184407886cb0062552c2148b4681e308ec04ac3151aa101de308807700ba086404a803125a201dc3068039181a2d249968cba80ef025436780f10c8a00c403b92d1185d01de03b813d8c1a00e203bc09500ba04f45c280771f062c6a03bc095006201dc9688c0a827b184409e40778062025436786cb1e3a0ccc4bd8e4503a6446450b83d7046a219418282d5052201dc023413d86a215ac02e86cf0d96051409e869f03be39144888087161208fc17a4145a5a200c209ec35103be2d1a078c17d00ba00c4968801f029a034205ec0f10dd90256308803100ba1b1c2818095115a04f204ac0312136178c28190d70d4e4c5c01c8095220e017436786cb017a391411d82192716244205ec0310d4e4c5c01c909b0bc6017465d8f831761025601890ef02f900c605e80390062008c04a88bb0fc9025605e81c5007100c605e814506e6094c01881450d72))) (q (ReplayFast.packedGroup 6 0x2745dc8cc9069a06ecac083b11a962d3a04ec09500ea55ac968814f004600c420d92cb0a2225d400286c71bb6386204ac0610246316c03a86a721e231bc04a8c6d029e00c49658c68812b018403a80951b3e31aa04ac0750b02008c056808480c3008c04a807500c202745e480eb179e0474030812301a22e2405a801281a30274030807501a2008c0758bc881a3008c068809d00c22f245e780750bda367c0e58bca81a301842ad409d804602740308b8900ea43bc5e780b300c202745c480750b020f6404280d1179602b628880ac81a3018404e8b8900ea43bc5e780d1062a2c34186808501de09744d0898c81df018404e8b8900ea43bc5e780d1061a0ee40dd8c31006208d42c640d180c202745c4807521de2f3c0688bcb0c36192c4069079272d034603a90ef179e02cc03a90ef179e04742f1814f006212f40779036813b034404e80610046034e5e78b0d04320d440ef40d1813a01840428023179e03f410c40b5877e01845dc92f704c902ce30b8218813b02cc0b0807500c20f6401181d70a060272059c061012a05ca04ec0610046004c97b80f080c3018404ac51100e90186059809d00c2043404a81fb00ea0d2c1df814d132a08d42818175199102ce04e806100ea4b540a1409d821a02540fd809d016502b6aa5850d0d8a530c0d8406181660434030809503f6027611d940a80c3043404a81fb01660ac403a806106960efc72389950f3a140c83c80b522ee034a030c10d013a02540fd80b300ea02b4612861b00c1025604a809d184202cc04a807519de03ac67a831524ca33ca04ac0b30476034404a8cf481a302cc086823b06be01d4042819b04820d343bc90790f0a46d487780d11841050e04e8c228167050c042805707b202140a183ad1bde02cc03a814b028e04340a281fb2815053e2868074829b0d2c1df877c82970514086814b084e304a0a5c14505c204320a2c10d07b2331c0a28c210756065a0a2c0b307b202140a183ad1bde01d40a28147846a0eb428682e70d8e14ec097822c828b01d435383d9010a050c1d68def016614340fe82e682870f645ad814b0246095c5a741238a0601d2059c10d0b02027403a80b3163e2d6c1a583bf132a140c5a7410d821a27945258123149604344f28075013a292450780eb26e22932086c6fd0109041e58f89e502822d3a04ec075020e02748778cfc813b0214083809d00ea03ac45d8b62820f041c04e8b5d19de01d4042810d00ae143467c8cc9259600c204ec09d020e050c67c86970c3606da0a1c107021b01d4aa586c50a2225dc1738074820f041c0748084820f17b403a409d813a33f403a8d9f1a060ee41a68d070ae221da04ed0ef00eb027435c88210ef64804011809d00ea2e6c494806c81f3175c10c40b39176021203ac02300ea02cc5e48d7f013902ce04e804b01662d6c35c88270dfe021407c91630a1e14145b180310332193a07cc8b50d72207c83c88270dfe008c1ec89e5003e2d8c0e88b608167021419980b31342008c728809c8167027407c833310ae021203ac075013a021405980f9846a475a03ac08500ea008c46e81e5179d01d604e90ed103e41e441386ff010a008c059823523ae01d2068c69b078645fcab691170dae13cc1be409d930a021407c8d0b013a079467f409d810a041c615810d18e202745b283b301a104360838c2b07860d4407c8d0b010a1b8c684856b021a2d94a87807100ca1e4c0f7861324ba017494a8bd0821b1b8c30483a70da202ac5f5833b22c21c84393828d2859041e07c8d0b0c12021408383a70dc61b440868b6501560cec8b08d4a821b021408380f91a160e9c68486e30c121b441508f8317a207b46fa410798e20ee4042810716ca084c068410781a231c411d93bf1a1103e604280f919fe2614130808501f233fc68488bb16ca183432285950b1e08d408380d91aaa0a840868031051a1d440a1805d17a233dc1a684bd03be451c615880f0cae1dec0ff8e6306dd050e06380d916ca19146388add068e0c541dc8fca820f043404280f919fe22ec5b28d09054218342ca93d7046a008c5e881071aae0e9c0bf827b0062191467b84d9097a3f5a086c0f9032a33fa083cbd1012a31c207cc08501f22d9404ec02317a20d3404e40f981fa3422068c02317a102b661180eb18510216011929f021a02b48778145028604340428adb153a273c1a583bf132a0342042c0f9028a02140838143021a46b4a36850314750516288810c82870214557410d821a33dc09ec0231afe0672086c023151235fc95240ad815a0214557810d0a6a04f457283b9010a050c5668aa30aa2095c0fd89cf0a2640240188add12fa12f47ea4143821a14d409e850315c904f6494810d804606740428c6915b60ee46be88410d72291c2888cf681a3140c5664085821a4a9435c8821103e1a3c3bd80d1010a04f45ad92c919de4b8c111413d804603440ce4085827a0ac4068810d254a1ae441386ff07b225c40428cf50286073436983c50c9206cc32541438d72207c83c868f117a33ca042c0d112ea021408692a50d72207c83c83fb07620f2c1e494b10c260e8209ec10d254a44141d883fb01a233cc08692a521d6034608692a50d7220a43f3813d0286441480283b10c261ff40684143828a14d4551413d8046050c09e929e828704349528023028e) (q (ReplayFast.packedGroup 6 0x5e408f86e51c262404a429089036a06b4244852b012212dc29c894101e1029e585804b177901de026887c80e3008c298826f16dd00ee280844d27e9003e7b3844109123aec22d844d008639a47b4800f102900e6287803b0a1a4a94011803b0a1a00b4a0985010d86017c1c581f7042200e43558501293211c40388077022209dc06a8755055e029c2fa831e814f55f479a8f7707323d8203bc02323d601349aa84890c7255f422c8f8680e343cc03883068073008c01d8501005a504c361805f042214340fb949908e20e2c4338ed500723acc03b80970912113422c8107014e43cc9e687a928f60bec6f4410784ea5674abe8f72814f50ac0f786391eb9025e01186c300be219c05c804d0a56246499490f3250d01de75980230a0200b4a0986c300be219c26893550bea0cdc026866b12324ca49ff81488073008c01d8501005a504c361805f0a1a07dc01c9355258e02e4984852a807314340118038807700b4280850d282600f401d84d125424d5403b88672786047c0d580370a5609b4879838c80ef1434280802d282600f401d85f50aa2260201ec02300be1b0c2a88cd11c3d00ee2868083005a504c011850108821b9403b86c3025e5214a0c811f009e06d40d68891006e122413b803d2562116406a9415007655f415593cb1fd501de28686e50a021544668802d00ee025c0539413023e06d401b84d30b35025e016850d214618e4abe81b5157501de286850119a215440168489243e428c22c8956808b4d543724039a506143403182a30a1a011401c879f0e524a3a01cc50d0ef60da4313840a805b008c28686cb0c1a1844304802d0072143c04185010d8e37cc02f803d088201dc58b819d04320aa45d3856b0a6a07ec3948a950f3e1ffc9e595470bfe07bc30986ab04ea23c421a4077804637cc02f803b0105011611d8e57251d00ee900877b0f3e00ec6998d1d16fe4d0c646403ba4021e04380877f0fc61bbc1a68517008a2e0468f8c8f0542162c0fd88f7111200ec0b44045a4021de483c83731f0652fc3758b6e807b2f8c5ba8d2b1a26320c18a81fb232500e6286802d0c1a4abc016850d00c2008c30886090d8e14042a6853116de06744cc850f0476017c106831518f500b6287803904ea1aac280802d0c221834011859b14da0a5c14982f9123500e630486110d961404011860d0d9e00e4022803c8073184436586090c1a1b3c28680230a02012c01c8090805b184436586090c1a1b3c28085e5005a025c022804b007301dc6908d27007250ca03bc04b0d72207c83c88210ffe01dc2b880391c0901de0df80770dd6348a022c6b9103e41e4083810d008a06fa086c6b9103e41e40868615286504365ab8b6d0a7e1fa2083cb7716fa068c5b84097805a182430885010bca1434011860d012200f601e821916ee3c345b8403d8882140430686110c121ae441386ff01e2207c83c803d042e011603b86eb16f100f635c881f20f2140401e8b5116ce4c7c5b9403d807a068c5b6403d8ae2455474d80450d7220ac3d288290e0220843ff8373088214c4444817903f64c347608169007a087404b40f1966e1db459c8b3516662cec2b48dc322aa14c46a793410cf1024635c881f1042012c535809118fa2e7c63f85711d0902460258a6b0d7220ac3d288270dfe207c410809101e201dc9af8d2281e315c44ac8e850551024602586b910561e9441386ff1a4e4d7c687402d8bca1824306850d004607bc083802d012203c410c8ea3055103c61a680f12b0234a2078c34d1d464cdc6954091990603c4646402d8c221834363850d004614042878007005a024400d946b07c2096c7c541078c221b1c28680230a0223140838b3d0a1e017a083c6110a1a17940f786cb06e6110428094bf0d3a2dbc0118b170c1a09cc1ec81070a1e020c872879f1d0a1e72083c6110a1a044a078cf83174d03be29880a081a71b3c0da8169058e4afc33689d281a3011c6e380ff03e90226306823504a2525c34786b31042209c3bd86ff01120da410c86bb044102d658284a325e502b62828031182e430a008c6b10022008c01880ad1afe0aa2056c0b50c2e02b205ac68f0d66209c37f88210ef6192425e80a0815b35fc10c4011802217ac8ab8017002217ac30380231b12184c16183310051027602884768023005c6bf801080eb015c28a4011895e0174018807517c2047425e8011043101d602e84af00ea2e34588821921da20843c8950e812b14c4030407580ba06741d286e30c1614c4a42806080e334d40ec852a80c301d42888123012a01840388bf51442316c0118b9b06960254030807117ea39046344085940600c2038c0750a06021428886e106024b447f180b501a20dd403a85030a22025404e80ad1852341c681807116c502b60a780310c72017404a80ad01a603bc6128b5f1a020d2c0ef40ef8386468a069c085074e025403a85110a064684370924d199618547228f250476041a068c14f010a04bc2a8863901021d741b88762816b30fc9a2409d813a33ba056c09501a62e2204ec0951846292420b8cc8812b01d404a802325a255ac04e8cf917960d34056813b1c0e3402056c09500ea1b8405a8084813b01d404a86a721e255ac3708023010a027467e8bcf015a02d63db9418815b31145b1409d80ea140c04a80752ad61b840a780230062) (ReplayFast.packedGroup 6 0xd6957840b00462f8c01a8c8329b6084c01a8c8300462f8c1dc88e108e900d60118029024a00d2014c125005100d65ba86c317c626941a695851a5600d4694839b0762001c35687d3013a37ac01c9573064900e604d90f501c100d6ac28c3d1a562f8c1a68b7503be34a2019c5af240205fc3bc87050a5500a60058074803b0f0c6234017a02a40442918f44801f014c00e8c65002e317c007803300c21b0c014823b165e4bac17840338a623172014c0170052317a00ec01718be008c5cc801d165e08ec014c34d1c0e318a00ec01718be317429a8aad01fa318a00bcc5d23b20c04007c023173235fc633400b8a1a0074280800b00c2003c011801725b6049c359802790421dec077400f801e062400bc179003a14040058061002e14c461a821f19b5005e26090ed103e1f542988cd309b630b2007d2a5001700a4287801d0a02002c00784d126aa177400b802d224254dc027400f801600a496d8179003a1404007802700c6008c941840b1f0627a2013c44109821ae441487010cfa53ac5798bcd0282059c02a80331a22009c57340338a6a157c8c58af4801f0074005802925b6140400784c100463e9a007c5010a1e002c00b8179003a003c54f8033078230d2019c1f3082e2aa2016cd8504ed005e55a89da801f002ca4c8471005251e4280850f1be6003c026801710fe04ca00bc38b017214ac13b8f331a6a03547b282af07323d7a007c611001d002e361800b015642c401980452831002e0bc813100524b6c287801d0a02005c00584c10d7200e4410877b014248042af8b8d179a029a005c02d02fe005c0bc813100524b6c00e850100760104485800b006a185c0434041807604c4016818d0a1e02e40d380170052007402089a923d22c041828ef915fe1222020c03b0a0200b40c6850f026202e40208559034e00a496d8179003a01bc31086cb145201cc1e1803480e73c9c7ba81631d2d010626589bc807700a400e93b1079e1794805402d802e05e4098802925b60074280850f0a5614e4016803989821ae461b8821103e1dec83c920125d20862016c52b0a7200d41e0802d19b500d65958c47187a3e0c5ca402da2fe105c41b8d7b1789002e0058d1f082e33b200bc179003a1404287806f26aa182401d8677035e09dc00b93b1079e010406a8f1706b20aac0a08fcf19d60a845ac402982f20074280850f00de008c0148189005a02e4055852b0a5a09dc29c84ab1a6a1d5401a85f51c5a0d5201ac127006a07bcabe8073233e01da01ac6b7098220843bd920113562e32016c0290312140400e86af02f2008c0939355005a35b44e083a7006a08144aa817f034e18841d8803903de01cc1e0807680731adc2608821103e1e443c28258806b0e9c08f812f1be61b0c28084cb08b6116401c818d27c20c94294829508e608ac01b402d80521b0c85880330a4100a6280801d0d5e008c2878df30d863b541c5807900523acc3089393091228a44c58459027d00a6280850f003a1abc011838b0d8600a49c9955306ba1a2a014c5010a1e0074357807926aa008c0bc812700de37cc2f795950c1a07d40148235145200d49f0853901120354118802c80f3008c361804d01724ca413b8eb3224101de0858c3d1c4e2e52039c2711789013e00b824c8077008c05c4039840a11ec296403381560e94308941309961404019812f040a047c0c68073006d00b631c957d005a531c9e5402d9cfa3d840b18f14803b143c01c86b910421dec011801d01de018200ec023009e00ec0bc80b9003a3acc158803901221404016941300be1ae441587a510521f9c380881f20f2209c37f88210ef61434220852b0dca09dc29c94850372034c050809700aa14d4355807700f207ec1f181810db501e655688d7150501de2b28941058e0744477403b803a0244011804f1daa140401694130072017c35c882b0f4a20843bd8a29091212dc0bc84590076262c01180a1070614d4186913d261a2ae201dc02d091211340bc84b70046013c76a921f14520074158803901221404a09805f0d7220a43f3881f20f2209c37f88210ef6043ca3d8e61014214e429a89411572074455b401d805a00740c2804f0a0200b40118ed50172013496391212a0e031c13b91ce803b0074011804f1daa00b4a09850100f201dc02691c5224254042308025250e00ea03cc02d0046013c76a921f01221404a09805f0a1a1b941d79484803b008c0278ed5005a140403c809f003a122490f84cb1a6a51ea00ec023009e01e400e838b005a14048e292ad2a02118414d803b059e29b204fc023009e01e400e8501005a504c02f8211071614342f785e508be11640c88a6d2aa61ce42449461255a53ca03cc04f00460e2c0488501005a504c02f8891026a29b403c809f009a1d8424484590535024601685f51c421c54011804f1daa4d5426885012826017c1c5804d23d6043c04884e1066e19ac93e94730b72473cadc914f06122412048c5f50a0214340af935500464b3c8e292ad14da09d414a404f80721ae4410877b0046028404884d10a0200b4a09802325421c549aa811f01720254433804f08e214ac01b8d3504da0e32048c1890a0200b4a09803900be1ae4410877b0122008c050405f8046057402f40918a0200e435c88290fce209c37f802d2826143401184410a620184361812f009e)))) (q (q (ReplayFast.packedGroup 6 0x1d409783b90046086411d91ed23761dfc3bc817f0fbe1e2c296811f133601b42398037015215f45754007800e00d2038c00700e1020e0038082816f001c08540b3800e07da058c0070545026600380988157001c17540a9800e07ba053c00707c1029600393ca8143001c9ba409f800e4a0a031c00700c5026e003928e812f001cabe4095800e4eea048c0072549022600388fe810f001c66d407b800e2bba03cc007174d01de0038b9480eb001c6464073800e34ca036c007188d019e0038d1c80ab001c4dd4053800e2e02025c00716dd01160038b3c8083001c5bf403d800e231201cc007186900a60038b16803b001c5544011807600a401d8007002234cc3718d1d0c120102008c007004608645bf8011006a0d344dd803d07620074ac081ef0d5609d41c78d1d0d0e14c404e8deb00c2002c0928005007234fc134403d800e008c10c8b7f002200d411d87bf03de001c011821916fe004401a823b1376012c1048d1d008a311c8dd8275007a14c40bf8cdf00c204bc296894508e62baa025c007004608645bf8011006a08ec4dd8d1d008a311c355827523da46ec29882c102fe0184186852b219a0384478826701f501160038d1d004608645bf8011006a08ec2988061263647b2008c03b0096001c022803b137614040f28505006204bc30680e90466059469d82811b5a0042022c0071a3a008c10c8c47003a1a6c298803300c1010657b80948077001c4f4402d81660aa2010c42f08dd0046282800119be0dcc220860d113200246e881570022066c13081591a764f5c14580271406103c0e38020804f18346b3842f1882430a010c1f91406103c73c8b8308f60cf407680a50ea60ad49b640118c1a337c44c8dd100121ab42208023020201a44618247009a487c01d829100ce121a003c041008a4d6c0138011005a015429d800b006201043048021000e008c282806d04ea376c01d8053032501b60168027008a141402a800b00620104304802105220a5c2ef86631bb600ea02ac17b005b009c003802d13a6015202fc3d5000101560208027000e08447b885df00463b5400580310c120084461803b299207e2029c3af0cb501160168045046a008401380230d7220843bd80b11ada09043468535244a2a32022c0110d7220843bd80410c0e17aca02930b046a009c00380230d62002c44c949702be1b9c16188c3006221f43568153042251340c583691d850086013802104a208d435c88210ef6008c016804523da2a32022c0230d7220843bd85350481008630894130022002c35881a10022008413686b910421dec013802312de02847f980948043002c010829100f6000a010c0110016184401382dd0042376c02986b1066e17e402a402180a6004435c88210ef6009c0038023005a09d4036805f0692008443e8ed502de05ec1488365071a0c345fd8b9e8043004402f835b0d121ae4029800b297601b413a86ab104e1bfc01382dd0c2200840548b05090e12242e884b7008a184c256864d061a37a202fc01100161ac402f8129034101b60168027111d017e02f8027002209d4355800b05ba001c7e89263071e05444be832707a5017e008827502de498a02ac011004e002c16e80310d6214540bd819280a70044013800b05ba1ac42e540278d7220843bd8023014235fc0138007004600b44948b9e8097002c95a4045804635fc06f40078082001c011801f00a9010601186b910421dec09e804124020862020c6b9004620843bd816b2402037a013c0270d72207c83c88270dfe20843bd80230d6207ac0f282350482475c01180da800f1ae4410800700461dec29a80a0800f001c008895d0046004435c882100820184003881f20f21ffc3bd802d15e62a348f686d9046a2fcc578404187b20c42003cd7f0d72207c83c88270dfe001c01180db01e9009e6f980610046009c35c400780220e9419986b910421e44003804b046a0104308846b0a820a74915817107622bea020c007008200241998023005a2ef4022819c8097001c02086b910421dec0048333004600b412091ed177a011641183b127b64dca003c0410012008c0168045046a093c00391d711d1001e0048023000e017c362853b214e25ea022c3a50666008c31980070d8e19fc34382d70b361e3a020ceb3016e29d2016cd7f09821ae4410907f00460c3c11a87ff043200b42b58603008a012c03086b9103e41e4299800900822a0a025c0230d72208410c802d104e1bfc308804b0cda037a025c0230432011426086b9104241fc18782350ffe00b42b58603103e41e4036853500122a0ca5d86d901c90116011802d09821ae44138045030e037a022c3a50c220ccc43c802324d20f2c1e49395215e184c9538218805b0114029802d0096008c00f89ed16d6458c18c404b8046137c016c045095e1ae4410907f1c1208d436e80530682007c025805514ee16a42828207005901568b180e680a71ae4410881f0d62008c02a82a90d1e18a40298b7d00ab35fc02a406f8a52018202ac045095e008c02981a3162609d40008219095e1ae441386ff10421ffc1b983d9228e540c05e932280a71ae441087f900a6015401180b280ab1ae441087f906fd014e01186b910421fe43ff93610431013e2958060808b012c0118d7f160e24a407a4041a2e22a1a01dc489238a280a008c00b0021) (q (ReplayFast.packedGroup 6 0x15ac008404b80a601d40254041833a01d415440398a0a140c06980090a061914014800b06ae0f3c7ca900b005a011c14782871dbe017c7f6402d9d0201ec80040298046140c00c80290a060084005800900ae1414097802d007200760108503003a015c00580092906047c02080a308f606ac26c8061017201c40544041800e121c23180110ad608e4073401d80ae00840058503001211fc23c80112906368c08f8041235e036425184a701720aac2fc80db0039010600594830d960024a43806d00de546c84b91191f2500e600485050a06002c010802900ae04bc0168038807b0b647394039800e0d5c1e78f95016e00e4050402d8106191430484d5010200b46b78357079e402c7ca8e810cc6194c0358fed052240342ef822901523f3c6dc9137035100b6232873f0cc600b421c8726805b0f0c05b40298052008c2818021000e002470e8f9d01e2015c1d380b7121a028401e9007005a02aa01ec3b100733284008402d847600b2014c0090a0600f2013c0570031008601385eb0a06002401385d301521a5c282800b1132181c863803900a208d4266944320be043c09088c30ace1a04938804109fe00846c4853906d2184c9cc402781e2183444c85030a0a00e4028800b02ca03a4119853b005202a40ac8281004e18e404b80e500fd010610880b31ece3da404d80910082368c7344041842202cc7b6403d879e0d5c80340398a0607ac00c402980121aa42b993a1213e0db41ae4021802201dc014811900c9002628185050082020c010803d00461ab4004801f007204d407187b300d2054c4eb827f072214ec02680972af6018c4c34039807a01040418021003e56640318597022e00e40048023026a038c0a98cdf12120a1c4c3804d012e55ea031c60d007900e63638ae28013002435680391a8208bc15640398a0200f401c80090082013497280971fba4064053860d02ca08cc0ac802701be3a3a026d4970c7101062808041002200f40108051009a18342449599090e216c0548463020624c41d8913680834c2c01e4021804204bc00c40218042047c00c40218a0a140401e8023001204d486388990c1a0a940748165046608d49eb8247292e0a04010802700820ffc033806303ea06d438540638152020c09b84d929060314036863d01d605dc04b8fdd1ea20e648064045a0263a24048901c807b008c2818007003200442b5800900c6141404186ad008a001c008856b007a067403c80a90a6201540454045a50a012c8378044807b00f494280888117002c09788f104ea241c045824b1002019c86880ee8117002c09788f1120e092c753808a80f300440148079012a04640574063803214041d3812f0a0a027429d890d00c5027600182330d963f8a031c01901e6531403185010d5a002429d809d01ea025c54d40f5825e047c29d80f481e7018c00c850100120e9c09786ad214e14ec04e890d1b76140409790a70a761c9408f86ad001237ac07985f901eb23c449b8275120e0fc414882c5248503ce14d909d2a59018e00c8063001243d4280812f214e082c27884f5074e141429d890d0f1a36ec24184ab129e0a2407d82790719018e00c84f109ea14042828083025e047c35694c500c6433400f84b505120b1407d959280c70064280811f074e06ac0ed806d221a018c486848709061b2ca8d83fc81e3140c00c40ed81260182075d57b000201fc2d18f811e3502f605e902481cf014c94282a881cb406406fc0912045036e2fd80911fc9034e00f8082818f3b9c7fa82b91f3902f681685231e9502e635484a50946141496240b1842e34345ee8a5b18fa14fc1a58141294902b69c0886109b10296043902e813f075453c4031883200c204dc4430061026625c8030812311140184087888e00c203dc449006101ae035803080eb12f40184073883600c2036c51720f50186296806080cf11cc03040638a4e018202ac6c300c1010633f81fc807703ac0af403981d6431a01bc4a310e100d60798758803f008c00f403388be508a016c02d05620aa400880a501ea002c01884bd0c92203c3ff9503260a001ca4b80a8803b025c31c85f920c1006600c801d0161006600c80910022174ca4c80a908c6496489b88010772434404d8bb32402027a00ec0190022185c00e812b0236027c11a803327221922019c17b001612dc056401d8032004430b86450046027c00e94970c72406200ec00b0122006428a80110c2e183401886c306be00741b08365069219d42b980a9006620ec36a85390a5214ac23180b9231244ea019c7e10dfe36a42219146803b3b54048800b003214543e98083002200c43bf87810dfe1c048a384b7097a112422181f5218601ec0b480470172377c0cf949d1ccd006600380910046027c019801d003200d4031823b1c36389c40080a90d5635b401b8bf30162459c0084037813602cca0540358066007400581a08033001c019801d0046027c0488ff3001637cc33380a90a0a389c21d823b00c6184401a8e3d003217e404c9020806b024404d873d002100ce011809f01221a6c1e18032803b007401c4019801602a405880310a6a021c00880190c2a1fda00ec5350039004601a803b075a004403a802301f100d600580310082004403a803500e6019c25e83b9266900d601d803500c214c40334035808201540f280070022) (ReplayFast.packedGroup 6 0x46005800700223dc42af9032802336640f09021015e402a006c027000e002c036808d087a00c4000800d0052025405a400d8062023401c80a90206003402b400180da002c00380270002023421e806900da008c00580a50c12021c04e84d3070a029a000c0111b46001c013806d00160044060802900024084005809b202d00060148007004e01b400580110182011c0288287051e0a340009521005a403c003806d001603040238fef1dc23e5c1d480030e9e00f2016c05901363c6c7b48ee31fe23e640de804305ca0ae45f68099017500460058007004e3a0c0088029010a01ec6cc843d1b923a2c7478a170da600b2008c01100a207a2008c007004e00dc036800b29060f9c0568d3927c20044abd86d30081012e04380510c16012a044c007001d02061a583bf267a3e94194837a80c30414040402780da014c005808900c21b2c01f8007202e024401390208123026c0488a7b0051020e041900a816b400404d90028023004474040b38616186ca724057809e025402b900880c7285c1684017802e345a018d1190061005e530801700c502b600b80ac8163005c0584019a91e0062057c017076902ae00b82ca8153005c4bc403f807e0062053c0170725029600b81368147005ca6c40a19b3e006204fc01715ad02768788018812f005c90d4095802e3f32046c017273d022e353801881131a8c00c40878dbe0062007c017001d020e00b83ce8103005c1a3407f802e085203ec017144901e600b8a2a80ef005c5114071802e289a037c01718f90186360801880b71afc00c40498a7a334a022c017164500e600b87f28063005c14f40298032143400c8511003200c401c800700521dc43518b910d8100a6003877100523664096902c8073006401880290bc636646b3902d000e04b2018d01d00b640bc8098085008e45e40379423051a0a3c77382871eda3c7c06e8f9d018e3fd40218001037a0b945508031017500a6024800b000e00a43b880448053005c00380291eda0584108939f0072069c04f80608053002c024816124a2043c042923d09f21dc49ec802880930064286801902c201c40248db11fea011c773942301ba001c78f9013008640bc2f18287051a03040008f9d203a086c55082e528fe1004018813904c501c600c85030032058470e850d073a50f417385ed205d01be00c80070a1a0094061942280db144400c406b882a4492032d0ef0031017e34b8699042d01762f680188097006401f815b2041007e363853b1c3a011c07f885a802f006400b850d003e1444960401780321444025801f051e005c37083fd00fa0fd200fc0190a1a001c02585e30a22017400b8ed50876007c2f989df0109007e00c850d00ba005c28880e3000e007c29d80ce803f0064288850d00ba005c370804b12f617b44d385f3000e178c76a843b0716019419f92ad003e0fdc367885b0109007e00c86e1009625ec00b85e30a1a0174288838b0bda269c032801900961444286805d002e3b5402f86c707ca001c2f1843b142e007c042405f80320f944958a172b66017c02a929306390196ab380e08097006400b850d00ba144484d92d11c4a1a04025806500d62bfc070858f2232269c1c5810880d700642868511067e508c00c806b07ca389484d804b0cfe4b4400b850d00ba1444370838b027e1c8c4d3406b803201940258e250d024b4484d80170a1a017428886e107ee1b3c2c7838b134e04fa032c01925a2005c2868511000e42a421e806525b20d04a418069a2f20212032c0190a22005c59492d1213614348bc8bd680970064968909b002e1444370833312f603dc6a5401f8032005c28685110dc223b426c89df1ab61bca00bc019003e426c1d3850d0a22001c3708e2b025e005c04e804b03ce0c6c50f80848097006400f850d0a2204bc04e80171c56001c06b843d0109005e00c83a700ca23b400c801f1c56001c01b86e10d82368c1d384d321361434a41847927c2079c03781a7002e09140489020803f006437085111fc600cc00f403da03240c404d9022803f00643708fe30d7a43c403290870bc60e9c286800700ce00f40258069006e136423c8a1707ee069c00f801680d3006402580070a1a178c35e806500ba0214ab1843a8097006435e90f100ca143428880071b76033a01ec01900ca1444003803d0096033a033d0971b02021201ec0190dc20e9c01e83f700be013a032c0190a1a14443708fe305ed018e64382e1042d017e00c86e103b21c940f340578a8a015a00ec01d2041007e1228091003d015e29e8a3c80a7178c00c40518be60062026c0730a8a0952025c08f01d900ee003803a8083009479740198016006201ec007034e082c027803d00c100660208018807b00f44a74041800e4ad201ec0d521bd00e60d38029817a01ba013c771016a1202010c245010e007e80f8f470a46406a00ec0a51d19002634486830b9212c471840078a06009c28285030106001c004801f0a9e00a401080230a060a3400385df0c12020c00f808d001600241ab83cf1d02230c008d0010122400a003c0230a0a140c0148021000e002c5368227044a0e2c00e804b0022010200ec01d0042002c2818e1d205e4a242fc401d8a06020c0058009290600746d18dd506ae0f3c01e40298a06009c281800b005200e40108023009601040038011a50a))) (q (q (ReplayFast.packedGroup 4 0x44121400d801a000404580230b360044009801d000a387c2a28048803b006c015802f017e032406580cd073a25847818e9f00fe0132009c00100460154027808f000900460008023184e092402a8004801b085c686806f05c2296a000c00700da46840058001292e01b4000801304a2017401d8027001a00741f38010801b00040098251001a138c02e803b068610f40228298804f004c06880008027000402e85970c1a0002008c06117ad00360448001292e001c10b800d0022008c000806d000e00ec60e8bc3084e290a008c00100ba00ec30d87b8801b000402e803b19b2305430d83bf2016018c81b4001804e008c003800b00da0004009800d0022016c01680310162085c530807114a6139c03a830313aa007ca0c89ea806300b40188a5d14a2028c03a95908063017c01c803100d6295a018c569022a0efc0188a4300ea563a018c07309ce14fc5c789d91f4a4cf440589ee805b2864506803114250046006800100da002c0038027002200e40168a19141a00c650a8031142100e6007807100f201dc018c073171d00b61df80828023008c03680010026001c008400d804601b40008013000e01440068011947e284c03e8a510a7e0202006c051001a008c03680010026002c00380270022294c51e8a110ad201cc08a804b13cd) (ReplayFast.packedGroup 3 0xac0178093073a3c0c010400f80021b1429d803500660062006c001096e007c0018581004636ec0024003801a00ec007801d0016000c03a8029006e0294a4183e71a7200949f08591002e009c30d80aa804f017407440179ed23dbc2748f048007002c007800d0076000c03980168007003c00e853f0016003401d860d1bb6407c984800300cd0076006803b01660072007c00d0076085c0078cd90c36007602e87b8801f085c007803b00be002c00e81fb004e33a4312936a804f01d430d8029014a0f9c69c8f72803b002c10b803b148601d430d802907ce34e402e9036801b002c0068a3f10c6294429f80010046)) (q (ReplayFast.packedGroup 2 0x3240ee815502a2027c0508e71131610ac002400b8002022c1c6838f29c248a400a40078016000c01f9497001a12dc07f84d9019a0004011800700da007c002400d800601b4003800100460e7400780a10009000e003806d00160004032800d001e00a400185810002022c011859b00220014009808f0036) (ReplayFast.packedGroup 1 0x368007000600fc000827500a637fc6df800515025164004863e800b0004001827500a6001c14b8dff0a76001404b800a800b014c01f80010046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43990 : (runProg 6 (evenMask 217) (s43990,get4 s43990 0) p43990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h63 h64 h74 h84 h92 h93 h102 h106 h108 h112 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u74 Z2166 74) 106) 108)
  have u110 := (R u108 (R u106 (R u74 Z2175 74) 106) 108)
  have u98 := (R u108 (R u106 (R u74 Z2177 74) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s43990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3805,(R (R (R Z7733 u28 28) u92 92) u98 98),(R u1 Z3 1)⟩,⟨Z782,Z4794,Z782,Z782⟩,⟨(R u1 Z1663 1),Z5441,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6484,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z189,Z4088,Z189,Z189⟩,⟨(R u84 Z1000 84),Z4937,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),Z5640,(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨(R u121 Z2955 121),(R (R Z6839 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4317,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5052 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5828 u117 117),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩,⟨⟨(R u29 Z602 29),(R Z4636 u117 117),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨Z1378,Z5310,Z1378,Z1378⟩,⟨Z2560,(R Z6204 u98 98),Z2560,Z2560⟩,⟨Z3569,Z7474,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,(R (R (R Z7752 u28 28) u52 52) u92 92),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4830,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5481 u112 112),Z1787,Z1787⟩,⟨(R u63 Z2833 63),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z287,Z4189,Z287,Z287⟩,⟨(R u29 Z1032 29),Z4960,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2007 71),Z5681,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),Z6866,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4424,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1206,(R Z5215 u112 112),Z1206,Z1206⟩,⟨(R u46 Z2304 46),(R Z5853 u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3384,(R (R Z7254 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u46 Z661 46),Z4686,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5347,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2631,Z6272,Z2631,Z2631⟩,⟨Z3616,(R (R (R Z7529 u28 28) u52 52) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3927,Z7777,(R u1 Z41 1)⟩,⟨(R Z885 u20 20),Z4871,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1818,Z5500,Z1818,Z1818⟩,⟨(R Z2876 u127 127),Z6652,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4240 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4995 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2050,(R Z5702 u117 117),Z2050,Z2050⟩,⟨(R (R Z3119 u92 92) u122 122),Z6950,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨Z503,(R Z4486 u112 112),Z503,Z503⟩,⟨(R u84 Z1226 84),Z5250,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u63 Z2409 63),Z5984,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3447,(R Z7341 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z714 7),Z4724,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u29 Z1564 29),(R Z5386 u117 117),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2657,(R Z6344 u52 52),Z2657,Z2657⟩,⟨Z3661,(R (R Z7610 u52 52) u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4024 u112 112),(R Z7832 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z4895,Z935,Z935⟩,⟨(R Z1867 u98 98),Z5620,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2921,Z6757,Z2921,Z2921⟩⟩,⟨⟨(R u7 Z336 7),(R Z4286 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5032 u117 117),Z1129,Z1129⟩,⟨(R Z2105 u42 42),Z5805,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3303 126),(R (R (R Z6993 u28 28) u92 92) u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z546,Z4600,Z546,Z546⟩,⟨(R (R (R Z1309 u10 10) u28 28) u30 30),(R Z5288 u117 117),(R (R (R Z1309 u10 10) u28 28) u30 30),(R (R (R Z1309 u10 10) u28 28) u30 30)⟩,⟨Z2463,Z6060,Z2463,Z2463⟩,⟨Z3521,Z7433,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),Z4771,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5405,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2700,(R (R Z6412 u28 28) u92 92),Z2700,Z2700⟩,⟨Z3756,(R Z7658 u52 52),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R (R Z7738 u28 28) u92 92),(R u1 Z7 1)⟩,⟨Z796,Z4800,Z796,Z796⟩,⟨(R u65 Z1698 65),Z5448,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6500,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4096 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),Z4944,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),Z5645,(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨(R u121 Z2962 121),(R (R Z6843 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,Z4334,Z387,Z387⟩,⟨(R u71 Z1175 71),Z5196,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2277 108),(R Z5833 u117 117),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩,⟨⟨(R u29 Z618 29),(R Z4651 u112 112),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1385,Z5319,Z1385,Z1385⟩,⟨(R (R Z2584 u52 52) u58 58),Z6224,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3575,(R (R Z7491 u28 28) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R (R (R Z7757 u28 28) u52 52) u92 92),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4834 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1792,Z5485,Z1792,Z1792⟩,⟨Z2838,Z6580,Z2838,Z2838⟩⟩,⟨⟨(R u102 Z292 102),Z4205,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1072 u117 117),Z4964,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R Z5687 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),(R Z6876 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z4450,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨Z1210,Z5219,Z1210,Z1210⟩,⟨(R (R Z2342 u105 105) u110 110),(R Z5858 u117 117),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3390,(R Z7266 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z680,(R Z4695 u117 117),Z680,Z680⟩,⟨(R u126 Z1544 126),Z5354,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2639,Z6292,Z2639,Z2639⟩,⟨Z3632,(R Z7555 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3985,Z7788,(R u74 (R u65 Z63 65) 74)⟩,⟨Z895,Z4877,Z895,Z895⟩,⟨Z1831,Z5506,Z1831,Z1831⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6672,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4255,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,Z4999,Z1110,Z1110⟩,⟨Z2055,Z5790,Z2055,Z2055⟩,⟨(R u126 Z3199 126),Z6962,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z518,Z4494,Z518,Z518⟩,⟨Z1235,(R Z5254 u117 117),Z1235,Z1235⟩,⟨(R u63 Z2418 63),Z6004,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3471,(R (R Z7356 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),Z4738,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,Z5391,Z1584,Z1584⟩,⟨Z2661,Z6360,Z2661,Z2661⟩,⟨Z3689,(R (R Z7633 u28 28) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z156,Z4039,(R Z7848 u52 52),Z156⟩,⟨(R Z942 u20 20),Z4901,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1894 u38 38),(R Z5625 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2926,(R (R Z6783 u28 28) u92 92),Z2926,Z2926⟩⟩,⟨⟨(R u7 Z340 7),Z4292,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5037 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,(R Z5811 u117 117),Z2207,Z2207⟩,⟨Z3318,(R (R Z6998 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4607 u117 117),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5293 u112 112),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z6080,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R (R Z7446 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z762,Z4778,Z762,Z762⟩,⟨Z1640,Z5410,Z1640,Z1640⟩,⟨Z2704,Z6428,Z2704,Z2704⟩,⟨Z3763,(R Z7685 u52 52),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R (R (R Z7742 u28 28) u92 92) u98 98),(R u1 Z15 1)⟩,⟨(R Z807 u112 112),(R Z4806 u112 112),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1715,Z5452,Z1715,Z1715⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6524,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4102,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4948 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1986 7),Z5672,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z6848 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4344 u112 112),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1186,Z5202,Z1186,Z1186⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5840 u112 112),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3359,Z7224,Z3359,Z3359⟩⟩,⟨⟨(R Z646 u93 93),(R Z4662 u112 112),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1390 u92 92),(R Z5323 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2608 u122 122),Z6240,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3591,Z7513,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R (R Z7762 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4843,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1803,(R (R Z5490 u112 112) u117 117),Z1803,Z1803⟩,⟨(R u63 Z2843 63),Z6600,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4219,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R Z4984 u112 112),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5691 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,Z6916,Z3071,Z3071⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4462,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1217,Z5239,Z1217,Z1217⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5866,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3428,Z7295,Z3428,Z3428⟩⟩,⟨⟨(R u74 Z690 74),Z4704,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1553,Z5358,Z1553,Z1553⟩,⟨Z2645,Z6308,Z2645,Z2645⟩,⟨Z3641,(R (R Z7588 u28 28) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3998,(R (R Z7806 u52 52) u98 98),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z903 84),(R Z4883 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1851,Z5592,Z1851,Z1851⟩,⟨Z2905,(R Z6704 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z328 71),Z4266,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,Z5023,Z1119,Z1119⟩,⟨(R u102 Z2068 102),Z5794,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6973,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z531,Z4506,Z531,Z531⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5279,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6024 u52 52),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3498,(R (R Z7361 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z736 71),(R Z4744 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5395,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2665,Z6376,Z2665,Z2665⟩,⟨Z3696,(R (R (R Z7644 u28 28) u92 92) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4056,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z948 84),Z4925,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1899 102),Z5630,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2930,Z6794,Z2930,Z2930⟩⟩,⟨⟨(R u7 Z344 7),(R Z4298 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5042,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2220 108),(R Z5818 u112 112),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3322,Z7008,Z3322,Z3322⟩⟩,⟨⟨Z577,(R Z4621 u112 112),Z577,Z577⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5299 u117 117),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u57 Z2518 57),Z6172,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R (R (R Z7451 u28 28) u52 52) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z770,Z4782,Z770,Z770⟩,⟨Z1652,Z5431,Z1652,Z1652⟩,⟨Z2709,Z6448,Z2709,Z2709⟩,⟨Z3780,(R (R Z7690 u28 28) u92 92),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R (R (R Z7747 u28 28) u92 92) u98 98),(R u65 Z19 65)⟩,⟨Z811,Z4810,Z811,Z811⟩,⟨Z1771,Z5476,Z1771,Z1771⟩,⟨Z2828,(R (R Z6544 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R Z269 u38 38),(R Z4108 u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4954,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1993 7),(R Z5676 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6854 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4356 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1202,Z5209,Z1202,Z1202⟩,⟨(R u46 Z2297 46),(R Z5845 u112 112),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3376,(R (R (R Z7249 u28 28) u92 92) u98 98),Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),(R Z4668 u112 112),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u29 Z1461 29),Z5343,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2613,(R (R Z6256 u28 28) u92 92),Z2613,Z2613⟩,⟨Z3596,(R (R Z7524 u28 28) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R Z7769 u98 98),Z35⟩,⟨Z873,Z4847,Z873,Z873⟩,⟨Z1814,(R Z5495 u117 117),Z1814,Z1814⟩,⟨(R (R Z2872 u117 117) u127 127),Z6632,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4227 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,Z4988,Z1088,Z1088⟩,⟨Z2036,Z5696,Z2036,Z2036⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6931,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z496,Z4479,Z496,Z496⟩,⟨Z1222,(R Z5243 u117 117),Z1222,Z1222⟩,⟨Z2401,Z5968,Z2401,Z2401⟩,⟨Z3441,(R (R Z7333 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨Z705,(R Z4715 u117 117),Z705,Z705⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5382,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2651,Z6324,Z2651,Z2651⟩,⟨Z3647,(R (R Z7592 u28 28) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4016,Z7824,(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R Z4887 u112 112),Z908,Z908⟩,⟨(R u108 Z1861 108),Z5596,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2914,Z6720,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z332 71),Z4279,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,Z5027,Z1125,Z1125⟩,⟨(R Z2081 u112 112),(R Z5799 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6982 u28 28) u92 92),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z541,(R Z4594 u112 112),Z541,Z541⟩,⟨(R u121 Z1276 121),Z5283,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6044,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3505,Z7418,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),Z4748,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R Z5400 u112 112),Z1606,Z1606⟩,⟨(R u84 Z2696 84),(R Z6396 u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3739,(R (R Z7649 u28 28) u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4070,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z961,Z4932,Z961,Z961⟩,⟨(R u102 Z1953 102),(R Z5635 u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z2946 57),(R (R Z6819 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4304,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z5047 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2224 108),Z5823,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3328,(R Z7025 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u108 (R u74 Z585 74) 108),Z4630,(R u108 (R u74 Z585 74) 108),(R u108 (R u74 Z585 74) 108)⟩,⟨Z1358,Z5304,Z1358,Z1358⟩,⟨(R u121 Z2542 121),Z6188,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,(R (R Z7466 u52 52) u98 98),Z3563,Z3563⟩⟩,⟨⟨Z776,Z4790,Z776,Z776⟩,⟨Z1656,Z5437,Z1656,Z1656⟩,⟨Z2713,(R Z6464 u98 98),Z2713,Z2713⟩,⟨Z3787,(R (R (R Z7695 u28 28) u52 52) u92 92),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R (R Z7734 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z783,(R Z4795 u117 117),Z783,Z783⟩,⟨(R u1 Z1666 1),Z5445,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6488 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z194,Z4092,Z194,Z194⟩,⟨(R u84 Z1002 84),Z4939,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z5641,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨(R u121 Z2957 121),(R (R (R Z6840 u28 28) u92 92) u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4319,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z5054,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5829,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3339,Z7185,Z3339,Z3339⟩⟩,⟨⟨Z606,Z4640,Z606,Z606⟩,⟨Z1379,Z5314,Z1379,Z1379⟩,⟨Z2570,Z6208,Z2570,Z2570⟩,⟨Z3570,Z7476,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,(R (R Z7753 u28 28) u92 92),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4831 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5482,Z1788,Z1788⟩,⟨(R u63 Z2834 63),(R (R Z6568 u28 28) u92 92),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4191,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u29 Z1038 29),Z4961,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2010 71),(R Z5683 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),(R Z6867 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z478 74),Z4434,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R Z1207 u20 20),Z5216,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2310,Z5854,Z2310,Z2310⟩,⟨Z3385,(R (R (R Z7255 u28 28) u52 52) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u46 Z667 46),Z4687,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1539 126),(R Z5348 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2632,Z6276,Z2632,Z2632⟩,⟨Z3617,(R (R Z7530 u28 28) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3947 u112 112),Z7779,(R u1 Z42 1)⟩,⟨(R u84 Z891 84),Z4873,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1819,Z5501,Z1819,Z1819⟩,⟨(R (R Z2877 u117 117) u127 127),Z6656,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4244,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,Z4996,Z1103,Z1103⟩,⟨(R Z2052 u38 38),(R Z5703 u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6953,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z512,(R Z4488 u112 112),Z512,Z512⟩,⟨(R u84 Z1227 84),(R Z5251 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u63 Z2411 63),Z5988,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3454,Z7342,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z716 7),Z4734,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5387,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2658,Z6348,Z2658,Z2658⟩,⟨Z3663,(R Z7616 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4028,(R Z7835 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),Z4896,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R Z5621 u117 117),Z1871,Z1871⟩,⟨Z2923,Z6758,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z337 7),(R Z4287 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5033,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,(R Z5807 u117 117),Z2189,Z2189⟩,⟨(R u126 Z3305 126),(R (R Z6994 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z551,Z4602,Z551,Z551⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5289,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2469 46),(R (R Z6064 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3522,(R (R Z7434 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z754,Z4772,Z754,Z754⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5406,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2701 84),Z6416,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3757,Z7659,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3825,(R (R (R Z7739 u28 28) u52 52) u92 92),(R u1 Z10 1)⟩,⟨Z798,Z4801,Z798,Z798⟩,⟨(R u65 Z1701 65),Z5449,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2813 126),Z6508,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4098,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1009 84),(R Z4945 u112 112),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1977,(R Z5647 u117 117),Z1977,Z1977⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R Z6845 u28 28) u92 92),(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R u121 (R Z2964 u105 105) 121) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4340,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,Z5199,Z1177,Z1177⟩,⟨(R u108 Z2278 108),Z5835,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3353,(R (R Z7205 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z621,(R Z4654 u112 112),Z621,Z621⟩,⟨Z1386,(R Z5320 u112 112),Z1386,Z1386⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6228 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3578,(R (R Z7502 u28 28) u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R (R Z7758 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4835,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,Z5486,Z1794,Z1794⟩,⟨(R u63 Z2839 63),Z6584,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4206,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4979,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R Z5688 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z6881 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4451,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1212,Z5220,Z1212,Z1212⟩,⟨(R (R Z2344 u105 105) u110 110),Z5860,(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3422,Z7275,Z3422,Z3422⟩⟩,⟨⟨(R u74 Z683 74),Z4699,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u126 Z1545 126),Z5355,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2640,Z6296,Z2640,Z2640⟩,⟨Z3633,(R Z7566 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3986,(R Z7796 u52 52),(R u65 Z64 65)⟩,⟨Z897,(R Z4879 u117 117),Z897,Z897⟩,⟨(R (R Z1843 u44 44) u52 52),Z5589,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6680,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4261,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,Z5000,Z1114,Z1114⟩,⟨(R u102 Z2057 102),Z5791,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 Z3201 126),Z6965,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z519,Z4496,Z519,Z519⟩,⟨(R u57 Z1239 57),Z5255,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2423,Z6008,Z2423,Z2423⟩,⟨Z3472,(R (R Z7357 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),Z4739,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1585,Z5392,Z1585,Z1585⟩,⟨Z2662,(R (R Z6364 u28 28) u92 92),Z2662,Z2662⟩,⟨Z3690,Z7634,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z159,Z4042,(R Z7852 u52 52),Z159⟩,⟨Z943,Z4921,Z943,Z943⟩,⟨(R Z1895 u38 38),Z5626,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2927,Z6788,Z2927,Z2927⟩⟩,⟨⟨(R u7 Z341 7),Z4294,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R (R Z5038 u112 112) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2210 u44 44),(R Z5812 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,(R (R (R Z6999 u28 28) u52 52) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z573 74),Z4610,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u74 Z1320 74),(R (R Z5294 u112 112) u117 117),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u57 Z2512 57),Z6084,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,(R (R Z7447 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨Z764,Z4779,Z764,Z764⟩,⟨Z1641,(R Z5412 u117 117),Z1641,Z1641⟩,⟨(R u84 Z2705 84),Z6432,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3775,(R Z7687 u52 52),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R (R (R Z7743 u28 28) u92 92) u98 98),(R u1 Z16 1)⟩,⟨(R Z808 u112 112),Z4807,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5473,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2825,(R Z6528 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4103,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4949,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1987 7),(R Z5673 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z6849,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4347,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1191,Z5203,Z1191,Z1191⟩,⟨(R u108 Z2288 108),(R Z5841 u112 112),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3372,(R (R Z7228 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z647,(R Z4663 u112 112),Z647,Z647⟩,⟨(R Z1391 u92 92),Z5324,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2610 u98 98) u122 122),Z6244,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3593,(R Z7520 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R (R (R Z7766 u28 28) u52 52) u92 92),(R u65 Z32 65)⟩,⟨Z859,Z4844,Z859,Z859⟩,⟨Z1805,(R Z5491 u112 112),Z1805,Z1805⟩,⟨Z2848,(R Z6612 u98 98),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z306 7),Z4220,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z4985,Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z5693,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6920,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z4464,(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R u84 Z1219 84),(R Z5240 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5869 u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3430,(R (R Z7297 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z692,(R Z4709 u117 117),Z692,Z692⟩,⟨(R u29 Z1554 29),(R Z5359 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2646,(R (R Z6312 u28 28) u92 92),Z2646,Z2646⟩,⟨Z3642,(R (R (R Z7589 u28 28) u92 92) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3999,(R (R Z7810 u52 52) u98 98),Z88⟩,⟨(R u84 Z904 84),(R Z4884 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1852 108),Z5593,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2910,Z6708,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z329 71),Z4267,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,Z5024,Z1121,Z1121⟩,⟨(R u102 Z2069 102),(R Z5796 u112 112),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u63 Z3231 63),Z6979,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z535,Z4508,Z535,Z535⟩,⟨(R u121 Z1265 121),Z5280,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2449 u112 112),Z6028,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3500,Z7367,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z739 71),Z4745,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5397 u112 112),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2693,Z6380,Z2693,Z2693⟩,⟨Z3706,(R (R Z7645 u28 28) u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4059,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z950 84),Z4928,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1902 102),(R Z5632 u112 112),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2939 57),Z6795,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4299 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5043 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2221 108),(R (R Z5819 u112 112) u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3325,Z7019,Z3325,Z3325⟩⟩,⟨⟨(R u108 Z579 108),(R Z4623 u112 112),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1341,Z5300,Z1341,Z1341⟩,⟨(R u57 Z2524 57),Z6176,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3546,(R (R Z7452 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z771,Z4784,Z771,Z771⟩,⟨(R Z1653 u92 92),Z5434,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u84 Z2710 84),Z6452,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3783,(R (R Z7691 u28 28) u92 92),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R (R Z7748 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4811,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5477 u117 117),Z1773,Z1773⟩,⟨(R u63 Z2830 63),(R (R Z6548 u28 28) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4110,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4957,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u7 Z1995 7),Z5677,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6857 u98 98),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4358,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R Z1203 u20 20),Z5210,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2299 46),(R (R Z5847 u112 112) u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3378,(R (R Z7250 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z652,Z4675,Z652,Z652⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5344,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2625,Z6260,Z2625,Z2625⟩,⟨Z3613,(R (R Z7525 u28 28) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R Z7771 u98 98),(R u1 Z36 1)⟩,⟨Z882,Z4868,Z882,Z882⟩,⟨Z1815,Z5496,Z1815,Z1815⟩,⟨(R (R Z2873 u117 117) u127 127),Z6636,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4228 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4989,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2038,(R Z5698 u117 117),Z2038,Z2038⟩,⟨(R u108 Z3103 108),(R (R Z6936 u28 28) u92 92),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z497,Z4480,Z497,Z497⟩,⟨Z1223,Z5244,Z1223,Z1223⟩,⟨Z2402,Z5972,Z2402,Z2402⟩,⟨Z3443,Z7334,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R Z4716 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,(R Z5383 u112 112),Z1558,Z1558⟩,⟨Z2652,Z6328,Z2652,Z2652⟩,⟨Z3649,(R (R Z7594 u28 28) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,(R Z7825 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,Z4889,Z915,Z915⟩,⟨(R u108 Z1862 108),Z5617,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2916,(R (R Z6721 u28 28) u92 92),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z333 71),Z4283,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R Z5029 u112 112),Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R Z5800 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6983,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z543,(R Z4595 u112 112),Z543,Z543⟩,⟨(R u121 Z1277 121),(R Z5285 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2453 u127 127),Z6048,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3506,Z7420,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),Z4749,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,(R Z5401 u112 112),Z1614,Z1614⟩,⟨Z2697,Z6400,Z2697,Z2697⟩,⟨Z3742,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4071,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z969,(R Z4933 u117 117),Z969,Z969⟩,⟨(R u102 Z1954 102),(R Z5636 u112 112),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2947 57),(R Z6827 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4306,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z5048,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2225 108),(R Z5824 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3331,Z7035,Z3331,Z3331⟩⟩,⟨⟨(R u108 (R u74 Z587 74) 108),Z4631,(R u108 (R u74 Z587 74) 108),(R u108 (R u74 Z587 74) 108)⟩,⟨(R Z1363 u28 28),Z5305,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2547 121),Z6192,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z7468,Z3564,Z3564⟩⟩,⟨⟨Z777,Z4791,Z777,Z777⟩,⟨(R Z1657 u92 92),Z5438,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2735,Z6468,Z2735,Z2735⟩,⟨Z3789,(R (R Z7696 u28 28) u92 92),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R (R Z7735 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z787,Z4796,Z787,Z787⟩,⟨(R u1 Z1668 1),Z5446,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2745 u61 61),Z6492,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4093 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1003 84),Z4940,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5643 u117 117),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2958 121),(R (R Z6841 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4320,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z5193,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5830,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3341,(R (R Z7192 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u29 Z609 29),Z4644,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1381,Z5315,Z1381,Z1381⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6212,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3572,Z7478,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R (R Z7754 u28 28) u92 92),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4832,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z5483,Z1790,Z1790⟩,⟨(R u63 Z2836 63),(R Z6572 u98 98),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4195,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u29 Z1041 29),(R Z4962 u117 117),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u71 Z2012 71),Z5684,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3047 121),(R Z6872 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4442 u112 112),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R Z1208 u20 20),Z5217,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2321 u61 61),Z5855,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,(R (R Z7256 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4688,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u126 Z1541 126),Z5349,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2634 u52 52),Z6284,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3619,Z7546,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3974,(R Z7780 u52 52),(R u1 Z45 1)⟩,⟨(R u84 Z892 84),Z4874,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,(R Z5503 u117 117),Z1822,Z1822⟩,⟨Z2878,Z6664,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),Z4248,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,Z4997,Z1105,Z1105⟩,⟨(R Z2053 u38 38),Z5705,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3195 126),(R Z6957 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z514,Z4490,Z514,Z514⟩,⟨Z1228,Z5252,Z1228,Z1228⟩,⟨(R u63 Z2413 63),(R (R Z5992 u28 28) u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3469,(R (R (R Z7354 u28 28) u92 92) u98 98),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),Z4735,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5388,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2659,Z6352,Z2659,Z2659⟩,⟨Z3665,(R Z7625 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z4030,(R Z7840 u52 52),Z141⟩,⟨(R Z940 u20 20),(R Z4898 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,Z5622,Z1885,Z1885⟩,⟨Z2924,(R (R Z6769 u28 28) u92 92),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z338 7),(R Z4288 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5034,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2202,Z5808,Z2202,Z2202⟩,⟨(R (R Z3315 u112 112) u127 127),(R (R Z6995 u28 28) u92 92),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4603,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5290,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6068,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3524,(R (R Z7444 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z758,Z4776,Z758,Z758⟩,⟨Z1634,(R Z5408 u117 117),Z1634,Z1634⟩,⟨(R u84 Z2702 84),(R Z6420 u98 98),(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3760,(R (R Z7665 u52 52) u98 98),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R (R Z7740 u28 28) u92 92),(R u1 Z13 1)⟩,⟨Z805,Z4804,Z805,Z805⟩,⟨(R u65 Z1704 65),(R Z5450 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6512,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4099,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1012 84),Z4946,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1981 7),(R Z5648 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R (R (R Z6846 u28 28) u52 52) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z405 1),(R Z4342 u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,Z5200,Z1182,Z1182⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5838 u112 112),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3355,(R Z7213 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z629,(R Z4655 u112 112),Z629,Z629⟩,⟨(R Z1388 u92 92),Z5321,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6232,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3579,(R Z7510 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R (R Z7760 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4836,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1799,(R Z5488 u112 112),Z1799,Z1799⟩,⟨(R u63 Z2840 63),Z6592,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z294,Z4208,Z294,Z294⟩,⟨(R (R Z1074 u93 93) u117 117),Z4982,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z5689 u112 112) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),(R Z6883 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z483 74),(R Z4454 u117 117),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u84 Z1213 84),Z5235,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z5863 u117 117),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3425,Z7284,Z3425,Z3425⟩⟩,⟨⟨(R u74 Z684 74),Z4702,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R u126 Z1546 126),(R Z5356 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2642,Z6300,Z2642,Z2642⟩,⟨Z3635,(R (R Z7568 u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3987,(R Z7797 u98 98),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z901 84),Z4880,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z1849 108),Z5590,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6684 u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4263,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1116,Z5021,Z1116,Z1116⟩,⟨(R u102 Z2059 102),(R Z5792 u117 117),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 Z3203 126),Z6968,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z522,(R Z4498 u117 117),Z522,Z522⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5256,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2438,Z6012,Z2438,Z2438⟩,⟨Z3475,(R (R Z7359 u28 28) u92 92),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z725 7),Z4742,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1600 u93 93),(R Z5393 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2663,Z6368,Z2663,Z2663⟩,⟨Z3691,(R Z7641 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4044,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),Z4922,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,Z5627,Z1897,Z1897⟩,⟨Z2928,Z6790,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z342 7),Z4295,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z5039 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2212 u44 44),Z5814,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,(R (R Z7000 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z574 74),Z4611,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u74 Z1322 74),(R Z5295 u112 112),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u57 Z2515 57),Z6092,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3531,(R (R Z7448 u28 28) u92 92),Z3531,Z3531⟩⟩,⟨⟨Z765,(R Z4780 u117 117),Z765,Z765⟩,⟨Z1642,(R Z5413 u117 117),Z1642,Z1642⟩,⟨(R u84 Z2707 84),Z6440,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3776,(R (R Z7688 u28 28) u92 92),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R (R (R Z7745 u28 28) u92 92) u98 98),(R u1 Z17 1)⟩,⟨(R Z809 u112 112),Z4808,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5474 u112 112),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2826,Z6532,Z2826,Z2826⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨(R u84 Z1019 84),Z4950,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1990 7),Z5674,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6851,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,Z5205,Z1197,Z1197⟩,⟨(R (R u108 Z2293 108) u112 112),(R (R Z5843 u112 112) u117 117),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3373,Z7237,Z3373,Z3373⟩⟩,⟨⟨(R Z649 u93 93),(R Z4666 u112 112),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1392 u92 92),Z5325,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2611 u98 98) u122 122),Z6248,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3594,(R (R Z7522 u28 28) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R (R Z7767 u28 28) u92 92),(R u65 Z33 65)⟩,⟨Z864,(R Z4845 u117 117),Z864,Z864⟩,⟨Z1808,(R Z5492 u112 112),Z1808,Z1808⟩,⟨Z2857,(R Z6620 u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z309 7),Z4221,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,Z4986,Z1079,Z1079⟩,⟨Z2024,(R Z5694 u117 117),Z2024,Z2024⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6923,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z487 74),Z4477,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u84 Z1220 84),Z5241,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5956,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3434,Z7306,Z3434,Z3434⟩⟩,⟨⟨(R u74 Z695 74),(R Z4711 u117 117),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u29 Z1555 29),Z5360,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2647,Z6316,Z2647,Z2647⟩,⟨Z3644,(R (R Z7590 u28 28) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R (R Z7817 u52 52) u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z4885 u112 112) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1853 108),(R Z5594 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2911,Z6717,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z330 71),Z4268,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,(R Z5025 u117 117),Z1123,Z1123⟩,⟨(R u102 Z2072 102),(R Z5797 u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6980 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z538,Z4590,Z538,Z538⟩,⟨(R u121 Z1270 121),(R Z5281 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6036,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3501,(R (R Z7401 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z740 71),Z4746,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1604 u127 127),(R Z5398 u112 112),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2694,Z6384,Z2694,Z2694⟩,⟨Z3716,(R (R Z7646 u28 28) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4062,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z952 84),Z4929,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1908,(R Z5633 u112 112),Z1908,Z1908⟩,⟨(R u57 Z2941 57),(R (R Z6808 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4300 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z5044,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2222 108),(R Z5820 u112 112),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3326,(R Z7020 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u108 Z581 108),(R Z4624 u112 112),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1352,Z5301,Z1352,Z1352⟩,⟨(R u121 Z2535 121),Z6180,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z7458,Z3547,Z3547⟩⟩,⟨⟨Z774,Z4786,Z774,Z774⟩,⟨(R Z1654 u92 92),Z5435,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u84 Z2711 84),(R (R Z6456 u28 28) u92 92),(R u84 Z2711 84),(R u84 Z2711 84)⟩,⟨Z3784,(R (R Z7692 u28 28) u92 92),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R (R Z7749 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4826,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,Z5478,Z1779,Z1779⟩,⟨Z2831,(R (R Z6552 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R Z271 u38 38),Z4111,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5678,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R (R Z6861 u52 52) u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 Z472 74),Z4362,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R Z1204 u20 20),Z5213,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 Z2300 46),(R (R Z5848 u112 112) u117 117),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3380,(R (R Z7251 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z654,Z4683,Z654,Z654⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5345 u112 112),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2626,(R Z6264 u98 98),Z2626,Z2626⟩,⟨Z3614,(R (R Z7526 u28 28) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R Z7773 u98 98),(R u1 Z38 1)⟩,⟨Z883,(R Z4869 u112 112),Z883,Z883⟩,⟨Z1816,Z5497,Z1816,Z1816⟩,⟨(R Z2874 u117 117),Z6644,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4235,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4993,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,Z5699,Z2047,Z2047⟩,⟨(R u108 Z3105 108),Z6940,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z499,Z4482,Z499,Z499⟩,⟨Z1224,Z5245,Z1224,Z1224⟩,⟨(R u63 Z2404 63),Z5976,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3445,Z7338,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),Z4722,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,Z5384,Z1559,Z1559⟩,⟨Z2655,Z6332,Z2655,Z2655⟩,⟨Z3651,(R (R (R Z7595 u28 28) u52 52) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4022 u112 112),Z7826,(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z4891,Z917,Z917⟩,⟨Z1863,(R Z5618 u112 112),Z1863,Z1863⟩,⟨Z2917,Z6725,Z2917,Z2917⟩⟩,⟨⟨Z334,Z4284,Z334,Z334⟩,⟨Z1127,Z5030,Z1127,Z1127⟩,⟨(R u57 Z2097 57),Z5802,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6990 u52 52),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z544,(R Z4596 u112 112),Z544,Z544⟩,⟨(R Z1282 u93 93),Z5286,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2456 46),Z6052,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3517,(R Z7421 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),Z4768,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5403,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2698,Z6404,Z2698,Z2698⟩,⟨Z3752,(R (R Z7651 u28 28) u92 92),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z185,Z4074,Z185,Z185⟩,⟨(R u84 Z997 84),Z4934,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1960 102),Z5638,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6828,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4307,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5049,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,Z5825,Z2233,Z2233⟩,⟨Z3333,(R Z7036 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u108 Z590 108),Z4632,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1364 u28 28),(R Z5307 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),(R (R Z6196 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,Z7471,Z3566,Z3566⟩⟩,⟨⟨Z779,(R Z4792 u112 112),Z779,Z779⟩,⟨(R Z1658 u92 92),(R Z5439 u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6472,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,(R Z7716 u52 52),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,(R (R Z7736 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z790,Z4797,Z790,Z790⟩,⟨(R u1 Z1672 1),(R Z5447 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2809 126),(R (R Z6496 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4095 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1006 84),Z4943,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z5644,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R u121 Z2960 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z386,Z4322,Z386,Z386⟩,⟨(R u71 Z1174 71),Z5195,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2276 108),(R Z5832 u117 117),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3351,Z7196,Z3351,Z3351⟩⟩,⟨⟨(R u29 Z615 29),(R Z4650 u112 112),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1384,Z5318,Z1384,Z1384⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6216,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3574,(R Z7488 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R (R Z7756 u28 28) u92 92),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4833,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z5484 u117 117),Z1791,Z1791⟩,⟨Z2837,Z6576,Z2837,Z2837⟩⟩,⟨⟨(R u102 Z291 102),Z4203,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1046,Z4963,Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z5685,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),Z6873,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z480 74),(R Z4443 u112 112),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u84 Z1209 84),(R Z5218 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2336,(R Z5857 u117 117),Z2336,Z2336⟩,⟨Z3388,Z7262,Z3388,Z3388⟩⟩,⟨⟨(R u74 Z679 74),(R Z4693 u117 117),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u126 Z1542 126),Z5350,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2635 u52 52),(R Z6288 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3620,Z7552,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3983,(R Z7785 u52 52),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),(R Z4876 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1825,(R Z5504 u117 117),Z1825,Z1825⟩,⟨Z2888,(R Z6668 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),Z4254,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z4998 u117 117),Z1108,Z1108⟩,⟨(R Z2054 u38 38),(R Z5789 u112 112),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z3197 126),(R (R Z6961 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z515,Z4492,Z515,Z515⟩,⟨Z1232,Z5253,Z1232,Z1232⟩,⟨(R u63 Z2417 63),Z5996,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3470,(R (R Z7355 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),Z4736,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1571 63),(R Z5390 u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2660,Z6356,Z2660,Z2660⟩,⟨Z3668,(R Z7632 u52 52),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z152,Z4038,Z7847,Z152⟩,⟨(R Z941 u20 20),(R Z4899 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1893 u38 38),Z5623,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2925,Z6772,Z2925,Z2925⟩⟩,⟨⟨(R u7 Z339 7),Z4291,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5036 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,Z5809,Z2204,Z2204⟩,⟨Z3317,(R (R Z6996 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4604,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5292 u112 112),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2507,Z6076,Z2507,Z2507⟩,⟨Z3527,(R (R (R Z7445 u28 28) u92 92) u98 98),Z3527,Z3527⟩⟩,⟨⟨Z759,(R Z4777 u112 112),Z759,Z759⟩,⟨Z1635,Z5409,Z1635,Z1635⟩,⟨Z2703,Z6424,Z2703,Z2703⟩,⟨Z3762,(R Z7671 u52 52),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R (R (R Z7741 u28 28) u92 92) u98 98),(R u1 Z14 1)⟩,⟨(R Z806 u112 112),Z4805,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R Z1706 u98 98) u105 105),Z5451,(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,⟨(R u126 Z2816 126),Z6516,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4100,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1015 84),Z4947,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1984 7),Z5650,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6847 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4343 u112 112),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1184,(R Z5201 u112 112),Z1184,Z1184⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5839 u112 112) u117 117),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3357,(R (R Z7217 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z632,(R (R Z4659 u112 112) u117 117),Z632,Z632⟩,⟨(R Z1389 u92 92),Z5322,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2607 u98 98) u122 122),Z6236,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3589,(R (R Z7512 u28 28) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R (R (R Z7761 u28 28) u52 52) u92 92),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4842 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,(R Z5489 u112 112),Z1802,Z1802⟩,⟨(R u63 Z2842 63),(R Z6596 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z303 7),Z4217,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4983,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),(R Z5690 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3069 u127 127),(R (R Z6907 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R Z4455 u117 117),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨(R u84 Z1215 84),Z5238,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2347 u105 105),(R Z5864 u117 117),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3427,(R Z7290 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u74 Z689 74),Z4703,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1547 u93 93),Z5357,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2644,Z6304,Z2644,Z2644⟩,⟨Z3639,(R (R Z7578 u28 28) u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R (R Z7801 u52 52) u98 98),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z4881,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1850,(R Z5591 u112 112),Z1850,Z1850⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6688,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4265,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,(R Z5022 u112 112),Z1118,Z1118⟩,⟨Z2062,Z5793,Z2062,Z2062⟩,⟨(R u126 Z3208 126),(R (R Z6972 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z529,Z4502,Z529,Z529⟩,⟨(R u57 Z1245 57),Z5277,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2440,Z6020,Z2440,Z2440⟩,⟨Z3495,(R (R (R Z7360 u28 28) u52 52) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z733 71),Z4743,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5394,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2664,(R Z6372 u98 98),Z2664,Z2664⟩,⟨Z3692,(R (R Z7643 u28 28) u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z163,Z4055,Z163,Z163⟩,⟨(R u84 Z947 84),Z4924,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1898 102),Z5629,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2929,(R Z6791 u52 52),Z2929,Z2929⟩⟩,⟨⟨(R u7 Z343 7),(R Z4297 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z5040 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2214 u44 44),(R Z5817 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3321,Z7002,Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u74 Z576 74) 108),Z4614,(R u108 (R u74 Z576 74) 108),(R u108 (R u74 Z576 74) 108)⟩,⟨(R u74 Z1331 74),(R Z5296 u112 112),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u57 Z2516 57),Z6100,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3534,(R (R Z7450 u28 28) u92 92),Z3534,Z3534⟩⟩,⟨⟨Z769,Z4781,Z769,Z769⟩,⟨Z1646,Z5415,Z1646,Z1646⟩,⟨(R u84 Z2708 84),(R Z6444 u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3778,(R (R (R Z7689 u28 28) u92 92) u98 98),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R (R (R (R Z7746 u28 28) u52 52) u92 92) u98 98),(R u1 Z18 1)⟩,⟨(R Z810 u112 112),(R Z4809 u117 117),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨(R u63 Z2827 63),(R (R Z6536 u28 28) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z268,(R Z4107 u117 117),Z268,Z268⟩,⟨(R (R u84 Z1020 84) u92 92),Z4953,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1992 7),Z5675,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6853,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4355 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1198,Z5206,Z1198,Z1198⟩,⟨Z2295,(R Z5844 u112 112),Z2295,Z2295⟩,⟨Z3375,(R (R Z7248 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z650 u93 93),(R Z4667 u112 112),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1393,Z5340,Z1393,Z1393⟩,⟨(R (R Z2612 u98 98) u122 122),Z6252,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3595,(R (R (R Z7523 u28 28) u92 92) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R (R (R Z7768 u28 28) u52 52) u92 92),(R u65 Z34 65)⟩,⟨Z871,Z4846,Z871,Z871⟩,⟨Z1813,Z5494,Z1813,Z1813⟩,⟨Z2858,(R Z6628 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z314 7),Z4224,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R Z4987 u117 117),Z1082,Z1082⟩,⟨Z2030,Z5695,Z2030,Z2030⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6929,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4478,Z493,Z493⟩,⟨(R u84 Z1221 84),Z5242,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5964,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3437,(R (R Z7322 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z702 u110 110),(R Z4714 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u29 Z1556 29),Z5361,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2649,(R Z6320 u98 98),Z2649,Z2649⟩,⟨Z3645,(R (R Z7591 u28 28) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4014,(R Z7821 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z4886 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1854,Z5595,Z1854,Z1854⟩,⟨Z2912,Z6719,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z331 71),Z4278,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,Z5026,Z1124,Z1124⟩,⟨Z2075,(R (R Z5798 u112 112) u117 117),Z2075,Z2075⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6981,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z540,Z4592,Z540,Z540⟩,⟨(R u121 Z1271 121),Z5282,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6040,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3503,(R (R Z7413 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),(R Z4747 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5399 u112 112) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2695,Z6392,Z2695,Z2695⟩,⟨Z3722,(R (R Z7647 u28 28) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4064,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z958,(R Z4930 u112 112),Z958,Z958⟩,⟨(R Z1923 u117 117),(R (R Z5634 u112 112) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),Z6818,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4303,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5045,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2223 108),(R Z5821 u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3327,Z7021,Z3327,Z3327⟩⟩,⟨⟨(R u74 Z583 74),Z4628,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1355,(R Z5303 u117 117),Z1355,Z1355⟩,⟨(R u121 Z2541 121),Z6184,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z7460,Z3550,Z3550⟩⟩,⟨⟨Z775,Z4787,Z775,Z775⟩,⟨(R Z1655 u92 92),(R Z5436 u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u84 Z2712 84),Z6460,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3786,(R (R Z7694 u28 28) u92 92),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R (R Z7751 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4829,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,Z5479,Z1782,Z1782⟩,⟨Z2832,(R (R Z6560 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u102 Z286 102),Z4115,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1027,(R Z4959 u112 112),Z1027,Z1027⟩,⟨(R u7 Z1997 7),(R Z5680 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6863,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4422,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R Z1205 u20 20),Z5214,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2302 46),(R Z5850 u112 112),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3382,(R (R Z7252 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u46 Z656 46),Z4684,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5346,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2629,Z6268,Z2629,Z2629⟩,⟨Z3615,(R (R Z7528 u28 28) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R (R Z7774 u52 52) u98 98),(R u1 Z39 1)⟩,⟨Z884,Z4870,Z884,Z884⟩,⟨Z1817,(R Z5499 u117 117),Z1817,Z1817⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6648 u52 52),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4236,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4994,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2048,Z5700,Z2048,Z2048⟩,⟨(R u108 Z3114 108),(R (R Z6949 u28 28) u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z500,(R Z4485 u112 112),Z500,Z500⟩,⟨(R u84 Z1225 84),Z5249,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u63 Z2407 63),Z5980,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3446,Z7340,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),Z4723,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1560 63),Z5385,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2656,Z6340,Z2656,Z2656⟩,⟨Z3653,(R (R Z7596 u28 28) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4023 u112 112),(R Z7830 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,Z4892,Z932,Z932⟩,⟨(R u108 Z1864 108),Z5619,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2920,(R (R Z6754 u28 28) u92 92),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z335 7),(R Z4285 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,Z5031,Z1128,Z1128⟩,⟨(R u57 Z2099 57),Z5804,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3301 126),(R (R Z6992 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z545,Z4598,Z545,Z545⟩,⟨Z1288,Z5287,Z1288,Z1288⟩,⟨(R u46 Z2458 46),Z6056,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3519,(R (R Z7424 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),Z4769,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5404 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2699 84),Z6408,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3754,Z7657,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4086,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z999 84),Z4935,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1966 102),(R Z5639 u117 117),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2954 121),(R (R Z6829 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4308,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R Z5051 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2241 u105 105),Z5826,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3335,(R (R Z7178 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z599,(R Z4633 u117 117),Z599,Z599⟩,⟨(R Z1365 u28 28),(R Z5308 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2556 u117 117),Z6200,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3568,(R Z7472 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z780,Z4793,Z780,Z780⟩,⟨Z1659,Z5440,Z1659,Z1659⟩,⟨(R (R Z2741 u54 54) u61 61),Z6476,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3803,(R Z7732 u52 52),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43990 ok43990)
