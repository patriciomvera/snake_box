import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s16512 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 1044943972181000224) (lf 548899) (lf 548899)) (lf 104465954128022) (lf 1876069) (lf 123159932829786)) (node (node (lf 10403111059) (lf 1071965575314260038) (lf 10403111059) (lf 10403111059)) (lf 55531042021381) (lf 1957999) (lf 101165137199126)) (node (lf 10671579287) (lf 7449731147) (lf 3211559) (lf 1044946173352017994)) (node (lf 97318390292621) (lf 991321) (lf 3539321) (lf 81368424120340))) (node (node (node (lf 10000375941) (lf 7674638258362913259556) (lf 10000375941) (lf 10000375941)) (lf 12953559227) (lf 57731273252903) (lf 8265060189303468556360)) (node (lf 188435) (lf 57729259987013) (lf 958549) (lf 127552476479520)) (node (lf 11208532131) (lf 12396576851988690042896) (lf 3195205) (lf 7010429357724455305228)) (node (lf 3288719403) (lf 12765570287955625000986) (lf 112160655638556) (lf 7969786154746709934100))) (node (node (node (lf 112711552835717) (lf 8560289139485441769508) (lf 112711552835717) (lf 112711552835717)) (lf 12953575599) (lf 1071983720075411622) (lf 126458870415456)) (node (lf 120407060603027) (lf 128107668906121) (lf 2007277) (lf 972868788104658982)) (node (lf 94569074278532) (lf 1728595) (lf 3424597) (lf 792710503452639244)) (node (lf 16040452267) (lf 6510321693) (lf 116558702215196) (lf 828753600967917590))) (node (node (node (lf 3288604689) (lf 7969786166841337839658) (lf 3288604689) (lf 3288604689)) (lf 1597507) (lf 7315480619) (lf 675621317093015572)) (node (lf 103914386137229) (lf 44535388921869) (lf 3514795) (lf 127555697967208)) (node (lf 3959791659) (lf 134154915848340) (lf 3506533) (lf 8560081960708442816524)) (node (lf 3959840787) (lf 12986944728738600517712) (lf 112161729380396) (lf 747687700647411744)))) (node (node (node (node (lf 1597573) (lf 1044949469739221024) (lf 1597573) (lf 1597573)) (lf 16711688377) (lf 107598678076771388835266596) (lf 1867876)) (node (node (lf 14161240211) (lf 8560262142076933308496) (lf 14161240211) (lf 14161240211)) (lf 12027736546106405347394) (lf 131407076245678) (lf 84671522406426)) (node (lf 14966579351) (lf 14027448519) (lf 3162411) (lf 1071971069651173456)) (node (lf 97318390243469) (lf 123709622493385) (lf 3391869) (lf 1044916484389994516))) (node (node (node (lf 9664798852) (lf 8781442902787499622436) (lf 9664798852) (lf 9664798852)) (lf 12953559197) (lf 128108608643239) (lf 116561655005256)) (node (lf 2214780949) (lf 48933703852101) (lf 991351) (lf 90169080840228)) (node (lf 11476983971) (lf 114912858317001) (lf 3227975) (lf 7674512144379207122956)) (node (lf 3154468903) (lf 122610245001371) (lf 8486367050803601473564) (lf 909808493555908628))) (node (node (node (lf 918828891648401540) (lf 855785095410728998) (lf 918828891648401540) (lf 918828891648401540)) (lf 1564847) (lf 7047274569) (lf 666609718516678668)) (node (lf 981886983952629915) (lf 1044953874766045320) (lf 16040845503) (lf 972870987127914538)) (node (lf 125355869642884) (lf 14698586323) (lf 3359067) (lf 936825693675978764)) (node (lf 8781505959783715651750) (lf 1826911) (lf 125354795368476) (lf 7969786155846221561878))) (node (node (node (lf 11879456909) (lf 7969885246033140170794) (lf 11879456909) (lf 11879456909)) (lf 13624729795) (lf 1630363545496010794) (lf 747678911131074580)) (node (lf 846763051944411276) (lf 114912724082829) (lf 3162383) (lf 114358336749636)) (node (lf 95669055742114) (lf 7986536471) (lf 3457387) (lf 7674737324360576057356)) (node (lf 12550824099) (lf 15101313240) (lf 125355869110316) (lf 101166210138144)))) (node (node (node (node (lf 106663500726404) (lf 7305658340891777351716) (lf 106663500726404) (lf 106663500726404)) (lf 1414164371814629402) (lf 1099008067021611234) (lf 109963645616186)) (node (lf 117108525670547) (lf 113263121064130) (lf 2007251) (lf 90169080578080)) (node (lf 53330676293661) (lf 14966972619) (lf 3277119) (lf 5534689831825006821388)) (node (lf 130303739076749) (lf 123159866671304) (lf 3539325) (lf 7674584206371291693076))) (node (node (node (lf 1155085) (lf 936838887815807012) (lf 1155085) (lf 1155085)) (lf 11732417495893935505438) (lf 131407143526599) (lf 116561923440716)) (node (lf 1269787) (lf 119311039013063) (lf 1693419988264583256) (lf 972867688593031204)) (node (lf 15235113123) (lf 114912724066449) (lf 3195211) (lf 8781316788803793485836)) (node (lf 7449468967) (lf 122060489179290) (lf 7822338307344378200092) (lf 7969930269934786052116))) (node (node (node (lf 1695889) (lf 936849888703545382) (lf 1695889) (lf 1695889)) (lf 175926223028272) (lf 136904835916005) (lf 666609719791747084)) (node (lf 18143888236565) (lf 120410416455883) (lf 15973728446) (lf 936845488643768368)) (node (lf 15503581351) (lf 14698569875) (lf 3375457) (lf 7969732107153134878732)) (node (lf 106114751783085) (lf 15101321423) (lf 116559775957036) (lf 84666959003674))) (node (node (node (lf 14027202705) (lf 891809487940780080) (lf 14027202705) (lf 14027202705)) (lf 15235375299) (lf 893005) (lf 936830095480979476)) (node (lf 2214846487) (lf 129756131049612) (lf 3293455) (lf 130851011412036)) (node (lf 1417261) (lf 6510288981) (lf 3359091) (lf 693635711039127572)) (node (lf 12416606359) (lf 6913040483) (lf 1572928) (lf 936845484885409824)))) (node (node (node (node (lf 4630814725) (lf 8560054952304818077732) (lf 4630814725) (lf 4630814725)) (lf 102816351084699) (lf 1099008067021611172) (lf 125357211287616)) (node (lf 116558232961156) (lf 126457663250626) (lf 1728691) (lf 9127362592)) (node (lf 3422855203) (lf 16040845519) (lf 3440961) (lf 6124985642184786214924)) (node (lf 8707709976289488486540) (lf 1117015867454554312) (lf 7527046286976412385308) (lf 6494019607249497178132))) (node (node (node (lf 95118293082253) (lf 7969930278730879074340) (lf 95118293082253) (lf 95118293082253)) (lf 12953575611) (lf 1071984270166999238) (lf 119860995244116)) (node (lf 10404369013426501148690) (lf 128106595147913) (lf 136905574121656) (lf 91268592468006)) (node (lf 6778363941) (lf 941365585509941392) (lf 3211601) (lf 693631312992616460)) (node (lf 12819243183) (lf 6241869901) (lf 112160655638556) (lf 6125057705276382412822))) (node (node (node (lf 113261375897744) (lf 1071957877524906022) (lf 113261375897744) (lf 113261375897744)) (lf 106115557171377) (lf 136355080093924) (lf 747674513084563468)) (node (lf 10478164980977407000588) (lf 119860593524939) (lf 3227907) (lf 108864000294982)) (node (lf 7046832167) (lf 102762974726248130400632852) (lf 3375461) (lf 7969759128750899150860)) (node (lf 97318457409680) (lf 1008928926708908190) (lf 8265006130714777223212) (lf 6125057707475405668378))) (node (node (node (lf 10134659219) (lf 7969885249331675054128) (lf 10134659219) (lf 10134659219)) (lf 46734412161093) (lf 15906676941) (lf 82472499150870)) (node (lf 4228112411) (lf 5436465223) (lf 3277083) (lf 1044943974328762438)) (node (lf 26941055082509) (lf 8120967257) (lf 3424633) (lf 738671705165398036)) (node (lf 12819259559) (lf 15369789603) (lf 123158993305676) (lf 114361557975072))))) (node (node (node (node (node (lf 1161964990027153412) (lf 936859778536783904) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 101167016493206) (lf 57731139018789) (lf 1785946)) (node (node (lf 12013723795) (lf 972891881070067792) (lf 12013723795) (lf 12013723795)) (lf 97926090784102505085681668) (lf 1648378493358686254) (lf 936831194992607254)) (node (lf 12819095707) (lf 6375989319) (lf 3227943) (lf 972891877848842320)) (node (lf 130304007577771) (lf 66526963769429) (lf 3187075) (lf 891794094777696276))) (node (node (node (lf 11074117765) (lf 7969786163542802956324) (lf 11074117765) (lf 11074117765)) (lf 12685107373) (lf 61029808136231) (lf 8412634141893413404744)) (node (lf 253975) (lf 48933703852103) (lf 2040053) (lf 747687707224096804)) (node (lf 11476967587) (lf 12396644407632502292496) (lf 3227973) (lf 666609715228344332)) (node (lf 3288719399) (lf 12765561280206010400794) (lf 123155772080156) (lf 101165002424340))) (node (node (node (lf 112711552966797) (lf 828755801064947750) (lf 112711552966797) (lf 112711552966797)) (lf 12953575583) (lf 1908841) (lf 126459138850916)) (node (lf 120409073885339) (lf 972891882211819656) (lf 2007229) (lf 1044926382142717990)) (node (lf 125355869642914) (lf 696403) (lf 3490133) (lf 101164465258508)) (node (lf 12819226791) (lf 6241820749) (lf 119857237147676) (lf 792716002353086486))) (node (node (node (lf 5436088337) (lf 8560081977201117233194) (lf 5436088337) (lf 5436088337)) (lf 4765294659) (lf 7449698347) (lf 693635715602530324)) (node (lf 86321998758028) (lf 42336231399437) (lf 3178765) (lf 130854232850542)) (node (lf 10994520702001000833058) (lf 6376071239) (lf 3359083) (lf 891789696731480076)) (node (lf 1532083) (lf 12986944728738600517664) (lf 116559775957036) (lf 792723697592205344)))) (node (node (node (node (lf 1335443) (lf 1044953867785797664) (lf 1335443) (lf 1335443)) (lf 16644571321) (lf 128108474425509) (lf 136354743648356)) (node (lf 7748434236364146507923) (lf 127007083520195) (lf 958563) (lf 84671522701338)) (node (lf 14966841503) (lf 14966989007) (lf 3309867) (lf 1044953869933412440)) (node (lf 130304007577765) (lf 136904298930389) (lf 3416479) (lf 6272631656766815633428))) (node (node (node (lf 109960827576452) (lf 101166076166180) (lf 109960827576452) (lf 109960827576452)) (lf 12684992669) (lf 131407277777095) (lf 9150539933640156676168)) (node (lf 5972877333) (lf 57729796874309) (lf 2039929) (lf 891802895300214820)) (node (lf 12013854883) (lf 123709085573325) (lf 3293511) (lf 7969660049559096819724)) (node (lf 4228243499) (lf 120410684874907) (lf 105563585773596) (lf 936830091722784788))) (node (node (node (lf 1216014783430770704) (lf 101166210383910) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1564831) (lf 8121032805) (lf 1103463281961631756)) (node (lf 981886983818403986) (lf 1663051) (lf 1949918) (lf 101166882029616)) (node (lf 1324114368627269666) (lf 14295916739) (lf 3391835) (lf 972854491231813644)) (node (lf 1450033) (lf 6510338139) (lf 136349911810076) (lf 936849887629803542))) (node (node (node (lf 14026940557) (lf 7969930282029413957674) (lf 14026940557) (lf 14026940557)) (lf 14161600707) (lf 1630362445313294378) (lf 792714907404861460)) (node (lf 103364630315148) (lf 130306155323533) (lf 3211535) (lf 118756383326276)) (node (lf 102266259734699) (lf 12618104422856315781190) (lf 3285391) (lf 8560181039900245147660)) (node (lf 12550824083) (lf 15101313232) (lf 136350985551916) (lf 1044926379994693664)))) (node (node (node (node (lf 1089541) (lf 7674593222366639472676) (lf 1089541) (lf 1089541)) (lf 1414164371814563866) (lf 9003074085041039229092) (lf 116561118134336)) (node (lf 117108525670533) (lf 1035941177416278210) (lf 2007219) (lf 91268592222240)) (node (lf 6510092321) (lf 16040714443) (lf 3309887) (lf 5682263784414951669772)) (node (lf 6936768500368374268044) (lf 136354476007636) (lf 3383707) (lf 8560027921910960783380))) (node (node (node (lf 9887797112474236461060) (lf 1044925280483311652) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1432179870104141854) (lf 131407143526567) (lf 119860458373196)) (node (lf 50031738724379) (lf 128107132035271) (lf 1693419988130267224) (lf 1044925282631090212)) (node (lf 8338730055520019054755) (lf 123709085556881) (lf 3244363) (lf 6493929530858903093260)) (node (lf 7449600047) (lf 120410617757850) (lf 8043699236229295472668) (lf 8191291198819703324692))) (node (node (node (lf 1433759) (lf 972878685722574886) (lf 1433759) (lf 1433759)) (lf 175926223028256) (lf 128108608659657) (lf 693631317556019212)) (node (lf 18143888236557) (lf 120410282221763) (lf 15973728446) (lf 972874285662797872)) (node (lf 126455515504802) (lf 981901281160872082) (lf 3440993) (lf 8560027917512914272268)) (node (lf 106114751766673) (lf 15101321375) (lf 123156845821996) (lf 891797393312579610))) (node (node (node (lf 936845489248239752) (lf 936845484885573680) (lf 936845489248239752) (lf 936845489248239752)) (lf 1017928978064261315) (lf 892973) (lf 972858892500008980)) (node (lf 4228128799) (lf 129756332400780) (lf 3326223) (lf 909835985507401798)) (node (lf 26941055131685) (lf 8120901717) (lf 3252619) (lf 7305604288900155785236)) (node (lf 12819308711) (lf 827491) (lf 1638472) (lf 972874282441244704)))) (node (node (node (node (lf 9463472261) (lf 828759099465662500) (lf 9463472261) (lf 9463472261)) (lf 855787295844221098) (lf 1892455) (lf 136352327729216)) (node (lf 954848892909928580) (lf 1646665) (lf 134155586912434) (lf 108860778528800)) (node (lf 2886000675) (lf 1712209) (lf 3522881) (lf 6272559594774731063308)) (node (lf 8707709974640019669132) (lf 1794139) (lf 8043555121041219354652) (lf 7674611227969055965204))) (node (node (node (lf 112710479126669) (lf 8191291207615796346916) (lf 112710479126669) (lf 112710479126669)) (lf 12953575599) (lf 1071984270166999206) (lf 123159530176596)) (node (lf 102815008792731) (lf 128107668971721) (lf 136905573990584) (lf 891803994811842598)) (node (lf 55528357404677) (lf 1008921229322190992) (lf 3244369) (lf 7305604284502109274124)) (node (lf 16040468655) (lf 6241869853) (lf 9150503880653881835548) (lf 6493992586751244533782))) (node (node (node (lf 1187857) (lf 8560226090190170095654) (lf 1187857) (lf 1187857)) (lf 106115624304824) (lf 128108541542600) (lf 101164466110476)) (node (lf 10478164982626875768844) (lf 119860593516738) (lf 3318163) (lf 111063023550538)) (node (lf 7046832165) (lf 119311307530389) (lf 3391845) (lf 8560054939110678544396)) (node (lf 105564995960976) (lf 1843297) (lf 8412580083304722071596) (lf 6493992588950267789338))) (node (node (node (lf 10403094675) (lf 8560181059691454447664) (lf 10403094675) (lf 10403094675)) (lf 55530505183301) (lf 15906676909) (lf 738672811387944982)) (node (lf 6375596059) (lf 6376005711) (lf 3293467) (lf 1071965572093034566)) (node (lf 11068532859376786292772) (lf 794713) (lf 3449251) (lf 747678904554356756)) (node (lf 12819259543) (lf 15504007363) (lf 1671244) (lf 127555697704992))))) (node (node (node (node (node (lf 1204357) (lf 972891874627551264) (lf 1204357) (lf 1204357)) (lf 104465954029718) (lf 107598678076773038304280644) (lf 125359358771296)) (node (node (lf 14161207443) (lf 8560262132181328658494) (lf 14161207443) (lf 14161207443)) (lf 97926681079912863791333380) (lf 16040911055) (lf 972859992011636758)) (node (lf 14966579355) (lf 7449731143) (lf 3309863) (lf 999913475613114448)) (node (lf 130303739125925) (lf 6510288981) (lf 3219847) (lf 936830091722489876))) (node (node (node (lf 11074183301) (lf 8191147092427720228900) (lf 11074183301) (lf 11074183301)) (lf 12685107357) (lf 131407277777123) (lf 112163608428616)) (node (lf 10671546515) (lf 57729796874311) (lf 2007269) (lf 792723703497883684)) (node (lf 12013838499) (lf 12396644407632502259728) (lf 3162439) (lf 7305577262904345001996)) (node (lf 4228259887) (lf 122610245066955) (lf 125354795368476) (lf 891813891221798932))) (node (node (node (lf 774704907479523460) (lf 828759099599880230) (lf 774704907479523460) (lf 774704907479523460)) (lf 1564859) (lf 7047274597) (lf 136354743648356)) (node (lf 837756402579759250) (lf 1044949476249747592) (lf 1941693) (lf 101166479376426)) (node (lf 1026915284114751620) (lf 6107603027) (lf 3359063) (lf 76970377609228)) (node (lf 16040452263) (lf 6241820701) (lf 8486511165991677591580) (lf 7305703369191469744150))) (node (node (node (lf 5436219409) (lf 972878685991010346) (lf 5436219409) (lf 5436219409)) (lf 5033730115) (lf 1630363545496207434) (lf 81372987523092)) (node (lf 103364630364308) (lf 44535388872717) (lf 3195149) (lf 108860778528836)) (node (lf 102816082665643) (lf 5973270551) (lf 3391851) (lf 936825693676273676)) (node (lf 1466531) (lf 123710025179345) (lf 8412724198492798189612) (lf 1044925280483049504)))) (node (node (node (node (lf 1597587) (lf 828753601907441700) (lf 1597587) (lf 1597587)) (lf 1531963) (lf 130307497681061) (lf 1884262)) (node (lf 1220629) (lf 127007486189767) (lf 13651122103079349665842) (lf 936833394015862810)) (node (lf 4362346525) (lf 16040730831) (lf 3391789) (lf 1071975467697684568)) (node (lf 130304007577741) (lf 136903762026697) (lf 3441021) (lf 6493992585651732906004))) (node (node (node (lf 13422895236) (lf 972878685588357156) (lf 13422895236) (lf 13422895236)) (lf 864795044787617948) (lf 131407277777063) (lf 8043735291414593568844)) (node (lf 5972959255) (lf 57730333745221) (lf 13872496543863466164312) (lf 909817293809729572)) (node (lf 15235080355) (lf 123709085573321) (lf 3342663) (lf 8191020978444014092300)) (node (lf 7449468971) (lf 122060489244874) (lf 7527172387765978988572) (lf 7674737328758622568468))) (node (node (node (lf 1302673) (lf 891813892429758502) (lf 1302673) (lf 1302673)) (lf 1581121) (lf 7047258185) (lf 114357061681184)) (node (lf 981886983952621714) (lf 6107537483) (lf 1949886) (lf 96766150606896)) (node (lf 11745419427) (lf 14295916691) (lf 3473755) (lf 6125057699778824273932)) (node (lf 35737416622125) (lf 15101321435) (lf 105564659515436) (lf 8560262110191096102934))) (node (node (node (lf 11879456905) (lf 8560262121186212380714) (lf 11879456905) (lf 11879456905)) (lf 15235342531) (lf 1941613) (lf 101165002981396)) (node (lf 1302559) (lf 129756332400842) (lf 3244303) (lf 122054918258756)) (node (lf 102266125508770) (lf 12618104422856315781142) (lf 3309935) (lf 8560226075896518934540)) (node (lf 12819308723) (lf 15101264080) (lf 1523770) (lf 96761587040288)))) (node (node (node (node (lf 2483134469) (lf 828755800930730020) (lf 2483134469) (lf 2483134469)) (lf 105015911276699) (lf 1099005867797004452) (lf 8486511185782886891584)) (node (lf 85771907383428) (lf 126457260597442) (lf 1859795) (lf 96766150443040)) (node (lf 1335331) (lf 14966972615) (lf 3350935) (lf 666609712812425228)) (node (lf 8707709976289488486564) (lf 136354006204616) (lf 94568469331996) (lf 828753600833699860))) (node (node (node (lf 9887797121270329483268) (lf 7674737337554715590692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1432179320012783646) (lf 127008828350631) (lf 123158993305676)) (node (lf 10404224882845128286226) (lf 114912455614601) (lf 136904835801273) (lf 792724803009511462)) (node (lf 1351717) (lf 123709085524113) (lf 3342667) (lf 7969669056758351577100)) (node (lf 11879702699) (lf 6510321755) (lf 8265060165114212745244) (lf 8560226080294565445652))) (node (node (node (lf 1695903) (lf 999900283486847014) (lf 1695903) (lf 1695903)) (lf 106115691421881) (lf 136904835915977) (lf 76974941011980)) (node (lf 15944730714125) (lf 981897982156300482) (lf 3187075) (lf 1044931879700856880)) (node (lf 3288653861) (lf 1744981) (lf 3490145) (lf 828753600296828940)) (node (lf 864788446912544912) (lf 14967070927) (lf 1409068) (lf 936833390257373210))) (node (node (node (lf 1204243) (lf 1044931877553078320) (lf 1204243) (lf 1204243)) (lf 55530236715075) (lf 7315693645) (lf 1044916486538067988)) (node (lf 6375612447) (lf 1695823) (lf 3195163) (lf 936857583271673926)) (node (lf 26941055131661) (lf 729173) (lf 3375481) (lf 7674539170375017906196)) (node (lf 12819308695) (lf 15504023779) (lf 116561923440716) (lf 1044931877552914464)))) (node (node (node (node (lf 10000343173) (lf 792723698934480932) (lf 10000343173) (lf 10000343173)) (lf 855787295844221082) (lf 61029942616135) (lf 7822338331533634011208)) (node (lf 116558702747780) (lf 44535120453701) (lf 991349) (lf 114358336749600)) (node (lf 3422871587) (lf 53331750395977) (lf 3547567) (lf 6493920523659648335884)) (node (lf 8707709976289488437388) (lf 52232909840411) (lf 8264916049926136627228) (lf 7969759133148945661972))) (node (node (node (lf 112711552868493) (lf 8560226089090658467876) (lf 112711552868493) (lf 112711552868493)) (lf 12953575583) (lf 1044962122311188646) (lf 9150593983432754987092)) (node (lf 120407194837147) (lf 119311039013001) (lf 893021) (lf 909818393321357350)) (node (lf 125905692565667) (lf 1008921229322158224) (lf 3342673) (lf 7674539165976971395084)) (node (lf 11745452199) (lf 6510321749) (lf 8043735265026314502172) (lf 7674584207470803320854))) (node (node (node (lf 3288473613) (lf 8560262118987189125158) (lf 3288473613) (lf 3288473613)) (lf 106115624304816) (lf 136355080093896) (lf 972854494453497868)) (node (lf 86322065875085) (lf 1679437) (lf 3350935) (lf 114361558433872)) (node (lf 162734700625956) (lf 134154915848402) (lf 3424613) (lf 828759097855049740)) (node (lf 105564995944592) (lf 53332689952801) (lf 109962706092076) (lf 828753601236353050))) (node (node (node (lf 12013707411) (lf 8560226095687728234544) (lf 12013707411) (lf 12013707411)) (lf 55531042054213) (lf 15906480301) (lf 747680010642702358)) (node (lf 4228112407) (lf 7449747535) (lf 3326235) (lf 936859782294929482)) (node (lf 11068532859376786292748) (lf 8120901705) (lf 3473785) (lf 792714901499150356)) (node (lf 12819161239) (lf 15504007331) (lf 125358553464916) (lf 118753161936928))))) (node (node (node (node (node (lf 1335429) (lf 999913472794427424) (lf 1335429) (lf 1335429)) (lf 104465551376534) (lf 107598678076773038304280612) (lf 1835104)) (node (node (lf 12013756563) (lf 8560262138778398425162) (lf 12013756563) (lf 12013756563)) (lf 6912811079) (lf 16040911023) (lf 1044917586049695766)) (node (lf 12819095703) (lf 14027448523) (lf 3375401) (lf 1044949471886901328)) (node (lf 103915728511141) (lf 8120967257) (lf 3375485) (lf 972858889278324756))) (node (node (node (lf 110510650499205) (lf 8560081973902582349860) (lf 110510650499205) (lf 110510650499205)) (lf 12953559213) (lf 128108608643271) (lf 8265096218100487585864)) (node (lf 10604437650) (lf 57730333745223) (lf 2007253) (lf 101166076723236)) (node (lf 15235063971) (lf 12396644407632368042000) (lf 3211591) (lf 7453151215494289850380)) (node (lf 7449485359) (lf 122610245066907) (lf 1277980) (lf 936849887495585812))) (node (node (node (lf 918820095555379332) (lf 7674638259462424887334) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819325087) (lf 8121032807) (lf 136354877866086)) (node (lf 981871590655615122) (lf 1044953874296258696) (lf 16376496316) (lf 936842190108885034)) (node (lf 125355399856260) (lf 745555) (lf 3490135) (lf 891789696731185164)) (node (lf 16040583343) (lf 6241755165) (lf 123155772080156) (lf 7674638250666331865110))) (node (node (node (lf 9731940489) (lf 972870983906525226) (lf 9731940489) (lf 9731940489)) (lf 5033746499) (lf 1630363545496207402) (lf 738671711876317204)) (node (lf 103364630364300) (lf 130306155323595) (lf 3326221) (lf 111059801817156)) (node (lf 837765199746654370) (lf 6375923735) (lf 3441003) (lf 1044912086343778316)) (node (lf 1466515) (lf 123709958062288) (lf 123156845821996) (lf 792724797103849504)))) (node (node (node (node (lf 1597603) (lf 747687702660694052) (lf 1597603) (lf 1597603)) (lf 34638576050203) (lf 130307766132901) (lf 2031736)) (node (lf 5704491029) (lf 127007486173379) (lf 2007267) (lf 1044919785072951322)) (node (lf 6509830173) (lf 13893198023) (lf 3391803) (lf 1044957168468295774)) (node (lf 103915460010125) (lf 136904298930377) (lf 3506557) (lf 828752501322055700))) (node (node (node (lf 13422952585) (lf 891802890871013412) (lf 13422952585) (lf 13422952585)) (lf 1564735) (lf 128108608413863) (lf 8265096220299510841420)) (node (lf 5972959253) (lf 57730333810761) (lf 1693419988264583272) (lf 936838891574001700)) (node (lf 12013887651) (lf 123709085556937) (lf 3162443) (lf 8559955859918876213260)) (node (lf 4228243495) (lf 122060489244826) (lf 8043681221830785957916) (lf 7674755343157132083220))) (node (node (node (lf 1433745) (lf 909828290939273254) (lf 1433745) (lf 1433745)) (lf 35738356162593) (lf 8121032777) (lf 1103509466550960216)) (node (lf 1286173) (lf 12175256455500821782594) (lf 1818814) (lf 891809492369981488)) (node (lf 15503515811) (lf 14698569923) (lf 3318163) (lf 828752500785184780)) (node (lf 4362477613) (lf 123710025195679) (lf 112161729380396) (lf 101165404782618))) (node (node (node (lf 14026940553) (lf 972878686393663536) (lf 14026940553) (lf 14026940553)) (lf 14161633475) (lf 893029) (lf 81372987818004)) (node (lf 2214846491) (lf 114362968260748) (lf 3260687) (lf 127552476479556)) (node (lf 102266259726498) (lf 1777753) (lf 3482023) (lf 828747003763834900)) (node (lf 12416606375) (lf 1859683) (lf 125357211287616) (lf 891809487940616224)))) (node (node (node (node (lf 4630618117) (lf 7969759141945038684196) (lf 4630618117) (lf 4630618117)) (lf 105015911211163) (lf 1099008066820260004) (lf 123158187999296)) (node (lf 116558702747794) (lf 126457663258823) (lf 1859763) (lf 12349145120)) (node (lf 2617548835) (lf 16040714439) (lf 3408193) (lf 6051198665889813790732)) (node (lf 8707655931444491223180) (lf 136354476007624) (lf 7084324429206577840156) (lf 7674593213570546450452))) (node (node (node (lf 9887797121271134814221) (lf 8560181053094384680996) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12953575611) (lf 131407143297191) (lf 125358016593996)) (node (lf 10404368998033204142098) (lf 119310502125705) (lf 136905574121688) (lf 101166210940966)) (node (lf 55528357404707) (lf 1008921229322191048) (lf 3178833) (lf 828747003226963980)) (node (lf 11879702695) (lf 6241869909) (lf 8412634117704157593628) (lf 936831191234117654))) (node (node (node (lf 1695919) (lf 1044936279760633894) (lf 1695919) (lf 1695919)) (lf 106115691389105) (lf 136904835899593) (lf 738667313829806092)) (node (lf 18143888187405) (lf 113263389532354) (lf 3195139) (lf 12349145156)) (node (lf 7046750245) (lf 102762974726248130400632900) (lf 3514795) (lf 828755799320117260)) (node (lf 105564995961004) (lf 14967070879) (lf 136350985551916) (lf 972862187813208090))) (node (node (node (lf 1812127763) (lf 7674737344151785357360) (lf 1812127763) (lf 1812127763)) (lf 55531042021443) (lf 7315693613) (lf 693636815114158102)) (node (lf 2080595991) (lf 5436465227) (lf 3244315) (lf 972886380290703430)) (node (lf 24741897609229) (lf 6510288969) (lf 3408249) (lf 7969687075554907602964)) (node (lf 12416508055) (lf 15369789635) (lf 119860458373196) (lf 108863999754272)))) (node (node (node (node (lf 11074084997) (lf 7305703376888051138596) (lf 11074084997) (lf 11074084997)) (lf 855786745484361882) (lf 61029942616103) (lf 8043699260418551283784)) (node (lf 1237015) (lf 48933166964805) (lf 958565) (lf 118756383326240)) (node (lf 6644097059) (lf 101553310987325458780586000) (lf 3178821) (lf 828743704692031500)) (node (lf 1433647) (lf 12765570287955625001034) (lf 102265050841116) (lf 7674638249566820237332))) (node (node (node (lf 95118293049477) (lf 8560262117887677497380) (lf 95118293049477) (lf 95118293049477)) (lf 1581247) (lf 1071984270166769830) (lf 136353669906516)) (node (lf 102814874558611) (lf 128107132035209) (lf 208914994790492) (lf 936839991085629478)) (node (lf 125905692565637) (lf 1008921229187940496) (lf 3391829) (lf 7969687071156861091852)) (node (lf 12819226795) (lf 6510321741) (lf 8265096193911231774748) (lf 8560027923010472411158))) (node (node (node (lf 5435957261) (lf 828759099868315690) (lf 5435957261) (lf 5435957261)) (lf 106115624272048) (lf 136355080077512) (lf 1044912088491556876)) (node (lf 103914386186389) (lf 44535388921925) (lf 3449251) (lf 118759604944984)) (node (lf 1400875) (lf 134154714497172) (lf 3457381) (lf 7969786150348663422988)) (node (lf 1466419) (lf 53332287299617) (lf 8043699245025388494892) (lf 8560262112390119358490))) (node (node (node (lf 14161191059) (lf 8560262124484747264048) (lf 14161191059) (lf 14161191059)) (lf 55531042086981) (lf 130307430383788) (lf 792716006916489238)) (node (lf 6375596055) (lf 5302214727) (lf 3440925) (lf 972888579313958986)) (node (lf 97318390292645) (lf 729161) (lf 3506553) (lf 101165002129428)) (node (lf 104465954128038) (lf 1035953273856082082) (lf 1736788) (lf 972886377069330464))))))
set_option maxRecDepth 524288 in
private def p16512 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x81a4bdc22112f526a62d2808f0bf9269e11084c6934b007401649a3871a04b24d0c3f30809267e11f84ce933b0fd44ce4545845611f4021819886db15141b64993878a023c4c9499d88a610423abc1790ead266e0d4852e8b1316241f1477f865e0fb23b7c77f0ede034c38f4999871204b24cbc3f3080d26561a2835893270d0c1ba83588e7b109424d44e189c20d622a0c0d701a21cf226cc54109b1264606a874a931f06f40948152826306dc468412f825e04c424d498d80e20cea4c5c317052d262644b84ae88130fcc204498785c20b7c3914985804a02622c4c5550b11260e0df80589303021c066497f87f6126a4bec305083a0a224bac05700a2054c003802a83bb0c3c4ba41d783ba013c0eb497b846e078c10d49798896182204ec07b0189025e04e8005012d25de1a4812c92eb09a4149497380d601224b8c34906bd25be2bf84b08a8315041ac496d8a4214e2490c4a5124125ae049835e92d30fe41fb801092cf0d241d649658446131a4abc3b712ad146628c825292c70dcc4ad4961845e094a4afc8eb09592576091816892b723ac258495987e611aa4abc34507452556002814092a7230402c4951898a0bb24a7c025028d14460d2824f0a21253602e82e3002e00d2489c05d05c6005c489494b837625261868488928f040404080c4928b11f41784891874e22424a1c05f002e0b9401a4941818a032404483ac927f076402b8338927b0af4017493b87360f6249cc00d00fa01fc14c84318862126a49bc26d04d6126a05ac1ab016924d60dc8257126124ce1848292926301c40ed492f8016025212cc259098d24b6002802883ab06ec0ea492b8372042c48b4929814e003414841fb83f6126a493c3150531249618a82969247041c2c14903862a0a4247ec2e5006522a603788a891630c24148459388560a620c8c191031e131a2c8c01f0051163e210819784c60a220c9c197098a064a2c6c537063d12fe25f851b04a5162e07d852e87c316242aa83e08b0b01e447480a68b0701e4053457385360e5a2b8c4b508b915be17d88fc8adb00944584569804a0502204c49f08110d662508358895f127425744b3893a12ca1abc4a106ad101624f8404880f127c20345578b1615c2286c58b0a19000e2b980028a5f160c481451d8b0614ba28dc51d0a3515562ab85548a8f155c2a345438aae150a2b1c56f0ad1157e2b7855e891b164c246453d8b26158a28ac5150a79153e2a7856c8a43161429044bf8b2212fa2c4c58f097d15c62c484be89b3163425f448d8ae21232001c4d9000508c610780f9035608c2209c4a5082512de25184b6882312942084419894a106220ac4a50829105e252841686c3129c1b0435f894e0d7a25cc4a3097122be13488ae914b007c45248dd80de2372490c479098d22561138894923f11f417645138a9e144a29ac5150a6924760cd891b80d2076a45cc01f117113be00f802a809713bc02545058036141248cc2b90055245e038830b00b1245600380289227235c01a44e980d603aa26ac04b09aa13a2488c071121d14c62c28530921f06d402c490d80d2242e0db80589213014402b81d8920f153c2b68482920b01440ed44f389e6012a451c04d00a607622b5c3dd1145144602584ef0ad61444118490389d2012a480c20f046923fe012809491fb0f7419245658ad6144226bc0030096159426b450b8a9e142a47dc0a7020e07fa47cc3dd05f6228a47bc109014d148e2b9852291c30974105452d8a2a14b246bc8e1009513ae275804a816b083c02588d70169228e0258325114613a2472c02511c923d6107816291e7014c479450f8b16143a479c04d03b523c600e88b891df14f428a84e68a3315e428c44dd89ba14f2476c4af11d712fc2bb858b0b1123a602688da89c313842a1457b867e0f8a2a5c58b0a9515e62bd857889e313c4025453f8b1614fa473c30d00b1237e03388de91cb04840a045098b06142245bc01f116d238e08d84230295140e2b9850289cb161427248e189d2160c27148df8036011226ec04b09ba13ca276c4ed009514a62b9852891bb007c45448db803a00a246cc30700b113e62b584f889eb161427a45258b06149246bc4f50acb1614275450580ce00a226dc4db0a0905262c585648287050c003814891ab020406648d383862346090815286bb00240078140825b129c1ae412b825604b424d48c184522302467c4a3071a115425b44e189c215fa466c4a7098d232e1e0810f07c5137e01d82f284a315e426f851904a1135626a8537064112ee25182090975232609280108963127425845418af615022a4c5930a91231e262825c8a8b164c2a248c5801600341ff48c3826207040b448c18076039a45fc1bf02cd22f60de81688aa711e4176433f8af215ec2a94337866e014419f48bb8472087245cc06d005122de160802c916b0c3c13482da916701e404a48b1812a002c0a3455d844e131a093c4bf0aba15ec2c64125824a049c24d48af861e0a42456c31105b522ae03f835291530afc01548a7894612ea452c06d0055228e2c18536914311f4248889f8456131a44ec491113708a42634587873e12fc2a485930b0d22660e0816a912f15dc2adc58b0ab5225623e84c691270cb419a805891230224063488f86f20dcc31d488d86960d34008488b868e0e7a256c49d0959) (q (ReplayFast.packedGroup 6 0x2ae60e1815285a70b4c17646f785421bda060c35101822ae453a83b295730ebc0608010956f02f41d74ab59562126a556caad0d4d2ace101886f810a126a416c86f105a05cc4324ab183ca2ac2556caad0d952ac60f38010955f07140a94aad82aa1ada1bbc38506ed2aae03e807f09352aa60f381fe95432a843654a77894229da553c10501cd2a9601c80e69547016401c89b09543056435b4a9f8bf60c7618e85f2869f0d3c16b4a9d8376133254dc37d0be518ae1ba862a8c7f0dd431f42e785ce131a315c37f0c55057e0af8a9a9533029c54c4a9b859611aa54cc20b040918e631c83b90c612a5e1c7824788aa12da10ec225048e02ec10e49fd86660cac02c44dd87f627f2061c0c30439101e26e8406952b0ef42ff436d86da15d244bc46f112d2a4e477831e932f0194190455f8a3a138a26ec55f09b9150e2a184b2912f12b42a1c897132d10262a184088a67133c54783d88007000c1808533059d2a46239846f0bd1119e1f98466951f1334546c319099d2a2e1ea82d107612a2618883d892b30c4c45d82da8a9b0ca44ac44658a9a1192543c0e501ce2a1601080989507115c25b4a0f87ea283a536c5d5039e17c2314c00714d90dde1bb862895030f2453fc22f099d29f61fa8a7b88f2104253cc00b001e0d4a53bc3bd07c129d618882d68c6b0f0c31a4a73877e18c2538c3f50829258e254896294df12941fa849a8c3b18741df862694db002c04c4a6b83d2086a4b7c00f00120fdc4b74a6985b2299e1888313099529961cb812c94c7113c2f94a45888e1832509c49d142517de1df83b50bed07ae0f4821c817f089452780bf044a293c52280bb014d07a60f481eb002128a651482f094c30bc4035833c94bf07042664a5d84e60042522c1e3048a291410348c38436230c24d4a5b8472133a4d5c23703c626aa52cc43d0876295e18b829094ab11e44ce4a53894a11e44e04a51824a05021d1c0b10745293e0f18245043929360f182450435292e1fa8443082920ee23c84168f7b20ec3de8367106929260878588948f0084022460187fa126a2fcc5f907721802522c8bd0435290e24a8a4292b712744ad4a43829e11024afc49d12bd16862d085f9078e168a2d0c3bf07821682520c349147f00941af4a3d8946078c24d4a19943205a251dc1e3043d26262378989134111de23b855694330fe450c49bd82aa1c6245dc26f1379173e23984710b9d18be11081e3117516fe2da862f0b620efc2df462f87820f1c31745b587860ef41e285b4897f044425f4a39860e0b5a51bc245099d28d60f1897e946709a418782d69463049c2034a2f86960d2416d4a2d80a20b6a515c88d025928a616d830705e5289e24e849f0c15117e22f8418944b003400480989447002c0664959866201622b0c46f12b109c613882da8a87150c2b04a2182020204063457d88a215f22a8c4b50d2d15262a48550943f00240a34a1d83a6067250dc4a3098d0cfe19f84b29433048c20b4a17827e105a50ac129037a05ba27fc57909fd284e47584b293db11bc30440b581f202d2480c1ab120124e618b8938881311bc20449bf802a27b207dc0fb137d23f602f88fc91eb06ac47a456f80c615ba471c1ad11c527ee17b89fa938f02044e3491980da24621d3c105074d2246082889094230c640e08058941f114425c81f3087528360f181fe941708fc2664a09801600140a34a07892e10f24dcc499040526460e084888faf046c4dc409b804a026a2d9c3b70b65102613f84088c6f11c423786368b670f141e185b28e7f1cfc4c887d6940b0fd421c4a0380da076a343c6a10d0e02a433a43a781120e9a500c349075d27fe082809c93fb0ff400849fb84ca0b7c16749c38856270a45ec129117927e62ca81390b4925b60db815285070be413182a905ca005c02f837506f60a0c4b6831e8c7b0dd41bd83810c79273603689cc93ef00bc016805113eb0024148440588ea101212cc2590415094612884b293e70f9449d49f18752031a4b7c141082d1cfe06b80d10e7d151e054869e86d712a41b5854712dd27be2088747892a0d7a36cc6d90dae0a7436e46e58e8e1b9437a82ab0df11d1e3a386ef053a1c1a4f6c179006915f61fa841089bb15f4259432389ba0c8a4f5c225018d279e4f386d893d312a425842a7854e0ab437249e7853e1b5a4f2c6f70dea0aa437249e38e060a7437549e185460a7c37449958df20a7c37747d3853e1b3a3a3c2a50e8d047e1db8994823b047c08e848c8e8f0a84374473b87e611bc20346d587ea104a361c6d50d85117e22f845d07ea105a344c6890fa603543a3468981ae034439d466388fa010c17946558932081a329c6530cca194406986628ca7194c32a80d50d11194e06b80d10ca5277e23d855c93bb082425c49db88f6131a4ecc1550da5275e33f80ab0cd5275636f80ad0d01274e05486808dab055436a49d18d26056434a49cf88f610624e6c2c1005d272e0b7816903c62726111821c938f040405349c5825a02624dac01b1369148e16782830a4614ca4e1c31705250e9e1d380cc9383089426349bf873a02e24dec271093526ee0038094937306a40a549b781ba02724dac0670055146628c84b29367037c04e49b18456039c075807b019926be189827105ad26b619983ea8ac700ec19982f28a9b158c2a649ab814e) (ReplayFast.packedGroup 6 0x2cd438e409f82ae056438b88a50e3900ae328871501da1c9402a804d013e1c440158109122a1cb22c8c0630e2903b63288b4711721ca417c8b490e2203b42c887190e2a018c0838721035e13b429481090e5a163c1b1872a969322e439482f90b221c640768b490e561c5403183670e5a042c39081af09da14a43288b470b1f0a6c160872f0b1e1c8a5a4c0ad0e2922e62c887190ca22d243978b4d11721c725a6cb490e5e16445a5c1590e312d2632882bf168f01340174b25825e05ba4fac0610e2900ae15b89f50055164659286510e2a027e026809f015a00bc160872a813f027c39780130e3a056c2c88716968b06cc29349158e561c5405687110e3e24543958651009a00a400f8717168a055c3974b458ca200bc15c83630e492cfe135835e9647240438d417f82fe076253ac0290ca115ae1b384c90e59149e58c87208a432c8c009c06d00521c4439780090026007c2018b3f0e461cbc39482ab00da00bc5a082b70e4a0be4131856b0a4e148414282dd05c629d45a1c3670e592d0659e8714967f1c5449e8b3d815a1caa59dc26300c60be429d85150a520a2420d898f0e3606b427981fd81e207f2437c08310dd07f638880f303fa1c8259cc729166f01bc3284b3580da0162586c0f3034a14ba4bec1ab09d924460d181a90e3a244438d491583ee1c622b5c28912fa106c21087310e32245455744eb80ca0a7429d8ada87b72c9c27583db0e3913ae275872d00da2734014872b000a0d9447b871089d70d8c4e6872a87b70bdc031812907b61cb407a856a87b70f6c07880ef0e22271c38943db82520bdc03184eb0a6214bc29b83db00c62c3439543db858222dc38b89bd0e4a2cd41ed802f0e460134028893b13f526f6492842f137904a60cf81a10346069c38d871902521cc259ac537164e0be4599c987063d2cc638b8b2f82b61c72596c05100da1c7459582b902b61cba595c00f05212ca60328324964f0a743914b258e222c8e0fb871e95f70c4457d4b1983e61c7a151c15902aa1cbc38b86510546237439442a388460c1403289070e5e194445b872b0e2a2c341518b190a752c860fa871e963f22bc3934b1d874a0d4a58dc22501d52c662948b190511241e20e82a5034e0be458c8289120e14aa58cc2630e4522e60ab88b90e2d1dbe115803901d5111e223876e962f165404785d0962b0d1c2324b13930e1eaa171cb130f5e0b8c3944b1385ca0b7c3934b1184c625f2587c317137e10dc0078298961b0be41ef82a306492b6e16f8ada96170c5c14c48ef91de0c82550caa10dc1218635289d10d0e21840ac80a90cf927464e886a096132b0c0a14b07927a1a8a361c69102ae1a4a352c66b0d4a19d235ac08701891a960ac86688d471b0c35a86a30d6a1a92566c06f15991ad6361815b02ae1ad2351c1590d451cfe036802e86b30d0c1b983588e6f1cfc39b4b0587120d82232c2cd08e211941cf4b0382ee05d43c6489f88fa227a344c497087112fe1e084be8c871a2432144038e2e100c3914b018a520a2257fc38d06c11d1e3a3883a942f08ac29248c388f6285a302c3f9027a20ea2e9c6050272174a292c1d104b9147e292851e8433086444888c295fb129c44f4afb84de0e9416d4a8d95560042507c4a713ff07fc10181071566029a4a7c3b313fe0eb2495c47b06b9104e23d84128fa3283c26646c38d861aca3c1c4c501cd182e090894e8bf3132c49584cc8037006c2fc41838306075a223c783088e182a3e7c47908310ebe03d807f075d1e0e06b860a8f032a342444777838205ba3b9c309052d1dc612184ce8e8b0e2c25b47398e72035406887448e731ce406b87d08c87190c3924743801200aa39bc72b0eee034c3c346478ee2034c3c046438f06034c3b9460b8e86034439b444781aa1f3a222c4470889112e09c860a888f111c22586428c8b007c52844458c8a11143234af98cfe02b43694af78d6202b433d412b8256054a57acaab01292bce092894e95e308a40734129825210b40a94aef8736031a576c12f117d2bae026805506712ba60ef821095cf243c4bd486190c219aa572c0a90e3d24f6037893c95c7007c0a381410b8b11ec20845a98b8a044c2d44ae1803a026256fc30f04d20a6256ec3cd075d2b6e17b83208b130f042c44ad9871e12da56bc4b706de155c2c4851707920ba653f8252808f01ac18382e9008e002416a4ad585ba0b5a202c3bf0aad049e093840495a7125c10144e189c212b24dfc437155d240607c890088df010c4a2446788de119a4d0c46f1341017602e89be904711ec411451181e61442568c01f119111de24f847683a3074c0e88058959f132c0e384ce959b0074015494b890e1332268c94b09a12b2e1e983ea95930b441d642438486090402c4ac7879a0faa511c11107820f8a50ec03914391bde37586f70e1517e603380488bef17dc2fc49d387ee1042430c0a90cfd188611480ea8c3b18741de83c30c41217e1a4834d0199208e1fc813d0825205e07580e700f626120bdc16102f5205634b89d30cd91d7e1a5835e8eaf217c3ab881482cf288c0b347518ea221843af817710451d463a8817302f21d623a8c75102ea205a47ec01711f92b16091816c9587125c2084ac1820603324aac00b12a92afe1fb84168d0b19cc2a38684957b06fc0b748fb91f6080a55dc34914c9))) (q (q (ReplayFast.packedGroup 6 0x1ca40a585910a0606ca025c0fb0e62012c39282b913860024016404b832e1c74094811d0e52164438a804b0e2203c417c80ad0e560b04572872309da14a407c80fd0ae21c6207dc1970e3a1c54025871102ba2cf4392811d0e5203ec151871882bb0ae40ae811d0e52164417e804b0e22065c38e81290e2a03c415c83dd06462c7c08e89870e51067e15c842f12ea0a5a0cbc19f032e1cc20cfc11d0e521c5401588e7022e1c941ed8726832f1cfc391811d0e521c5415c87250ade0f6c293872c82bb0c7c396411d857e14c208bc313117103f617c829d032d03ee160871507b61c9c17c89cd005e00b407c871d00a21c8c0048529053a14ec56a899681f30be4017802d009e1c8c003829d04c6054c20d828881ef1c5417c83190e5a2c9c1ee8b2881731c740a981210117056c38b404b800225f2009c0710e85000600684310e4a0004389801305ea0c0c17f80fd0e59004e05c872d08621c94025871100560d9439580130b2227d407b87290e3a015c1f281bb036a0f6439880f90e35004e025871109a610c4392804b0e220d9439580fb09da14a4009871908621c94002808b0ca103f639383a905b5004e00980fb036e1c744fa804b0e22070c39080fd09e2144c38a824f01fa08ca07cc0010e260ea447c401381f2045c39880130ca1045e00087130112021c005864b09f9004e0008713011210c4392804b001a0014005864b02a62ad4214872f0026241c38e40f981721cb401587290616142a07bc02b00b6164402c830b0e5102e6025871108620d9c392408b8b1e00b2000c08b00021cc401581bb122a0004398804b0e2210c439283191685022e38e808b0e420004398804b0e2210c42b587248117022c4fa800b0172144424181a90e3502e62188725005613e2045c9f500021cc40cf871900961c4407b84310e4a01d40068057038e0704390871b041e08c407c85108003022c38e89f50001022e045805708621c940cf871900961c4407b8075005606d40dc871b0e42083c1b3836511c60004396872b0a02164427a872913e602e2000c4310e4a0c14025871101ee03ec279852d09e2136c0cf87190846052c1518001022e1c74144871705362294328408b88621c94182819f0e32108c02580b10e2203dc07d802b0c92079c0458341037a13c427984db0a5a0d9c1b482a302961cb438e8001022e047448b82890a0e1ca4152815c837b10c4392804b0e2200ac02d859100b21ca41858b42833f002c11a819f13ea25b438e419f8a6a067c0de81c3036e1c6c39085110e39067e11a819e8a6b10c4392802b05ea0c1417c87310e520714285cb3700b108d658c82350e5e142c2c889f50e521c7445486508a1708d439784310e4a012c38883650e56142c38e89cd0ca1149e48c87268a171c8411a872f085a1cc42188725060a144438d850b0905144610784838a221c5211ac721016210c4392804b0056110c24181c5046a13e617a82f90a6908d602584310162110c24181c509f21c4407b80fb09e2144c48082350e36142e1068a1489071a2421c8495011510c6025871101f6003421882f5062a0c3c184872d0e4e1ca407f859109e61454241829505362b6c391448388620c54396804b0e220bd407f83090e52164407d84f10a9e0c5c398841b090513ee1a6835e88630034218829089a703c438a443180961c4432882b7168108c627d85130a16046c47a81cf0461012e0258005009e29d2025c04b16421c8207cc0b905fe0e6c16d8726810700ac0ac89150e39012e04087130106012c2b2822f0016149c591404b89a613e4040871301f2021404180fb0c96012c48882f905ee1c94393843115bd244626980810e2603e407d84f9009600ac17a85359672016227cc02b00b6164402c830d0e51134e040822f0106002c015873109a6016c2c880590e520c1c39384630a4e1c6a269c73101021c4c07c822f010603ec03a800d0016149c38d820f08c61c9c29a804b09f202e41cd88ad09a514d6006802b05ea0bf418282d70e521c942a688b08a4f05bc4e48168835710d424d41a9841a05ba0cfc00b02a503ee07d819f168a1cc20cfc0fb033e002c0d4816f0e3606ac29341a9833e03ec00680050016192c0f481a909fb054c10fc433093506a60cf800b011206a20d7c9c9117a087a0d4c245139628ea07dc19f00561c640d1871d122a1c640d4871b033e002c0b781b10e620c4c39383190e5a244439481a90e3606bc3908075041a085c389839d01f613f429a89fb0e4524460d8873100560c3448848f988c61c9a07ac0f511f126f60dd805903b60c644cf41b385fa06cc276497d8056029a2b7c725053625f42118719167615ba4bec72504c60be414d82890a5214ec2b749198e461c9413182f905361644015831112321cc438a865100da2cd4485890f03721c6438d8721084603cc580897c923300ac18881bb122b2cd432848e7862e00ac45cc1bb166915c620d84210e5e0b042b848a9857e01c401747438376239a312c1bb091114c6037802e863f240c00486250e5e22a400489190e3a04a438a806104d21c9c391826b001a192c39482e305ee1d0c39583df05520c7c29c85370a6214bc58689fb01de1c841cd8713124a28d45604743937a22dc38b4625920609a4391874305de0b8c39482ab0c491d0e481806f0e8503b6015819f034e) (ReplayFast.packedGroup 6 0x1c4e010835e8e230e2c36146d5879a28da369c3cd09951b0e1e683e88d6b025404b807f02591a5610b80c88d2701c4485468990de029a1c1c3430705198611f804a8cbb12944ef46518cfa055433d464b83fa2be40568af702aa19f2324c6c30d4119061cd82d48c6311ec57e448386f2120a23ac22b008611f40ce412788ea0fc409341018d9a1f4c3694081928e020408089aa8c57263c50645eb88f227ba2e0c457071a12da2ddc0eb098a0bca06ac5bb01aa034c3c245bb800203443a4451f923e237a0b9c1730e9d0a1621981bc84c70b9400b829d04c603f428f8284832f04c40cb80cc8b63073c2f544538b62170221ac88d06bd03d603180f48867007c014804f11a2048421a842d08662b8a21ac453033e10d2229c01f0052013c468812108a6051a21ac01f0052013c4688121086a2b8a2d8c5b3078e18c2279c5b10b7616cc279432585fa0c9204dc09b082d189e011814688a7114c50246238a0a000210ac103042a1ad219ec04d00aa0cf2300c8f7040d164600e8a8c8b1f2c0c000457b94de054a2b8c04308fa28a22b7c3cd099d15ae124894a88830a242204565869a02522aac12d092a20ea2a7c4cf0aaa0f24511454988a61b52238c4710c61151e1fa80f88a6b02b4330453182a6263c0db81928a5b11c42fd41298252070c4dc452b8566270a293c497073d148608885888a27125c220451184160e7a285c9af0759141e24b843b03f213320bdc47302f5030600580c08a0708a450e450188f20bca27ec3890efd0f8e03883e283ab01c40ea44f9857a2b3227ac10111a913ce250896289e3079c55940c1800a0302277c0ab0a8d13b61c0862a89d70794300414b8752052a270c0251191059e10b804d009e2b040b3807b0edd136e1508b1089b327944f089e289af024c04884dc867f0e1c19f88ca89a7134c05f408f811e1e1a269c47d1381120e2bd89e888730e344bb4431901212d43fc4133829e04ca1b6c36d0959108e1fa883a814711f44b240a18146028426b4403894a276a1fdc24909990f8e186833c87b704e4304437786ee0dd41bf8626879f0f04524439f8402080c0e1812a8707128426c4371893a23b2190c2f906410da604f843a86af0de44f4432386e203da18fc0eb01c6089442f430f8f261f9405487be860f024c52e42f5868612a427042bf815a197215ac17f07fe23144dd42a387a2121426540cb818a032c08283ac851b00c40ba8756802b005400b86a8851324dc1484269860e0b52133c0e700420392127c025004603a211ac41107ee28a2119c07b018d08c61f18549073d086e1e78ab6841f0e0c4af41fd8d221a540aa8692837b007c01641b392d210520d6c3f508a610520d4c8bd040d065e51d89eb043505fe0068009012905762ff808f0b4d00ae01587610ea605cc3ad414b820a2a22098c1e3130104a624c82008237271c100411788fa0ce207dc9d50d2d03e623d841681ef0d0c13f83c306ad03b623e80be817301ac022409f892e07fa045c9c71475020e04b8814809708a412e402b8056218c0bb8826805705e40ba881880031944076841b000200ac07d871c8057000404f873100961cbc01580830e520c3405c4083800203b420d808b0e4a027c398804b0e5e00ac17c82a5022e071402c831301ee1c9c29d826716010006076841b01161c9404f873100961cbc000864b00da01bc38e872905f20a94041871902b61c5c38f801f024207bc008821f04c209bc39182890e4e14a427540838096020c39740ed80961cbc076871901f2020e0278051010503e6045872500961cbc07687190842027c39887150056045c07c871c822f1c6402581590e5d03ee0458725013e1cc4025872f0e2a00ac07cc0130376045c39480590e4e164417c82a50632099c396828907ba14a429d8b3281db027c39881c5155e234400387170052012c397806d165d022e025872f013e1cc4473871d011603e4025872f013e1cc4473871d01da013c4688b4a81f3012c397809f0e62239c38e8437169503b604f873111ce1c7418b804b0e5e00ac05cc059038a2d2a04fc04b0e5e000404f841b083e107438c8725131e1c6c05c8717003e0484008826911f102e6025872f013e1074392841f0e32106c05c804f165a054a05cc04b0e5e027c20d841d0e4a107c38c898f0e3600ac47c830f12162cba04fc0b90e52027c392830500961cbc39182a104c60a2429584db01da1c64037804b0e5e1f5c0ac81570e361c7438b81b502fd03b607c809f0e4a0c14025872f0e460a8413182890a5a1c544c7871b035a07f427989f50e3a04c407640f9813e012c2408001087e03e400f812100220fec21c40f98902012c04f843f0e5e1c5c2908b2e81db012c39780b90e5201bc015871b1662242c18388f88173027c392804b0e5e241c38e873f013e1c94025872f120e1c7415285910e2a1c8c07e856f0a521cb429d891915b61c9a04fc04b0e5e03b4184830f0e521c9c05c871d013e0a34452872305de261c53884030556188a04fc0ed00961cbc18487290e2a0c5439683dd0c820f9c15b809f12ea1c6205cc0ed0396014402b804b0e5e05640ad87190e2e02e414684ee81db012c397800101da1c740ac815b0e321c5c00f8121002209b457140ed80961cbc0768715005601b44878b3512161c6c0dc871902361c8404f80f3056a)) (q (ReplayFast.packedGroup 6 0x1ae437782a90e0d0afe39a82bf0e95027e1fa809e8d731bac38182ab0e15134612184d08843279c36f441f8d760a7c35c441d883a107c2108880883b213420e88588d631b044ec86b08d8f10dc4c54639898e27f423f44638e121bf423186c68c0b01c449f45df88f223322d9c49704e5166e492898b0995158635085518aa21a7a218c4311009148e2d9863888cf024c4b843bb87761d1a1e3c34d0e450eee23c875f1452008c21a8605008a014403582db0aa50b5e16b83c70772166a16bc5990776177a062c7250daa0f34369871906260b5c1a7800d018909962b0846704ca0c04291437989520de44af476195be0bb236dc7470c0a04fc21a40e9811a03a2279c00905b5057e1f9815f0e7511ce2398a12897b12f427946c58db61b8c23186c48ea711cc2ea474f8b4e0eec301469595be0b0a2ecc10f0bb118d608685a28c67001c01645cd88e61732316c74710761776049809112d117361e08a128b5704e42e6415f826a057a2d1c5a30b550da614a826b02590c960db836880cb019419243f782061a52060c00d01810ef61fb8a7a860f0d6c1834231876a08c2107c3bd041d08d623c8234851b072c1464465877211920afc71502be11ba2d1c1130b4517160048760856b08bc28c409d8fae0b5c02a809d0569085624c821515b910fe3bb843e8b7b188403d8af08093013402445b3876e1772279c5b309e60f1c1dd862c89e716cc2de84f289a3134412e45c3804a0d82219c0950869041e0848107099d106e23e88cc881b10342dc83b90b8510361e383bb0c6508561e68215099d093e12789790956110c531840d08f6267420c8411158604fc24a8969083608fc2e2441b892a0d7c03c88b8881b25e412784ab0e9e106c206823f0492092c468895506ba082c05389b90ea510363a784a512aa0d74219840d119612643a944338e9e2554431441b895625e41278a630e9e12941fa8955083618d411f824b0932082c34488fb050a239440a441b933a29543a7844312aa106c31a80251482126458284328e9f110c53888c9082a08fc24a85c58416027c1af450b892a0f3428586d2880708ac20145899616114e49384ca889f263c454443387ea133c266848507b20134084833b040e2c3c219424f948a113c127823f10de25e425284ab08860fd42e2835d02822ac4090820b13fd113e52289790886093c25283f5082229ec23684530b120dbc22745898012001422186c307d213241a98588889f093c124824b10de08fc1228979027e110c1fa8a7b082211b422982a300b2001c45f81d7003e008c255820b089e224c039444f89560e54227886488a7127444786110aae15dc4f4424f849e2912163c601133d093e437897908860fd4127886684c7089c12e424f84c6133426783cd0e4a15ac4bc83f510de12ac2218007000a04fc00f8169082229ec0cb846d098a093c229874f15322c3c46a836f058e13b23a7c86f12f204fc22183f5082213141318725099e0f34002856b000e05a40cb824f14f6114c252800906a6126c23688a503de29643a7836f11a9114e2d9845284c725e41fa886f0956110c447839304c6219e20d84108eb30214100441b88f6133c4aa835d02822ac40a7860084c725e41fa841b0956110c0028009004604fc00f841114f61314266894b090a2574526826305920b1c4c6833b04ba2c3c0268a9884c725e420083370522113c433875910d6098c43448e18046009407548d58952256a437c86f1489232e2ac88b900a61a22464c4150832125c2628559099a06ec0e288e103fd22e62ac84cd038a081a0d9c091012606ca31ac3f5088629c4208892b0ea518463088a730c7518461de86348bd717ec16686028bbb0f0c319444f889e18440b085dc873f29ec2f5809f892e1254252839f00f2029c0298107013d209e006800906ba11ec41348a982a606dc0ca48a5898a096a219c433082921be52589788ea712943a9425584aa131a431c44313a6129420884950ea5209e22189690821027e1fc8153013d206608685a890132314555472584961c92188c3b907e62c5215aca0106221f5a05ec2b515e9012611480bd04ce012457847d78692253a2dec3b90b7906a60f18237017e18bc4bd8a21035105460ff820102a2029402c47d3894e0d2424d428b85161e4e253888d156910ce21982c48eff092402c4761808228a208dc1e302351d6e1a5812c835f078c506811b823606ba313c1950c4e06623a9c4e106bd0c2618482888e9f15ac4cf83d30e93224c1f64319933e0c64505474392d62ac21b4c1b903760da2398c3d3112508960f18225149e09144e382068c3f053c21e45af8632285a2d6c487090a01622c4c50709350f2e30f85ad0b5d05b6097816c84430f2c2c44219847208844cf8a0b043225ea397c4a711351cb60b084668e570f344cf45598f02133229ec5590a7a119a30fc3bb078e187a2d6c3b90b591ca6253895905d91a4657b86908e470e9c39184ce8e4f2b04066872587a6133a391c96715811c860668af0818708940f18245043a030c29944e980b213a41f6471584561c5238fc91d032903964e380e48883125424c84408e3b0c341f5471b87d613a402c437189520dc21a7c3cd15ba0d3c1d8471992820ec238bc2a30ee10e8e0b78777037e1332074c22b008611bc07482cb07451c5623e80430335) (ReplayFast.packedGroup 6 0x23ec46988d10402014c053430788522b4a000c0010b1e05e43cc42d982fe2cfa16bc00b03ca1c6212fca0b047e0c64312825e858f1a2446280a684b705fc3af424d86320f644cf4241894608f624a849913fd049e24f83c3024d08e61bc8606835f09140d742378d860f3410c83ea843b01bc17942198e4a186a108c493113d07fe096856506c1077e1ea8ac883b708e410e8a5b0b5e13320e3c19509c106b641f885d02aa21fa0cdc22907d626b438b832b09a106560078a1e8303048c1d1404b8286012a0b6c5a7078a17fa0b3c59f02c216520a8c51d0b1904ce0378338814b079c052412987fa04ca08dc7d30e5104160f3815081f7093440c40bb847e0b1a05ac2190c5d01de0b383f6809700e412780fb0452267c0258129023601dc57e818d154e00e412780fb1416012c0dd81290236074c05d899f02da065418c83d880ef0c640258039049e03ec094811b03a6282c0dd84ab017608a44cf823f02da065419d82d9019e285c0828109072618f40cd888511121f343ef880b110e018c03b82f7016a1c2c43688f10301066e216820703ce2a1a0cac3190e4a2a8a0b6c3d71379046e50581bb049e12ac0ec847f114602fc03485bd0e5e282c11f856f1136046c1c9863d085a193a094ca0b00960c64312404b847e093c02580fa823708fc060889b09260b1a07dc0fb133e0f24303833f0b4d03ee11f80390ade18dc206837081f304e42ea4081838e097201cc0390a8e0e0401c80f9035a093c25983f5094a12ac040820b01f605b409985cf03ae29c420b84c502361bdc1208725054604a420682d9032a217c22f419587ea12941af89a515560c1c21586c482530fd4099882d025a0d8416b834b01261e4a08dc03901f206b412784b30aee143c04083f50956082c07d83490fa625dc0ef839715ba15bc058822f042217b207dc1e3048a046c50740f9807206b41c084ab0102082c01c85cf07ea093c2528417098a0e545098611047a15ac39282a309d21a244d280fa807308dc094822b08f60204255825b01f20e6424b83f9041607fc1248abd0336065401c81da84b704a404084ab0416096a094c3810252093c2598577093a1012120c5f7142506ce30885cf142504a604084ab0e4a06cc1208389160a26642c1820b02521d22120c4ab0c7e08dc20185cf049e113c12041b3846e0df425581b288bf099c446437d846e100c12784ab0e1213b41be444f8da615bc563824912910f2e47b83e887331c7c227437d8b9e09062918a12846f08dc296824f0b420dc211bc2370a5a0904040824f09561c94062837d160a266403f80950b06082c24c88fb000e1ce21bec37d06e1098e25484ae846f08dc127852d0f5108de296824f018a08da12dc223048a18ac5264241849e12ac120823d08e20dc211ec23d0b7d09061b984ab0482095e29688d482cb088c1228a4d02ca1562120c5b5047b031425e409d8b621aaa040c081035a027211dc4950bba0d7a04ec23f0e42012c11f809c838312542934197933e0c643a583d8813b020411d81ad032e282c4cf83190e9615640e0897b013a0f6211dc197111e065c2df80810476152423688d48477065c50583190b7e189412e82270f15065e1c08081032e0e24120823b047a1d22120c081032e266424a80f9035a09044848625099909060408197133212544638416832f02040cb8a0b063206ec0d68488832f065c23d8227079606541318abd07f2105a0cbc4ab0b9e031425e88d481030e0425284ab08be0204114823f141606ec12086310f0207644518605017e05b4034825b032e0d245638a64848312944ef824081770c6431780bb15cd0906040845f141606ec255866907c6093c0ec806900da12cc2bb85cf09560e64505849d0c42289452b84d90c3a155a0cbc22904ae2bc40758091032d02063bf83f501f2093c040899f0792090404e84b30aee152c20685eb1116180a120c45f0efe218c12084ab03b201b404b839902ba19ca04dcaab0135218e252877f07ea1c94120831908be12ac59a8097072a1a24342477f8e42117a334c3950cd11c8611f8a0b03761e0222fc23f0956231c22f4237881a284a099c1e5026505b645e816b113205b402b84408103078c11b897b0c5e22f40408206836711743bf849503660d7a04ec09d12e1081655488f7040916f62de87208faf08fc12d44058b9e181c20285fa830308ac071818104b91ea62d08a12813b05fc04e411f8bfe047c30143cb88f612944d3437d86fa0f2a38fc98f029a1c7a3c5c5cf11a91dfe22e841486db12a41b6454d8a9a0bca3a5c0530496156239cc12902a51cd6125877e8c370f9456789fc814b092c0528206839309240e445b18d760554367453d8b62186a13fc53d0e7504be09783a2848309044a5412784fe049a1ddc97107750886088822084d30cbc1344723959e122238cc20111ee133a323c7390c8e0002384c3950d85032606482718206041426740b987ae2ada022ca29004202e402282ed00a209c22dbc58f0f1509e613c827d0b6d1676089859c8def127447546958d2a0bb22cec10d0b3910fe50a843e8c7f0e0431f45b3893216ca377c49f14611b7e59281928d7321f442d8155107919a61f683e900e20c2c19c42af873a1c02156c6df0d720ab415786e8854f1bdc153899485c70b8c58987a88ccf199c0aa86688dbf)))) (q (q (ReplayFast.packedGroup 6 0x180c08f83b708ee1754074815c8033093c00c85fb00b6181c1df852d04710286127898880b70e0402d86030692006412784b30aee143c2858add0ade1b54058822f0fa62ba42f6405b803217ec1dc82568033006430182370032180c06c8609016a093c253889f0baa134c2f6816107e627b416e83550956181c1c384b3080e15dc09d855b02922684132857312ed006606c824f13da00643038387076a284a00cc0d90c12093c05a84a7113e175426985ed02c2036c0798481099a0924125822f09960f242f884fd09520f442f98a9b112e262402c827504a20d1c1b58019026e016c0e6836d060a0282079c72d0ace15e413140db941603e4240827e816b036430484a7049e03cc2f88895016a282c2ea85ed0902058407c827e81b3036406d8607070e093c25985770a1a08ec41d81350b7e175405f85ed0bb629b40bd40db88f203642b1823b14f612ac27e85b508b9036606d838101b1036e23c84a701fa1d4c2ae80fe81b312a412780d909fe12b206cc74f0c060eec04684790b4e129c12d8a290062036c06c810d016617c44d385ec81ff03cc2f840fd8b4e03cc2f8824f0e5608e41e0860681eb04342d340f38b4e0434079860701ea1d3c36183cd049e0dbc15a84ce81eb0e0407986070952169c25885770b02152c28d8253045e133c1e483cd0c060d1c4ad83a108da02cc46685ed04461d4a079c5a7078204441ab84830b020f2428d82e881bb27b42df875281af044428c84b3045e153c2bf40d3804201ec06e80948173182407c814303ae17c4100820b1035010e05c804301a622740ef822901e614740ec8243153902e6260847d0172134c24c83510cc2228c48480bb036e1a4c48680d70bc903ce11f825c81af16ec4db83ab05dd02e605c88c10076198403882ef0752267a05cc3890086077c05c8243033601644a585db08b2111426681c50c4a1a8c0148467072618f40d640d38e2a11d423e846f0cc6140c45081b501722362021c5db0452050c021847d08de228410882d10172076c0e88181033103462af82ce80cf0bac08b897280cb0e6c16d403385f20b9414e803280bb147c1774037806e1fa2019c05f11de00ca01bc0370d6e01743e080a911b61e5202ec9c70d6e00dc0328795015e214c496884b0fba1e5406888f710aa019c14d82bd056e2144181806307ba0174282875480cf00dc01740658d6e00dc46d405d85ca2a4c47e40378d6e0174429803705521844428805b009a019c3aa87e907be212c1728065019e035c06987950fba1814119884f07360bdc0a889fa80cb019c3aa861110a2212c172805d10a61fa41ef82a900b623f42738515064d017601b861110a2016c02e884d05f2185c3aa86b710960b94079884900ca0b0442b83210a7614a407e84c9083903ce3f4806d108a0aa4308885100b6069407984d480cb0aa42f9405d8c32186c30880310552072c2f982b700e500de01b861110a221541ee87e8806f215430b87550fd2184442882a901ea0194308885105f61adc0368845034a068442488430c2a14e4272861110a2016c02782df00ba2034091895d0eee05c410b861d006d019642c861b0c22214417d82a900b6069c03285370a5e162c07f86008c3b034c3ee461b908a01b435b46198eaa185e03386b68c2b0aa43088b2910a10b7e172884a8553184442882df10a60aa442542df8c22214416f88570556212a16fc6170536148c42c861110a20bf430b829b00b6014402688af1096213c14882df001a1adc0368067014e1fa442287550f8218540d380f111ad185e3088851109a0a74425461580ba22dc406461180de1ada302c0cf01a61f7403d89f08c031f744e387c08bef128c26945ef86ba25541a945eb8c02133a2f2ca8b12a5178e25a88788b6f260c50884cc86cb0d943584359871e0fa2074c345076e27a42bb853f0a9603a41ac432b893e0caa000c0010b6d175e003892e8897112c2eb45dd89b217ca2edc229124116fe11589208b7b20ec01c438984120e2223fc47f0c3116d615187250ad601622d8c13f027a00422d7c6cf0df2056435d45ab838a04ac0f7821e8b53124424a86888b47102c50445a181d6039c03d8ae08b3f174c089810f8b5617ba07dc5a901f6043c30a45958b46043c31a861688271144209458f82262b5a156c14302510a9e1568933054d14d634c82a10d35066e1e6819a8a4710ac4c54321853a0c821b2c5230a6a05542d883650cf914d635583650cf513be342853509de02bc33c45358a6a19922b2c5e3039e184a141c5650f8a1f1c39982830f85159605685648b1b24dc2c445238a460d9433f45658fe21d043f682830fdd11c632586b08317062c0eb430985120c2423845498a460a7c366454780ae24122a0c8bb14710f9e492877307cd149e08e83ec837306e426645238b62207a1f1c3e30bf1147603884de89db0c3426544e98bb6044c2f244d1858204b2181c84d0606215225ec7a70f460a743d244a186b62052249c451097111fe0e785e888e30c541f5445f871a12ea202c723099503563238643053a03543ea80d50a821dd21fbcab9155e13321ecc6470e6e0a7c32143c588f60fe409e841687331254461888c872f1d6424d438984521f5a1bec349094e2904528437991a623440e284cc863f0c7c1af432b894217f218cca950c0d08060e785d480a7) (q (ReplayFast.packedGroup 6 0x5cc010820b017209dc52a805314a103ce1af8495093203cc08d404b8096077c16288b50aa602e20efc50503a7140405c404b89fa074c02588e90499012e0b981d305920b141ad88b5062e0bbc4a880211272012c24484dd09d60a2a0e9c17306be1d7c24c834d12b20bbc28282c5161610dc05d41d189321c4c55841c185621d820ddc58309f6029a0d9c173113d066e18b859282ef06541484173894603f2051c45100de028a0b3ca9f0c0d054604b882b02a21e3a0afc2a70dc903d613f899f01ea27742168a0a81eb082411f8204816702cc1c940c18eae05dc0b9875c8103050c556404b83760202024c1d103a60f4c3b84039847e00e4113899f07ae0f542924039809200e44cf83c900de093c1c08a910c0e0cfc4fc85430b4901264cf83d707aa01240e88660809300e4021804a8073057c252803901ea08a42ed840311360124207824f01822614053819a81eb057c03784ab0726093c0af84ab0382197407a806f036503d60af8097007201bc18c84a50956225423c81c1134e093c56281df0f3a181c0b380f50ba1059e12785cd02cd077e127831908e62c5a01cc4a5007211e40af84ab0382105c24a83f907ea077c167823f099e133416b88f704be2abc12c80050912013c01486b085af00e423c841707ea125c45c42cf80de0e4a0afc06f09561974167803902be176c3a3842308f21f3c55d82bb05e6291c027823f0ab10b3e1a48a410cba129452840a5849602942f542bd804a294204dc4a501350ad60fb842085530f442db42a7896a1b62146cb2514f205ba141c0130bf10a062f1887a84ff082412f427d885a081213dc409064509de06c874684eb133c16b83f7040905de3ab828d02ee206a133c29f0be5099626c82c30be504d609a835c84c72244267425d878a2af212bc1ed0999034614e85f280bf01bc534403580be0b84068803484a311f42e24243947e051a097c12f048a1332120c0f90bd108e62d98ab0827326a409c8b16846f0ae44fb4233866e1772111c361003a07fa10ac2151205019e32f80670cad087615385f284370dd41bd863a842f128c2c64215848e249a109c097042314142d0420f812e261444f895481cf1414474885f01cd06b635880af03590786504898483b7107c36041d98e1a1bc414f86fa839b0b6414841c180de18f20dcc11d09dd06d60d689d7015619420d6c6670cd5069e215890309950696410884702ae1ae20d0c1bb0371066e07585050d0d066614187f30f9202a43d0418f82aa1aa20c0c01d058905f60be81810fce056c3f5418182ae05543fa417d8fc61f840ac87e482f716742ec859682db0ef40ca4161831e0384523415f8aaa00e20a8c9a904f609f42fa4149849222e209dc38f150504de29a86a0826b18c423d8985082d047e2488440823308ac5524117904e0652088c06f0e4d040e1fe861e81ff0fd420940fd8006183a07bca7d073d03d61b982f48067123c0e04017802e00ca079c479017103a62288a7081b726d410e802e81b320ec105809e818b1e9c25a87b080df08dc06280db00de113c36984870d862b1c074849904360362074cac70d860864074844f158e036c3698487079a133c151834f0a82040c261871a81d3113c36183cd12ce01bc56386d3090e133c1d8810311260e5206dc44f0da6121c1e684cf01b6259c1d88103158e224c07440db889e036c1fa84a5079a01bc36984cf0d860a8c39580f3158e100c27c81d504321c9451b834f0a8228cc4d981ed03f2281c263840f0b7a14f436540f3889e036c1fa82150fa6025a06dc44f0da6121c3928ac71126036c074c06f0e11036e1e6844f0da6121c3928a37158e27f4151834f136616d403580db075e129c1a48639038e1b7a06ec15d0cd901be22786c301ba1b4c21684b50e4a128c2438ac713fa142c34482a3079a0164037871104820eb451c8a251029037622783cd0da6121c3928ac713fa142c361838f0946133c25c81ed03e60c2421e40db80e22b1a06cc89312e20e5206bc6e50be502d636c85f281670e343074085947a09140f18655010a17aa058c451096d028e56c87450972128c1fa87d1014229c44aa835d06a616ac52c40a188f615f2029c499069a014a033c1570cb1016e155866e8063039c133806b00cd006e00d85a0803326d42d04003849e000c2f680190bfe00c430183b7068a016c29680dd0b4e02cc25484af0aee143c2a58957074211841e48a7f0425016e00c85ff0062180c1db83708007000c02d847b0446000c25284c680b7093c00c85ff0062180c1db875306e100c6018852d049e00642ff85fb07860dc2018c0190bfe0dcc00c80030062294c0b6824f094a284c05187528063093c00184a5003200c42d3816d11aa1d4c02d8607112a035c2f8405b8032093c259803102da23543a985810a36000c23c84a50aba17c42b780f512c100c62f680030b7e17540b080dd049e12cc2bb81490a1a11e425280190bfe12a41078607113617c402d82cb0061016e23484810da500c62df85d508f20bc401881cf02f9000e00c85ff093a18241b98343095227a42bb85750ab614fc0a480f70bf6093c02d839b016227b405083f30e76057c1408277091a175405f81190bda058439681e1000611aa058c0190bfe0dcc4f485770a7e264c2d3405b8c1200642ff837313d215dc29f80f70bf6) (ReplayFast.packedGroup 6 0xf4c01e803f096e01c40ca852b00de091c3988269010600940a44083807a00fc03b83d31412029c02484ee80ef00fc1f440738d160e74373407180e200fc01e84b700e6065410a819b099501ce058813b0b3501c6024803f04c9012601e803f096e23741f6403f807a0e3c0de804907ca132c186803f0146101201fc38b007a012401c806d012e01bc1c783e50be600fc25a8071040628dc064865304f21b5a038c219009101b61158816807f00fc02483e5099e0e3c1c58219097207cc04b8aeb05061a92024c38f0092166c050803d071e01242cd82a302ed01261c78076807b01cc1c5838f007a0124038806d00a2013404f8291125228943b7838f0be60e2c09784b5010504be0ae805a813f01cc1c785f3007a0124038806d02bd01de0af85f280e700f4024807107d9012601e804900aa0f4414183ea8093068402c804911e500f601e819300e601dc265871d007a064c039807707d20d6404e8acb04320ce203bc3d3055101ce03b833500e612dc01e8193009e013402888a707d2027c0b2855904ba116a04fc09f023213240f9811f025d04662668425085a0644103409f80de07940f68131139501de1f68073813e0e2c028804d007a064c037807307ca133c03b811903f612d40cb41fb899612e420284250322020a0cbc4b903e61a8a04fc38b009e00f40c9806f032e027c0fd419780de0e3c0168009007a2694026876f000a031c1c58353009e1314527819684070e2c2ff41ad90ea0a94438418f812e13ba04ec0591306297a02dc67500b619c201fc38b02b900f601f838f136a027401e821915960fac1e88059031e0fec0e286a2831f12d42da873504e9027601f838f136a017c1f583d10be6057c2cd856b0be6057c2cd811b013a141c25a842f15590276244842b161e1a8a02fc38f07ca01ac276833880830e3c2da85f308b6166c372403f87d20f4c1e8809d009e16d41f483d107a6027402780410b6e1c5402f803f080612dc22d83ed056605260e08148813b016403583ec808f076c358809d0a920a7c0c7404187d20f441e9806f0a0a0fb4023806b00b2080c14d833900821ad42da829b07ce082415a81ad03f9082614d83e70291081607880ef0ced052611c814884070fa41e983d107da01ac02c84b70a0a17cc22b824705660fec0e081c506c905ce0b982bc83f705cc14641df82e620220e9c173041d04be0b9812e83a305cc2d541c782e60e5a0e0c173058d06be0b981c6835705cc45d419782e61b7a0c8c1730d1106060b981fa825705cc270412582e6164208dc173051104160b981aa81ef05cc10f40f382e61cf2073c17315e503860b9812a81b305cc57640d382e6191205fc17315a102f60b984f0817705cc55540b982e62562059c17309d5027e0b98964809705cc49b404382e625fa01cc173032100a60b98124804305cc263401182e6126a001c011000600e401084390171008601c8011000602e41c682470052008401c8003002202e44d1834d09322bfc2eb833106520fdc39a85ea8073000c01c4029800600a401cc5c1041600e2014c01100420cbc0018331065202e457f89a3071a024c01483410172180c2fb8043098a03841788735059614cc26783c90212050c34885d30b3e0dec118404382e6131c17382eb078e1e0a001c01100420cbc22f8043009604b41b08977013e02fc11480e70005027e1118003828609344cf80030212112c348404b8042117c19780b2808b050c5834043804201140218a410046170c15d8234808b155415d87ce808700440a0895503ca048405d403994aa008407b82bb025a014c2aa401180420cbc19483310072011449e838d05620aec10580f7035e004402184450dc1010e081809f087e1512008c20b035e03dc12d804b0206027c05e80410086004205ec103041603dc4a2843f032615b4517835e813f0c94498404b841611142ca87fa808b25dc022875b0ae1011612881fe807305cc44a4021804211f4179850500721a540e0838d058a116432e8173004200e423e82f30a0a1a541c681c1058a116436d80410cc60f1421980790732096c0e88510807300e452a802108fa0bcc020891f0cc6096c0e881ff071a141445a82db058a015c02a83130376027c1ad80d300960114317820a813f0d7c5218434809705cc1ad85d702de0114105822704b2189a022c173040610a455a403982e6008423e82f3007a010448f834908720b4c16884eb002200e410580438e6a041201cc2270835008602284390042295405c897706de13f44cf803900860f245138a910c0e0f3c2e5402182e6012c022843912e202f423c8abf0a0220ec06c802103a2027c11d88b304aa22e205ec173008a10e422c80b912e2010c505825b017a2c2c0c0404b86fa01160b9811b032e03cc0258a5508f214042a9869505b6015c02a81bb008a23440e9835f047a195412a820a83a7008c1ad81a982e62942022c47910761d1c11d80448237012c23c896e809703cc025811a832f03cc02585050a02046e50580b881e72bfc4d1834b01e600742828029145a0bba079c9a306960e3402582c905861154229404b82e6012c4d1838d093225641778505048e1634161404b89fa012c0598360809705cc079804b09fa065c52a8425085606a444c81430252046c3ad85910585046e27e80b3800602ca079c0f303a6))) (q (q (ReplayFast.packedGroup 6 0x55c0aa870711e221f2055c0ab015a1e12066c0fd0a46020c26584cd051e042a057c6dd0ff2033444180ad015e1f2c2c287a6819b03f406682c1097103364d2802d005e1e9c002804d014e0332063c1130d39016609c86e0808f03f41b78551008d006607e8141021a006430383c100b2233c1bd8137028a036c06384510c12127c2b082210293269401f414581fa0cdc0b3843081b703f423680190c0e233c1bd80db0ac104de221814508da04dc4f6414581fa233c00c8607018e0cdc0b3864d15ad031e07e80190c0e29f4304849f15ad016607e80590006170431b80fd0032181c304837b093e0514540852080b303f400c8607021a0dec30680c701fa166c05d8058828b127c25f414181aa17c202cc059100104fe06a8564827b0d9c42040f5803203f2063c0c70c19035607a80fc8187298419b40c181821bd2039c0d5027a01cc084868c80e7030c039413d8e0a030c376413981fa110c25c41378afa03f2068c3770ffa201406887fe82670a64132412b808204ac01f40cb8082134201ec0410079028e06580a282632a3c49d410b821624ea012c1f9004904be59f8290823f144c47d4119892e10ec18b8a06822311f42a641098dfa0e743824101900e200c1ce87d481bf2ac400840dd80f62bba06ac70f055e1a3a066c7cb01521fe2064c30b1275031e22485f281870aac2f940c1854217ca05dc2870be502e61cd835281630e6c06640a38766180a050c3a50c05027e1ea8602813704240c8403585ee00d2041c455034d01be00c80c280d3070c070405f83ce071a02ec93d096d016e282802f134a013418f40598fee12d43ff4047826e17ca022c00105c61782020c3490c0500fe4b88602807b0eb4301403b9402180a014c1df15c100962148010803300941c785f3007e00ec0af801900760094022838f0052240c0078009007a12e40a086a30d8e07cc266403d804a01141c789030012003c4928019007600a425a8451085e05145564019834201141e983d100b201a401d8025007e0e3c2f9838b0052057c4928903001e00340048a25007a038c00c805b028203a200cc025071601141c7803b007e17cc0af8903144a249400c8029096a11443368143008d00ee02283d107a600ec0d08b34807700941c789b50052010425a88b7046e00ec017802d01820126027800702d1011e09c81508077009402084b5004a0e3c4da803f0be60e2c014802d134a12f4002803b162d0106012838f136a006402283d1007e17cc1c5836f005201bc25c81bd008e010401689a5000a002401e82d501c6035458b82e30b31011e012838f13ed0106020804705560a743b5883702f20a02023c1ad00920a943b38179106501060208047054221cc41881790ec9011e43e883d02f21db2020c76910ee05e441a403b807a038a00cc0470076013c012838b007e0e3c02e84c508f20064020405d804a00fc1c785f305da0bcc45789b502bd00ee012838b007e01141e883d300de0164023803b05de16ec51288ac808f011c02f8025096a01141e8803f071e0e2c014805d0286025c35381390cd9017e0238025071601141e8803f071e17cc014805d00b7050c04b805b135204e422686b280bb01bc01684f300b9011e23c8025008a00fc1c785f3005214042be88df124a057a022c3eb007f00941c5802900de0f9426784cb008e00fc27c8a251156011405d8011130a07b40fc8aac808b00941f284cf00de00fc1c58a25115600a42658047061a125c02f8083084a03dc0224083804a0f9403bc4cb061a101202fc49714de1012018c4c5006100fe0128219004a0f94265830d007e00a42678047071e01bc02f8133146e038c27a8815096a01c60f98860807f00a401283e5099e132c023838b007e12e4038815d03e61a92038c93d004900fe012838b096a00fa023c23f03a900fe49e80dc804b229c25b8047004a01dc2cd4025808e00a425d81d7114e00fc0128247042e162424c81e703de07c400489c5036a1ac2023c0290976075c392803f004a12dc13280470be6115c1238335065a01c40e0847080ef0a8c2158257023501c61fb814d00b1011e45384b7008e0ad40f981ef023222e2024c82f02f21d8a01fc527096d00f6037827102222c6c063402587da00a425b8143081e286c25b88dd005212ec0a181d7027617cc1ae80b11266040401e840f12aa01bc1f483d307a2029c01f82d50672013c46881db0346286424481d909de009409588ab06fe07fc34f86c9057e037c10281750dfe026c48986ea807f01bc514403d8052050c09d80b100de008c4da81a90b3609944b9806b124205841b085ee805300f401c803d007e229c25b8083141201dc26584cd021601bc038804903e624d41e880a700521cc40df81c8805328240ca8029004a0d841a9806d014100a60a38029023e116a04dc301060a1bca041c077007a01c4201803f096e04fc26688a703ea07fc04b81b880ef01c4024803d007e12dc0378077016204ec23d8403027a04fc205830d114e1224027833905e228ac05c809b03e213ba03bc077099201c41e983c9007e12dc01e848100de065429580830be6116c2d68333014601bc04f40a1825a063a04fca09018e180c04f80a107b20d040d740a3845626c401088e1030a29aa050c603081a18dc2fd8465059a122c2c3409f8b720c442e4408380ee) (ReplayFast.packedGroup 6 0x3d401280370012020c08f85ad12d6011a01bc151004a02cc0bc80f5005a051c03e805f048a015c0a880f5016a0334457803f006e028a02fc057000a00341a680df0066248c1af403382a20c1c019405781ea015a005c00b017a2ae402f4037822a02d4213842f01ce060401b8aac809f002c0a9818d009d016620080d480a708ec31685bf11a20d740298743141d00de07f822b02e202bc02c86810d2e03c403180b50dae10bc21580370dc60bf40d8852f09c6250c030865a808f007c028808700a205a4090875f052205840234087803e05a4090817f0ada0a4405a807d87c62ab200fc169024226d44d2802f005a24f40a4804d00a2001400480af15de111c00f806505dd01e61fa811514f501ce22d815080af0e440b4405587b60902027caad154203e4504403d8c0e0e142fe403b8dde0fc430640118112021c00840078c66001a00fc5c7063a16e2003c01f000e003c10e4007800e002c01d8099009a029c277403b81ea007c007800b00ae116c2aa812b00ae007c22d805108f2003c149826500ca030a00fc03b003e11f401e8115028600ec00f847d009e01540b5812880ab00ec00f8055098a002c00384dd001e07a40f5801101da098a00fc055003e099419b80b30932002c0a783cb040d015602a80f500af007c1194055807600f408a847d048a013c0b582ac807700ec07a8337001e002c00384dd00762ac401e8011009a064402a8099037101560358051001e010403282f0807b01440078291020500ee132801f80a22caa001c003003e00ec01e805702462694132842b00f2132a01ec0af000600ec00f89a500ae03141ad80ad007a02cc24b807d017e296408c81cd0086036c3574043826a090a01ec8af0086046c008890300aa00f426b80dd00e500ee00180f5072200ea05fc1ef020900ee00f8003134a03d401d40578006007c05f89a500ae099205fc0af003e000c06280bf124a0a540ee89a5001a0024136826b01320a5c0af803d00aa02c403940bf815e269406280ad8dd20304383407984ca04b418a84990235015e1b48a25052900ee1bb87028007007c07b8057000600ec34180ad0d3900ee057807903e2160c4e388f700aa1a3401d810903561902056c121015a1c0a02bc0f70242007c02b88db11d20fb402880bf01ce010449d8139080902fe05f801f01ee161409088db0a0a01441f6801d11d2000c02b80fd1456003c09182250196134415c885f127619043c1810115fa03543de40fd824207fa07bc0bf003e03dc35f805703c2289435780db02aa1b4405781890216031409940f7817e007c02b81e10a0a23c404b8ae100f61e0c07a80c704560672063c0af11e20784063821b01c2036c06a8165018a1fca070c0af107a031441c40c78886069406d810c817f007c05780bf11b6013c0638ae10c5201fc03e81f302a603dc26640c7815e007c05f88db00a2013c474812107da07cc06380e1008224ec26740c7803e048400e814f145502fe00f80bf02421c0c05781f70d0602b434e40bf80ae02fc07e81670c161abc0a78097018e043c08589bf0589043e08581750589031e2e980c7021d05d611581b3004228cc0ba846281fb06dc314815280bb017407e41a38b1e03f206ac0d50b3d04ee09d80fc81f7035407d419f842a03f2041c08301f9065e10b80fc832b091c07e40e981d203f20bdc0d502f5021604280fc831f035423f418d81aa246a0c5c0d50315062606a8546830b0354274418381aa23ca0bcc49301f901be03780fc82ef0354501410f81aa043a0bac0d5030505a645380fc82cf2a5c07e4163950603f20afca3d01f9054625c80fc828b03544984139919e03f209bc0d50459048e25b80fc82430e3407e411781aa184a08ac45101f9042e22a80fc81ff03540eb40f988ae03f2062c4b501f902fe07e80570c161abc368815b0e0e11540b281df01fa11544c78a850325015e07e84570b8202fc062812111ca0a1423d8707022e015a062c0d501fa031438386af02b61b440db81d71236208c07f8530818b236c0278ae10c5201fc03e857a817f03f422b80bf01b6204c41e86af02b2042a05fc0fd01aa170422b80bf03ae255457080f8817f03f4062822b0b82115c05f821301f31c1c35f81590da102fe47880be818b03f42e08096817f03f40c4822b018a02fc0f040c581fa170440b40bf871a0b2202bc99d00ae0b12030c18d0041015e14c805702a5007e07e8151026e051422b80c5027206545048671057202fc3d683630f662c743d7806109c6142400f406182be1e7c33887ab01f205c44a68622803f03f40af879f026e051422a815106f21e5c0d184570ce2007c0a3811501f205c4091879b02c608343c2806105721eb40ca8a09017e03141b187b3074e2bec3ba87af01de0bfc4cd415181aa059c0a8879e82cf03f40e5879101f204dc0a2845502aa19c43cb898f0a0a064a07cc0d501fa04dc0a2845703ae1e7c23f814301f21e420b2c0d50402043a0b0c0d50b2905163da814502bf03540a8c1a1140619c20a6c1f5099d05163cf815902b61e5c33882850f2104e607e8aff026f19c401680fd02721e7c09b87b5018a1eac33882670f5a067c3cb801f02aa1e4209bc1370f3e04e639f8670826f056c3c881bd0ce104360ac881281571edc055880481b7036c42d815b0d7e042e47881a481b7)) (q (ReplayFast.packedGroup 6 0x4001819501ea00341bb81bd0a0a15ac005802f000e05bc3a88193000a2c5c0bd8786801f002400080030246020c215825700950036002800c8007000c07a860702260502001c0f50c0e004400280010246110c3068013000614141b080e30b7617fc4e385fb01560c7409381630c11000e002800f000213bc4e3800303fa00240fa84cf020e000409188f70b460642009c009000a003c0008123023a005427781fd03ea041c4e38a8f01c616a40114011800a000407a860702c2169c00c85ff070a023a005c00f0002048c0f18245010a2a3c2668207092a03cc4c8808a800b0014000800b02c607840ca8a250c52003c1ff802903be021454283a30022064c0c481a1028a04ca008c0010016058c0028195005203fc00781e10d622a4407a83190246110c02a803b0079002e0028a2501ea003c00089a5001600cc1f1833703a60ddc358400b8002048c0418588800b003c000812301ea001403780930122004424c834b0082029400d80b10996066c0058139090a00b401980650062030a005c40500ee005a002c001001600140ff400b82fe03d4000800f0246025447f801d025a126402080a50016006c23884cb0026066c132401b927603240cf801780a2236c1324011800204b2007c0090002048c0f984cd038a10b42ac400d80020d82005c00903ea041c00f40038342063407140018012031407a80030242003c00680ff000200440a18955130a002c262847900360b140728039001203d4062812101fe00044aa8985004e2182005c143082200d424a80d30015004600480f5018a000c090800d01fe0004037800f06de008415b803702fa009c20c8011029a035400b80e110260564410401781ea03fc0be841901aa14140678025002e20dc09e87be804b207c3dd83671049004600480c50006048407a800d01fe00040078021004e106403782b7006e05f428280cf0632004424a83ef092e029402a8025018e161446d8ae1040e014426f807500f60364264893b0b9e010c01586ef0309010e02180ef016e13dc2948017103a207c26d8828802f0564408874d002e203a021c7d902b21f6a012c009018a16ec07189c70296081c06c80250089009e28284c50b4100960be8043061d004600480c50006003c00680ff0042048407a800100de0adc01b817d0a0a026c20a8055004a16ec071827102960e9c008830f04e602c406f809f004e0274022804381521eec0ac87b8806f0024282804703e6125426783a701c600963148a250249008616280390d45000604b800102f62c5c3c4877d006e056c3bc400d81ea00940b0800d004a010c0c3818b0041010e00480030242025c062815d006f1e24332877d050a05643bd400d8012000c0908025012e003c062803702ba00fc006877d0ef2056c3c4403f834205da01bc0f5058a00e40b08648804b00240078003024203140d9822b004a0b1401b89cf00721a8c0d0818d01d6023431b8009001e031400182c5007203d432481210632181c1b781130706045a01cc00903e62c3c26640378006048401c806c806b2b0c4ce8196804b08ac108400f8012000c09080c5002a003c04b8025045600d4583840303c100d6004809700de07cc02384cf00fe0e9c5434025801218a400a831b018a0dbc2b48b0703e60fdc26780e907922a44195803714ee03d418c81a3022d003e004801500060c6c07a812106320dbc00781f3008e2a3c2678495079200d403783a701c601ac19d88a1004a0cac54883e10c0d00d6001812101ea058400480c500ba0574332401583420512007c009018a017407a812113a2003c0b08009018a2c1c02e8015151e008c07189c7040e205c03684c51611008e07a806b00460cec0d981a8802b00240fa8860801f017424a8499014a0644430400d81ea0582001c009018a03d41c8804d00060f8c19e81bb001a00fc038801e801b002407a83e3066e0e44062835b008e2c1c4e8817302da039c0d988b100f216bc05d80fa8007002402680f50722031401988af0b3615ac02482910236003c0068261069609b40f681ef009e02340bf800300861a8c07f8183031a05c400f8067002a00d435686bd02ae1c02027c0330b360124097404d801203d41c880c5029200bc39f81bd00b6013400f81f302c205f2024c485062a132a00fc0f5003d011e00481f303a21332000c09702e205740a0804701fe073c000814300aa1e32000c171027619ac4da802d005e06f40248000808f05040ae8097039e05c407f81610ef900ce0048265018a035a012c0f914f5002e0048265018a0b12004c02502a200240858169058204840238033102a002c5424047804a0544004810b02d209d4124824b0582013c053402582a20024085816904ea08bc07c8121065603d418c8025028200dc08982530a2e155c004815101f218da01bc0f50c0d00960a88009021605a413a82bb05de00940348249049603e4160811101fe0202012ca6702a200240b4810b02421254137800b01720284202401f8262133a004c151001209d4267827d09990026125805700be029c12280f50066007c00480b5006e0cdc12d802500e6177c41d85b1026d002602b81510b36020c1a58008806f015c00f824901ea02d419b802500a601ca012c057003e092c02f80a702d21284004401f81ea016c00f400982f2015c125805f02a2) (ReplayFast.packedGroup 2 0x2001400384ef0012000c000812303ea041c26684250321001e001800f0002065409181150ad6002c00280f50a0a047401f802f037a0034003837702de064c3a880110b76038c4e381990bce063c0688059027e09ec2f04011807e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16512 : (runProg 6 (evenMask 217) (s16512,get4 s16512 0) p16512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h107 h110 h117 h120 h127 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16512 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z7472 u80 80),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R u91 Z1390 91) u123 123),Z2560,(R (R Z5390 u26 26) u90 90)⟩,⟨⟨(R u65 Z424 65),(R Z7753 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1732,Z2825,(R (R Z6754 u4 4) u28 28)⟩,⟨(R u71 Z742 71),(R u7 Z1993 7),Z3500,(R Z6872 u4 4)⟩,⟨Z1105,(R u43 (R u12 Z2252 12) 43),Z3864,(R (R Z7074 u80 80) u98 98)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7517,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u126 Z1530 126),Z2623,Z5656⟩,⟨(R u43 (R u12 Z497 12) 43),Z1821,(R u62 (R u57 Z2971 57) 62),(R (R Z6791 u4 4) u80 80)⟩,⟨(R u65 Z840 65),(R Z2053 u56 56),Z3633,Z6892⟩,⟨(R u7 Z1132 7),(R Z2318 u61 61),(R (R Z4941 u26 26) u90 90),Z7124⟩⟩,⟨⟨⟨Z292,Z7564,Z292,Z292⟩,(R u127 Z1588 127),(R Z2665 u123 123),(R (R Z5844 u56 56) u120 120)⟩,⟨Z632,Z1864,(R u126 Z3204 126),(R Z6814 u4 4)⟩,⟨(R (R Z911 u84 84) u90 90),Z2083,Z3710,(R Z6935 u80 80)⟩,⟨(R u71 Z1171 71),(R u62 Z2364 62),(R (R Z5018 u56 56) u120 120),(R Z7217 u28 28)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7639,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1659,(R u53 Z2729 53),(R Z6731 u4 4)⟩,⟨Z695,Z1928,Z3337,(R (R Z6846 u4 4) u28 28)⟩,⟨(R u53 Z1032 53),(R (R Z2188 u98 98) u110 110),Z3782,Z6990⟩,⟨(R u57 Z1254 57),(R Z2475 u64 64),(R (R Z5265 u56 56) u120 120),(R Z7398 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7481 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1427 91),Z2585,(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z431 65),Z7844,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1788 u3 3),(R (R Z2874 u117 117) u120 120),(R (R Z6764 u4 4) u80 80)⟩,⟨(R u71 Z749 71),(R u71 Z2010 71),Z3517,(R Z6877 u4 4)⟩,⟨Z1114,Z2279,Z3874,(R Z7080 u80 80)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z7521,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R u126 Z1542 126),Z2643,(R (R Z5669 u56 56) u120 120)⟩,⟨(R u12 Z547 12),Z1829,(R u57 (R u43 Z3021 43) 57),(R (R Z6798 u4 4) u98 98)⟩,⟨(R u65 Z849 65),Z2057,Z3645,Z6896⟩,⟨(R u7 Z1141 7),Z2336,Z4986,(R Z7146 u98 98)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7588 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u127 (R u91 Z1597 91) 127),(R u20 Z2676 20),Z6029⟩,⟨(R Z649 u69 69),(R Z1870 u98 98),(R u127 Z3257 127),(R Z6825 u4 4)⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 Z2115 121),Z3733,(R Z6941 u80 80)⟩,⟨Z1177,Z2401,(R (R Z5044 u56 56) u120 120),Z7244⟩⟩,⟨⟨⟨(R u71 Z363 71),Z7669,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1698 65),(R (R u53 Z2743 53) u61 61),(R Z6735 u4 4)⟩,⟨(R Z703 u110 110),Z1954,Z3382,(R (R Z6858 u4 4) u98 98)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u43 Z2209 43),Z3806,Z7017⟩,⟨(R u121 Z1279 121),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z5300 u56 56) u120 120),(R (R Z7413 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7494,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1470 u30 30) u61 61),(R Z2607 u98 98),(R (R Z5529 u56 56) u120 120)⟩,⟨Z473,(R (R Z1813 u67 67) u107 107),(R u121 Z2952 121),(R (R Z6779 u4 4) u80 80)⟩,⟨Z774,(R u71 Z2018 71),Z3610,Z6884⟩,⟨Z1121,(R (R Z2290 u76 76) u107 107),Z3879,Z7090⟩⟩,⟨⟨⟨Z247,(R Z7541 u98 98),Z247,Z247⟩,(R Z1574 u27 27),Z2651,(R (R Z5714 u56 56) u120 120)⟩,⟨Z599,Z1849,(R (R Z3094 u28 28) u64 64),(R Z6802 u4 4)⟩,⟨(R u65 Z856 65),Z2069,Z3663,Z6900⟩,⟨(R u7 Z1148 7),(R (R Z2345 u110 110) u125 125),Z5002,Z7163⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7592 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2694,(R Z6713 u4 4)⟩,⟨Z653,Z1899,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6834 u4 4)⟩,⟨(R u91 Z961 91),(R u121 Z2128 121),Z3758,Z6955⟩,⟨Z1210,(R u127 Z2435 127),(R (R Z5198 u26 26) u90 90),(R (R Z7299 u80 80) u98 98)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7705 u98 98),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1704 65),(R u62 (R u53 Z2780 53) 62),(R Z6743 u4 4)⟩,⟨(R u7 Z710 7),(R (R Z1975 u98 98) u110 110),Z3388,(R (R Z6862 u4 4) u98 98)⟩,⟨Z1076,(R u43 Z2243 43),Z3833,(R Z7060 u98 98)⟩,⟨(R u91 Z1370 91),(R u57 Z2509 57),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R Z7439 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7510,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1490,(R Z2612 u98 98),(R (R Z5640 u56 56) u120 120)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R Z1817 u67 67) u107 107),(R u121 Z2963 121),(R (R (R Z6785 u4 4) u80 80) u98 98)⟩,⟨(R u1 Z819 1),(R u71 Z2023 71),Z3616,Z6888⟩,⟨Z1126,(R Z2294 u76 76),Z4926,Z7107⟩⟩,⟨⟨⟨Z287,Z7557,Z287,Z287⟩,(R u127 Z1583 127),(R Z2660 u123 123),(R (R Z5765 u56 56) u120 120)⟩,⟨(R Z625 u5 5),Z1854,(R (R Z3119 u123 123) u128 128),(R (R Z6810 u4 4) u98 98)⟩,⟨(R u20 Z877 20),(R Z2079 u120 120),Z3690,(R Z6924 u98 98)⟩,⟨(R u71 Z1163 71),(R u62 Z2356 62),(R (R Z5009 u56 56) u120 120),Z7202⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7596 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1643,(R (R Z2714 u84 84) u120 120),(R Z6718 u4 4)⟩,⟨(R Z677 u30 30),(R (R Z1921 u69 69) u117 117),Z3321,(R (R Z6841 u4 4) u28 28)⟩,⟨(R u20 Z977 20),Z2159,Z3775,Z6978⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z2449 u107 107),Z5240,Z7307⟩⟩,⟨⟨⟨(R u65 Z415 65),Z7714,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1723,(R u126 Z2815 126),(R (R Z6749 u4 4) u80 80)⟩,⟨(R u7 Z719 7),(R u7 Z1984 7),Z3446,(R Z6867 u4 4)⟩,⟨Z1088,(R u43 Z2248 43),Z3860,(R Z7068 u80 80)⟩,⟨(R u91 Z1378 91),(R u121 Z2542 121),(R (R Z5366 u26 26) u90 90),(R (R Z7448 u28 28) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7474 u80 80),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R u91 Z1391 91) u123 123),Z2576,(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z427 65),(R Z7759 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1734,(R (R Z2850 u56 56) u63 63),(R Z6759 u4 4)⟩,⟨(R u71 Z745 71),(R u7 Z1995 7),Z3501,(R Z6874 u4 4)⟩,⟨Z1106,Z2254,Z3866,(R Z7075 u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7518,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u126 Z1535 126),Z2632,Z5657⟩,⟨(R u43 (R u12 Z500 12) 43),Z1823,(R u126 (R u121 Z2992 121) 126),(R Z6793 u4 4)⟩,⟨(R u65 Z843 65),(R Z2054 u56 56),Z3635,(R Z6893 u98 98)⟩,⟨(R u7 Z1135 7),(R Z2320 u61 61),(R (R Z4945 u26 26) u90 90),(R (R Z7129 u28 28) u98 98)⟩⟩,⟨⟨⟨Z293,(R Z7568 u28 28),Z293,Z293⟩,(R u127 Z1589 127),Z2666,(R (R Z5854 u56 56) u120 120)⟩,⟨Z635,(R Z1866 u98 98),(R u126 Z3206 126),(R Z6816 u4 4)⟩,⟨(R (R Z912 u84 84) u90 90),(R u57 (R u43 Z2086 43) 57),Z3713,(R (R Z6936 u28 28) u80 80)⟩,⟨(R u71 Z1172 71),(R u62 Z2365 62),(R (R Z5033 u56 56) u120 120),(R Z7240 u98 98)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z7641,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1663 1),(R u53 Z2735 53),(R Z6732 u4 4)⟩,⟨(R (R Z700 u80 80) u110 110),Z1931,Z3372,(R (R Z6847 u4 4) u28 28)⟩,⟨(R Z1044 u5 5),(R u43 Z2194 43),Z3801,(R Z7009 u98 98)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2477 u64 64),(R (R Z5274 u56 56) u120 120),(R Z7400 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7484 u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2590,(R (R Z5406 u26 26) u90 90)⟩,⟨Z436,Z1794,(R u57 Z2935 57),(R (R Z6771 u4 4) u98 98)⟩,⟨(R u71 Z751 71),(R u71 Z2012 71),Z3524,(R Z6879 u4 4)⟩,⟨Z1115,Z2280,Z3875,Z7083⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z7523 u28 28) u98 98),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u126 Z1546 126),Z2645,Z5670⟩,⟨(R u12 Z550 12),Z1830,Z3071,(R Z6799 u4 4)⟩,⟨(R u65 Z851 65),Z2058,Z3649,Z6897⟩,⟨(R u7 Z1143 7),Z2339,(R (R Z4988 u56 56) u120 120),(R Z7147 u98 98)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z7589 u28 28) u98 98),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u127 (R u91 Z1598 91) 127),(R u20 Z2681 20),Z6030⟩,⟨(R Z650 u69 69),Z1871,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z6829 u4 4) u28 28)⟩,⟨(R (R Z943 u3 3) u27 27),(R u121 Z2117 121),Z3735,(R Z6942 u80 80)⟩,⟨Z1182,(R u43 Z2402 43),(R (R Z5054 u56 56) u120 120),(R Z7252 u28 28)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7678,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1700 65),(R (R u53 Z2744 53) u61 61),(R Z6737 u4 4)⟩,⟨(R (R Z704 u80 80) u110 110),Z1966,Z3384,(R (R Z6859 u4 4) u98 98)⟩,⟨(R (R Z1073 u69 69) u117 117),(R u43 Z2210 43),Z3823,Z7020⟩,⟨(R u121 Z1280 121),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R Z5310 u56 56) u120 120),(R Z7421 u80 80)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7496,Z35,Z35⟩,(R (R Z1471 u30 30) u61 61),Z2608,(R (R Z5614 u56 56) u120 120)⟩,⟨Z484,(R Z1814 u67 67),(R u121 Z2953 121),(R (R Z6780 u4 4) u80 80)⟩,⟨(R u12 Z777 12),(R u71 Z2019 71),Z3611,Z6885⟩,⟨Z1123,(R (R Z2291 u76 76) u107 107),Z3881,Z7093⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z7544 u98 98),(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1578 u27 27) u63 63),Z2652,(R (R Z5729 u56 56) u120 120)⟩,⟨Z609,Z1850,(R (R Z3097 u28 28) u64 64),(R Z6804 u4 4)⟩,⟨Z859,Z2071,Z3665,Z6906⟩,⟨(R u7 Z1149 7),(R (R Z2346 u110 110) u125 125),Z5004,Z7164⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7593 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2695,(R Z6715 u4 4)⟩,⟨Z654,Z1902,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z6835 u4 4)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z2131 u107 107),Z3760,Z6957⟩,⟨Z1222,(R u127 Z2437 127),(R (R Z5201 u26 26) u90 90),(R Z7300 u80 80)⟩⟩,⟨⟨⟨(R Z386 u80 80),(R Z7707 u98 98),(R Z386 u80 80),(R Z386 u80 80)⟩,(R Z1706 u98 98),(R u62 (R u53 Z2781 53) 62),(R Z6744 u4 4)⟩,⟨(R u7 Z713 7),(R (R Z1976 u98 98) u110 110),Z3390,(R Z6863 u4 4)⟩,⟨Z1077,(R u43 Z2245 43),Z3854,Z7061⟩,⟨(R u91 Z1372 91),(R u57 (R u53 Z2512 53) 57),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),(R Z7440 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7512 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1495 u125 125),Z2613,(R (R Z5650 u56 56) u120 120)⟩,⟨(R Z491 u90 90),Z1818,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z6786 u4 4) u80 80)⟩,⟨(R u1 Z823 1),Z2030,Z3619,Z6889⟩,⟨Z1127,Z2295,Z4929,Z7113⟩⟩,⟨⟨⟨Z288,Z7558,Z288,Z288⟩,(R u91 Z1584 91),(R Z2661 u123 123),(R (R Z5771 u56 56) u120 120)⟩,⟨Z628,Z1861,(R (R Z3120 u123 123) u128 128),(R Z6811 u4 4)⟩,⟨Z883,(R Z2080 u120 120),Z3691,Z6925⟩,⟨(R u71 Z1165 71),(R u62 Z2358 62),Z5010,Z7204⟩⟩,⟨⟨⟨Z334,Z7625,Z334,Z334⟩,(R (R Z1655 u80 80) u128 128),(R (R Z2715 u84 84) u120 120),(R (R Z6721 u4 4) u28 28)⟩,⟨(R Z678 u30 30),(R (R Z1923 u69 69) u117 117),Z3326,(R (R Z6842 u4 4) u28 28)⟩,⟨(R u20 Z983 20),Z2166,Z3776,Z6980⟩,⟨(R (R Z1233 u84 84) u120 120),Z2454,Z5241,Z7309⟩⟩,⟨⟨⟨(R u65 Z418 65),Z7716,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1724,(R u126 Z2816 126),(R Z6750 u4 4)⟩,⟨(R u7 Z720 7),(R u7 Z1986 7),Z3447,(R Z6868 u4 4)⟩,⟨(R Z1098 u30 30),(R u43 (R u12 Z2249 12) 43),Z3861,(R Z7069 u80 80)⟩,⟨(R u91 Z1379 91),(R u121 Z2547 121),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),(R (R Z7451 u28 28) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7479 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u91 Z1392 91) u123 123),Z2581,(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R u65 Z428 65),Z7792,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1735,(R u127 Z2868 127),(R Z6760 u4 4)⟩,⟨(R u71 Z746 71),(R u7 Z1996 7),Z3505,(R Z6875 u4 4)⟩,⟨Z1109,(R u12 Z2255 12),Z3868,(R Z7077 u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7519,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u126 Z1536 126),Z2640,(R (R Z5660 u56 56) u120 120)⟩,⟨(R u91 Z531 91),Z1824,(R u126 (R u121 Z2996 121) 126),(R Z6795 u4 4)⟩,⟨(R u65 Z845 65),(R Z2055 u56 56),Z3642,Z6894⟩,⟨(R u7 Z1137 7),Z2332,(R (R Z4946 u26 26) u90 90),(R Z7130 u28 28)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7578 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u127 (R u91 Z1592 91) 127),(R u20 Z2670 20),(R (R Z5860 u56 56) u120 120)⟩,⟨(R Z646 u69 69),(R Z1867 u98 98),(R u126 Z3208 126),(R (R Z6819 u4 4) u28 28)⟩,⟨(R Z913 u84 84),(R u57 Z2089 57),Z3716,(R (R Z6938 u80 80) u98 98)⟩,⟨(R u71 Z1174 71),(R u62 Z2367 62),Z5037,Z7241⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7648 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u1 Z1666 1),(R (R u53 Z2740 53) u61 61),(R (R Z6733 u4 4) u80 80)⟩,⟨(R (R Z701 u80 80) u110 110),Z1937,Z3373,(R (R Z6856 u4 4) u98 98)⟩,⟨Z1051,(R u43 Z2198 43),Z3803,(R Z7011 u98 98)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2485,Z5292,(R Z7409 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7491 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1447,Z2593,(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z440,Z1797,(R (R u57 Z2948 57) u61 61),(R Z6774 u4 4)⟩,⟨(R u12 Z770 12),(R u71 Z2013 71),Z3528,(R Z6880 u4 4)⟩,⟨Z1118,Z2282,Z3876,Z7084⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z7527 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,(R Z1547 u90 90),Z2646,Z5709⟩,⟨(R u12 Z553 12),Z1832,(R Z3092 u64 64),(R Z6800 u4 4)⟩,⟨(R u65 Z853 65),Z2061,Z3651,Z6898⟩,⟨(R u7 Z1145 7),(R (R Z2342 u110 110) u125 125),Z4991,Z7153⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7590 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1606,(R u20 Z2682 20),(R Z6329 u80 80)⟩,⟨(R Z651 u69 69),(R u53 Z1879 53),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z6831 u4 4) u98 98)⟩,⟨(R u91 Z954 91),(R u121 Z2119 121),Z3738,Z6946⟩,⟨Z1184,(R u127 Z2430 127),(R (R Z5195 u26 26) u90 90),Z7288⟩⟩,⟨⟨⟨(R u71 Z366 71),Z7683,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1701 65),Z2772,(R (R Z6738 u4 4) u28 28)⟩,⟨Z705,(R (R Z1971 u98 98) u110 110),Z3385,(R (R Z6860 u4 4) u98 98)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u43 Z2212 43),Z3824,Z7029⟩,⟨(R u91 Z1368 91),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R (R Z7436 u80 80) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7502 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1485,(R Z2610 u98 98),Z5633⟩,⟨(R (R Z487 u76 76) u90 90),(R (R Z1815 u67 67) u107 107),(R u121 Z2961 121),(R (R Z6782 u4 4) u80 80)⟩,⟨Z811,(R u71 Z2021 71),Z3613,(R Z6886 u80 80)⟩,⟨Z1124,(R (R Z2292 u76 76) u107 107),(R (R Z4921 u26 26) u90 90),(R Z7097 u28 28)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7547,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1579 u27 27) u63 63),Z2655,(R (R Z5735 u56 56) u120 120)⟩,⟨(R Z620 u5 5),Z1851,Z3117,(R Z6807 u4 4)⟩,⟨Z864,Z2074,Z3670,Z6913⟩,⟨(R u71 Z1158 71),(R u62 Z2351 62),Z5005,Z7165⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7594 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1633,Z2700,(R (R Z6716 u4 4) u80 80)⟩,⟨Z657,(R Z1919 u69 69),Z3318,(R Z6837 u4 4)⟩,⟨(R u20 Z971 20),Z2136,Z3762,(R Z6961 u28 28)⟩,⟨(R Z1229 u84 84),(R u127 Z2441 127),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R Z7302 u80 80)⟩⟩,⟨⟨⟨Z387,(R Z7710 u98 98),Z387,Z387⟩,Z1715,(R u62 Z2789 62),(R Z6746 u4 4)⟩,⟨(R u7 Z714 7),Z1977,Z3443,(R Z6864 u4 4)⟩,⟨Z1079,(R u43 (R u12 Z2246 12) 43),Z3858,Z7063⟩,⟨(R u91 Z1373 91),(R u121 Z2535 121),(R (R Z5363 u26 26) u90 90),(R Z7442 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7514 u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1496 u125 125),Z2619,Z5653⟩,⟨(R (R Z492 u76 76) u90 90),Z1819,(R u62 (R u57 Z2966 57) 62),(R (R Z6788 u4 4) u80 80)⟩,⟨(R u1 Z825 1),Z2041,Z3620,Z6890⟩,⟨Z1128,Z2310,Z4930,Z7114⟩⟩,⟨⟨⟨Z289,Z7559,Z289,Z289⟩,(R u91 Z1585 91),(R Z2663 u123 123),Z5772⟩,⟨Z629,Z1862,(R u62 Z3191 62),(R Z6812 u4 4)⟩,⟨Z897,(R Z2081 u120 120),Z3696,Z6927⟩,⟨(R u71 Z1167 71),(R u62 Z2360 62),Z5013,Z7210⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7628,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1656 u80 80) u128 128),(R (R Z2717 u84 84) u120 120),(R Z6727 u4 4)⟩,⟨Z683,Z1924,Z3328,(R (R Z6843 u4 4) u28 28)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z2183 u98 98) u110 110),Z3778,(R Z6982 u28 28)⟩,⟨(R (R Z1234 u84 84) u120 120),Z2463,(R (R Z5255 u56 56) u120 120),(R Z7322 u28 28)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z7725,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1726,(R u126 Z2818 126),(R Z6751 u4 4)⟩,⟨(R u7 Z722 7),(R u7 Z1987 7),Z3449,(R Z6869 u4 4)⟩,⟨(R Z1100 u30 30),(R u43 Z2250 43),Z3862,(R Z7071 u80 80)⟩,⟨(R u91 Z1384 91),(R u121 Z2548 121),(R (R Z5376 u26 26) u90 90),(R (R Z7464 u80 80) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7480 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u91 Z1393 91) u123 123),Z2582,(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z430 65),Z7838,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u43 Z1773 43),(R u127 Z2869 127),(R Z6762 u4 4)⟩,⟨(R u71 Z748 71),(R u71 Z2007 71),Z3508,(R Z6876 u4 4)⟩,⟨Z1113,(R u12 Z2261 12),Z3873,(R Z7078 u80 80)⟩⟩,⟨⟨⟨Z180,Z7520,Z180,Z180⟩,(R u126 Z1541 126),Z2642,Z5665⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z1826,(R u126 (R u121 Z2997 121) 126),(R (R Z6796 u4 4) u28 28)⟩,⟨(R u65 Z847 65),(R Z2056 u56 56),Z3644,Z6895⟩,⟨(R u7 Z1139 7),Z2334,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R Z7132 u28 28)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7583,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u127 Z1595 127),(R u20 Z2675 20),(R (R Z5866 u56 56) u120 120)⟩,⟨(R Z647 u69 69),(R Z1868 u98 98),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z6824 u4 4)⟩,⟨(R (R Z914 u84 84) u90 90),(R u57 (R u43 Z2095 43) 57),Z3722,(R Z6939 u80 80)⟩,⟨(R u71 Z1175 71),(R u62 Z2368 62),(R (R Z5039 u56 56) u120 120),Z7243⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7663 u98 98),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u1 Z1672 1),(R (R u53 Z2741 53) u61 61),(R Z6734 u4 4)⟩,⟨(R (R Z702 u80 80) u110 110),Z1953,Z3380,(R (R Z6857 u4 4) u98 98)⟩,⟨(R Z1070 u69 69),(R u43 Z2207 43),Z3805,(R Z7014 u98 98)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2502 u80 80) u110 110),(R (R Z5295 u56 56) u120 120),(R Z7412 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7493 u98 98),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1461,Z2599,(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u12 Z453 12),Z1803,(R u121 Z2951 121),(R Z6777 u4 4)⟩,⟨(R u12 Z771 12),(R u71 Z2016 71),Z3591,(R Z6881 u4 4)⟩,⟨Z1119,Z2285,Z3878,(R Z7085 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z7539 u98 98),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1553,Z2649,Z5710⟩,⟨(R u12 Z559 12),Z1835,(R (R Z3093 u28 28) u64 64),(R Z6801 u4 4)⟩,⟨(R u65 Z854 65),Z2067,Z3661,Z6899⟩,⟨(R u7 Z1146 7),(R (R Z2344 u110 110) u125 125),Z4994,Z7158⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7591 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1614,(R u20 Z2686 20),Z6694⟩,⟨Z652,(R Z1893 u5 5),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z6832 u4 4)⟩,⟨(R u91 Z958 91),(R u121 Z2126 121),Z3756,(R Z6949 u28 28)⟩,⟨(R u20 Z1193 20),Z2431,(R (R Z5197 u26 26) u90 90),(R (R Z7297 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z7693 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u65 Z1703 65),(R u62 (R u53 Z2777 53) 62),(R (R Z6740 u4 4) u98 98)⟩,⟨(R u7 Z707 7),(R (R Z1972 u98 98) u110 110),Z3386,(R (R Z6861 u4 4) u98 98)⟩,⟨(R (R Z1075 u69 69) u117 117),Z2242,Z3830,(R Z7058 u28 28)⟩,⟨(R u91 Z1369 91),Z2507,(R (R Z5346 u26 26) u90 90),(R Z7437 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7508,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1487,(R Z2611 u98 98),(R (R Z5635 u56 56) u120 120)⟩,⟨(R (R Z489 u76 76) u90 90),(R (R Z1816 u67 67) u107 107),(R u121 Z2962 121),(R (R (R Z6783 u4 4) u28 28) u80 80)⟩,⟨(R u1 Z814 1),(R u71 Z2022 71),Z3615,Z6887⟩,⟨Z1125,(R (R Z2293 u76 76) u107 107),Z4924,Z7102⟩⟩,⟨⟨⟨(R Z271 u5 5),Z7550,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u91 Z1580 91),Z2658,(R (R Z5740 u56 56) u120 120)⟩,⟨(R Z621 u5 5),Z1853,(R (R Z3118 u123 123) u128 128),(R (R Z6808 u4 4) u28 28)⟩,⟨Z871,(R Z2077 u120 120),Z3689,(R Z6922 u28 28)⟩,⟨(R u71 Z1161 71),(R u62 Z2354 62),Z5006,(R Z7197 u80 80)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7595 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1637,Z2706,(R Z6717 u4 4)⟩,⟨Z663,(R (R Z1920 u69 69) u117 117),Z3319,(R (R (R Z6840 u4 4) u28 28) u98 98)⟩,⟨(R u20 Z974 20),Z2157,Z3763,(R Z6972 u28 28)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u127 Z2443 127),(R (R Z5206 u26 26) u90 90),(R Z7303 u80 80)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z7713,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1720,(R u62 Z2790 62),(R Z6748 u4 4)⟩,⟨(R u7 Z716 7),(R u7 Z1981 7),Z3445,(R Z6865 u4 4)⟩,⟨Z1082,(R u43 Z2247 43),Z3859,Z7064⟩,⟨(R u91 Z1375 91),(R u121 Z2541 121),(R (R Z5365 u26 26) u90 90),(R (R Z7446 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7515,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1499 u125 125),Z2620,Z5655⟩,⟨Z493,Z1820,(R u62 (R u57 Z2970 57) 62),(R (R Z6789 u4 4) u80 80)⟩,⟨(R u1 Z827 1),Z2052,Z3632,(R Z6891 u28 28)⟩,⟨Z1129,(R Z2316 u61 61),(R (R Z4938 u26 26) u90 90),Z7123⟩⟩,⟨⟨⟨Z290,Z7562,Z290,Z290⟩,(R u127 (R u91 Z1586 91) 127),(R Z2664 u123 123),(R (R Z5786 u56 56) u120 120)⟩,⟨Z631,Z1863,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6813 u4 4)⟩,⟨Z909,(R Z2082 u120 120),Z3708,Z6928⟩,⟨(R u71 Z1169 71),(R u62 Z2362 62),Z5014,Z7213⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7633 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1657 u80 80) u128 128),(R (R Z2718 u84 84) u120 120),(R Z6729 u4 4)⟩,⟨Z684,Z1925,Z3333,(R (R Z6844 u4 4) u28 28)⟩,⟨Z1023,(R (R Z2187 u98 98) u110 110),Z3780,Z6988⟩,⟨Z1235,Z2472,Z5260,Z7393⟩⟩,⟨⟨⟨(R u65 Z422 65),Z7728,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1729,(R (R Z2821 u117 117) u120 120),(R Z6753 u4 4)⟩,⟨(R u7 Z723 7),(R u7 Z1990 7),Z3454,(R Z6870 u4 4)⟩,⟨Z1103,(R u43 (R u12 Z2251 12) 43),Z3863,(R (R Z7072 u28 28) u80 80)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z2556 u117 117),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R Z7470 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16512 ok16512)
