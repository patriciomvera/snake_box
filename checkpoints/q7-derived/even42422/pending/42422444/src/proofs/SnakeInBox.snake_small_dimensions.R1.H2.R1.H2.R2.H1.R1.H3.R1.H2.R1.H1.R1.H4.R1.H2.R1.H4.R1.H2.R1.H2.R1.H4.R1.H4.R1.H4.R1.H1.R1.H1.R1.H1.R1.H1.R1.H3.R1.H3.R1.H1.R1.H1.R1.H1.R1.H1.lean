import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s16634 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 891803990382395400) (lf 286739) (lf 286739)) (lf 16644513974) (lf 2040037) (lf 128657893703776)) (node (node (lf 12013723795) (lf 828752502127362080) (lf 12013723795) (lf 12013723795)) (lf 4765294659) (lf 16712130777) (lf 139650862661696)) (node (lf 1318945) (lf 1654980) (lf 3309887) (lf 134702523645972)) (node (lf 26941055131685) (lf 136354476007636) (lf 102266124582956) (lf 138000118186026))) (node (node (node (lf 4630683653) (lf 107757508788232) (lf 4630683653) (lf 4630683653)) (lf 9224227824150619963546) (lf 7315742765) (lf 8634058105779951190060)) (node (node (lf 10604437650) (lf 7305658340891777351716) (lf 10604437650) (lf 10604437650)) (lf 11953868501719538221060) (lf 208915397443676) (lf 128657491050586)) (node (lf 15235063971) (lf 1827023) (lf 3473749) (lf 134700241387542)) (node (lf 4228259887) (lf 6241869909) (lf 119858981978166) (lf 134702926594110))) (node (node (node (lf 94567664820356) (lf 738671705970737172) (lf 94567664820356) (lf 94567664820356)) (lf 106115691405487) (lf 13651140118577370775602) (lf 9371846809433940754486)) (node (node (lf 1270046982769172498) (lf 855785095410728998) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 113263121064130) (lf 3318163) (lf 134700240912392)) (node (lf 94569074278532) (lf 51132995624981) (lf 3359083) (lf 137999447097376)) (node (lf 417827) (lf 53332690051105) (lf 1572928) (lf 1130525565549002822))) (node (node (node (lf 5435957257) (lf 828750302432985110) (lf 5435957257) (lf 5435957257)) (lf 9371810785588751483038) (lf 2040053) (lf 116560715481146)) (node (node (lf 4228112411) (lf 972885284000301124) (lf 4228112411) (lf 4228112411)) (lf 13490512069) (lf 3457321) (lf 134703328296968)) (node (lf 162730942431240) (lf 53332287332425) (lf 3506553) (lf 137999715794980)) (node (lf 105015777091751) (lf 15772442819) (lf 125358553464916) (lf 82468740972552)))) (node (node (node (node (lf 1204357) (lf 12348424200) (lf 1204357) (lf 1204357)) (lf 34638576050203) (lf 1925227) (lf 136354743648356)) (node (node (lf 1220629) (lf 8191093047033168429088) (lf 1220629) (lf 1220629)) (lf 13624713411) (lf 2056315) (lf 123158724870216)) (node (lf 123708011454609) (lf 1695823) (lf 3547567) (lf 972858891627593748)) (node (lf 11068532859376786243596) (lf 1794139) (lf 1409068) (lf 1130514568553513002))) (node (node (node (lf 11074183301) (lf 118753162035208) (lf 11074183301) (lf 11074183301)) (lf 12685107373) (lf 1925295) (lf 9150611975841031946284)) (node (node (lf 2214780949) (lf 891802890870849572) (lf 2214780949) (lf 2214780949)) (lf 14295802051) (lf 2089087) (lf 136354475212896)) (node (lf 12013887651) (lf 12396644407632502259728) (lf 3440987) (lf 1130525562327777302)) (node (lf 11745452199) (lf 69825498701903) (lf 136351656640566) (lf 134704671424600))) (node (node (node (lf 1433745) (lf 828753600833699860) (lf 1433745) (lf 1433745)) (lf 140200686117047) (lf 2007219) (lf 139650191573046)) (node (node (lf 120409073868947) (lf 101166210482214) (lf 120409073868947) (lf 120409073868947)) (lf 1646665) (lf 3178765) (lf 137999446966280)) (node (lf 1026915284114751620) (lf 12544200349672429731860) (lf 3482023) (lf 1130525562998865952)) (node (lf 12282388627) (lf 12986944728738600517664) (lf 136352327729216) (lf 138003608223824))) (node (node (node (lf 10805715085) (lf 855785094336987158) (lf 10805715085) (lf 10805715085)) (lf 35738356162593) (lf 991351) (lf 139650460008506)) (node (node (lf 6375858207) (lf 972886383511928902) (lf 6375858207) (lf 6375858207)) (lf 1663051) (lf 3309867) (lf 138002265882632)) (node (lf 10994520702001000833058) (lf 5973385289) (lf 3375485) (lf 1130496976098770982)) (node (lf 105015642742935) (lf 59930162520133) (lf 1785946) (lf 747685501624123400)))) (node (node (node (node (lf 1597587) (lf 104465953177608) (lf 1597587) (lf 1597587)) (lf 103916399648939) (lf 13355992207901063725098) (lf 139654620758136)) (node (node (lf 116558232961156) (lf 891813892027105312) (lf 116558232961156) (lf 116558232961156)) (lf 14161600707) (lf 1007675) (lf 119860995244116)) (node (lf 1008911880453079184) (lf 5302214727) (lf 3342663) (lf 1130494776001740822)) (node (lf 103915460010125) (lf 122610245066955) (lf 128654404042796) (lf 16845832240))) (node (node (node (lf 139273) (lf 972854491231944716) (lf 139273) (lf 139273)) (lf 35738356244535) (lf 1007735) (lf 8412553067204515938358)) (node (node (lf 5972959255) (lf 101166076264484) (lf 5972959255) (lf 5972959255)) (lf 15369576645) (lf 17114783967) (lf 9150593986731289870426)) (node (lf 6778298403) (lf 14698586323) (lf 3514795) (lf 137999044444186)) (node (lf 1433767) (lf 140202699612367) (lf 116560715481146) (lf 1130514569895690302))) (node (node (node (lf 1695919) (lf 855785094202769428) (lf 1695919) (lf 1695919)) (lf 105015911309471) (lf 2023603) (lf 9372062982216054931510)) (node (node (lf 119859250946194) (lf 7969885243834116915238) (lf 119859250946194) (lf 119859250946194)) (lf 48933703852103) (lf 3162383) (lf 137999849668616)) (node (lf 11678310562) (lf 119311307530389) (lf 3473779) (lf 134701180649508)) (node (lf 3422855189) (lf 15101313184) (lf 119860189937736) (lf 747678904554258440))) (node (node (node (lf 1812127763) (lf 6051252716781923729434) (lf 1812127763) (lf 1812127763)) (lf 106115691421857) (lf 17114800375) (lf 9150566947541339553850)) (node (node (lf 14966595743) (lf 122058139484240) (lf 14966595743) (lf 14966595743)) (lf 12175328519692063694914) (lf 3391797) (lf 138003205521416)) (node (lf 129205167038635) (lf 8120967257) (lf 3473789) (lf 138001058676774)) (node (lf 9076653869361651925158) (lf 13134568224772871192612) (lf 2031736) (lf 87966299193352)))) (node (node (node (node (lf 2483101701) (lf 12348686344) (lf 2483101701) (lf 2483101701)) (lf 105015911276699) (lf 15772442795) (lf 123156845821996)) (node (node (lf 14228299908) (lf 891800692518862880) (lf 14228299908) (lf 14228299908)) (lf 1613893) (lf 2056379) (lf 136353669906516)) (node (lf 2886000675) (lf 14966972619) (lf 3211601) (lf 134702523662358)) (node (lf 103365704188044) (lf 1126021967331868826) (lf 105565330604086) (lf 16442327088))) (node (node (node (lf 147335631970308) (lf 7969669061156398088212) (lf 147335631970308) (lf 147335631970308)) (lf 69823350956063) (lf 1007667) (lf 9150449851752004452406)) (node (node (lf 5972860937) (lf 828755801064947750) (lf 5972860937) (lf 5972860937)) (lf 15369543813) (lf 3187075) (lf 9150612004428334268512)) (node (lf 6778363941) (lf 14698569875) (lf 3457381) (lf 137999044706330)) (node (lf 11215908654132681342992) (lf 1144037465621479582) (lf 128655343566906) (lf 134703328395332))) (node (node (node (lf 3288473613) (lf 972878684514615316) (lf 3288473613) (lf 3288473613)) (lf 140200551833759) (lf 1859795) (lf 8412580091001303466042)) (node (node (lf 2214846487) (lf 972881985465417790) (lf 2214846487) (lf 2214846487)) (lf 44535120437257) (lf 3227927) (lf 16443179016)) (node (lf 2617548809) (lf 1098997070630109332) (lf 3408249) (lf 1103489671851704356)) (node (lf 20669825044) (lf 7181475939) (lf 139651399532616) (lf 972858889278226440))) (node (node (node (lf 10403094675) (lf 101165405175834) (lf 10403094675) (lf 10403094675)) (lf 106115624304800) (lf 206716307161176) (lf 9371999934020294885434)) (node (node (lf 12819095703) (lf 972886377069412422) (lf 12819095703) (lf 12819095703)) (lf 15772377291) (lf 3522869) (lf 137998105182220)) (node (lf 1053937981860438178) (lf 136903762026697) (lf 3408255) (lf 137999850012710)) (node (lf 9076653868811560468630) (lf 15369543845) (lf 128657491050586) (lf 90165322481672))))) (node (node (node (node (node (lf 548883) (lf 91264834125832) (lf 548883) (lf 548883)) (lf 136352328261814) (lf 1876169) (lf 136354475212896)) (node (node (lf 14161207443) (lf 7231862355198526914592) (lf 14161207443) (lf 14161207443)) (lf 5033730115) (lf 16712130745) (lf 9371972915721065496640)) (node (lf 6510092321) (lf 13557596300) (lf 3350935) (lf 1130512368053829652)) (node (lf 26941055131661) (lf 136354006204616) (lf 105564659515436) (lf 138001058709546))) (node (node (node (lf 10000375941) (lf 972885277557686280) (lf 10000375941) (lf 10000375941)) (lf 9224218816401005428890) (lf 7315693613) (lf 9150566939844758159404)) (node (node (lf 12215050386) (lf 7969741127546529169444) (lf 12215050386) (lf 12215050386)) (lf 11953940559313576148996) (lf 2056381) (lf 136354072559706)) (node (lf 11476983971) (lf 53331750412361) (lf 3490133) (lf 137998776270870)) (node (lf 3154468903) (lf 6510321749) (lf 123157516910646) (lf 138001998348358))) (node (node (node (lf 647215) (lf 828752501322055700) (lf 647215) (lf 647215)) (lf 106115691405471) (lf 2023669) (lf 116560447045686)) (node (node (lf 10404369013426501148690) (lf 882806693175001126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 13423403202) (lf 3514795) (lf 137998775795720)) (node (lf 125355869642914) (lf 48933972254741) (lf 3391851) (lf 134702523744288)) (node (lf 3959873587) (lf 53332690018385) (lf 123158187999296) (lf 138002265931850))) (node (node (node (lf 3288604689) (lf 7969714098252183502870) (lf 3288604689) (lf 3288604689)) (lf 9371810785588483047582) (lf 2007269) (lf 8634031091878768312378)) (node (node (lf 6375596059) (lf 999906881764573252) (lf 6375596059) (lf 6375596059)) (lf 14564270279) (lf 3522857) (lf 138001863180296)) (node (lf 1400875) (lf 66526963769429) (lf 3539321) (lf 1103500666968145956)) (node (lf 105015777091735) (lf 15772442787) (lf 128657088397396) (lf 972859988789870600)))) (node (node (node (node (lf 1335429) (lf 108856349163528) (lf 1335429) (lf 1335429)) (lf 32439015923739) (lf 58830516477995) (lf 139653278580836)) (node (node (lf 5704425491) (lf 747685502295261216) (lf 5704425491) (lf 5704425491)) (lf 14161584323) (lf 1040507) (lf 125357748158536)) (node (lf 105563922088080) (lf 5436465227) (lf 3227973) (lf 1130488178931875862)) (node (lf 103915460059301) (lf 52232909840411) (lf 119858310889516) (lf 138000118448170))) (node (node (node (lf 13221666949) (lf 7969732107153134878732) (lf 13221666949) (lf 13221666949)) (lf 12953559213) (lf 2089167) (lf 9371972904725949218860)) (node (node (lf 1543675913) (lf 90165322580004) (lf 1543675913) (lf 1543675913)) (lf 15369543875) (lf 1720444884832141406) (lf 139654620758136)) (node (lf 15235113123) (lf 1728595) (lf 3318163) (lf 1130491477735243802)) (node (lf 12819226795) (lf 140202833862875) (lf 139650191573046) (lf 134705074077790))) (node (node (node (lf 1695889) (lf 7969759133148945661972) (lf 1695889) (lf 1695889)) (lf 140200686117039) (lf 2056439) (lf 9150566945342316298294)) (node (node (lf 102265185853586) (lf 972878685722574886) (lf 102265185853586) (lf 102265185853586)) (lf 44535120453701) (lf 3195149) (lf 134701180551176)) (node (lf 125355869642884) (lf 12544182333624451366932) (lf 3359091) (lf 1103473179177041956)) (node (lf 12550824099) (lf 12986944727638820388896) (lf 139650862661696) (lf 675621309442588680))) (node (node (node (lf 1204243) (lf 101165136740374) (lf 1204243) (lf 1204243)) (lf 175926223028272) (lf 8121147447) (lf 8265123232001670463546)) (node (node (lf 10805829787) (lf 999907981276201030) (lf 10805829787) (lf 10805829787)) (lf 58829979607107) (lf 3522861) (lf 16442327048)) (node (lf 10994736881380318601250) (lf 8120901717) (lf 3391869) (lf 134701314867238)) (node (lf 135802505322663) (lf 1603340847750594628) (lf 1835104) (lf 87964151709704)))) (node (node (node (node (lf 1597603) (lf 107764488110088) (lf 1597603) (lf 1597603)) (lf 103916399648923) (lf 109412288167125515646877738) (lf 8412535047308448284716)) (node (node (lf 14228299922) (lf 101165807829024) (lf 14228299922) (lf 14228299922)) (lf 15235342531) (lf 2089211) (lf 123159530176596)) (node (lf 1008911880453079184) (lf 6375989323) (lf 3195211) (lf 1130496975025029142)) (node (lf 103365704237220) (lf 122610245066907) (lf 136350985551916) (lf 138001460478000))) (node (node (node (lf 598025) (lf 5903633724897170210836) (lf 598025) (lf 598025)) (lf 69823350956091) (lf 974947) (lf 9150422830154240180278)) (node (node (lf 5972877321) (lf 891802891542118436) (lf 5972877321) (lf 5972877321)) (lf 13490495621) (lf 17114783935) (lf 9371954915616207143002)) (node (lf 368677) (lf 14295916739) (lf 3375461) (lf 138001058578458)) (node (lf 1564847) (lf 140202699612319) (lf 119859250413626) (lf 138001460625470))) (node (node (node (lf 113261375897744) (lf 882806691967041556) (lf 113261375897744) (lf 113261375897744)) (lf 140200551866551) (lf 2056419) (lf 7379562422871689527354)) (node (node (lf 981886983952621714) (lf 972868784883367974) (lf 981886983952621714) (lf 981886983952621714)) (lf 44535120453641) (lf 3211535) (lf 138000118136840)) (node (lf 12215181474) (lf 117112149942421) (lf 3539315) (lf 137999715532836)) (node (lf 20669939748) (lf 15101264032) (lf 123158724870216) (lf 81367081844744))) (node (node (node (lf 3422773267) (lf 828753601236353050) (lf 3422773267) (lf 3422773267)) (lf 106115691389089) (lf 16712130743) (lf 9371927876426256826426)) (node (node (lf 10671579287) (lf 891820483728162884) (lf 10671579287) (lf 10671579287)) (lf 14698537163) (lf 3424565) (lf 134705073340424)) (node (lf 129205167055019) (lf 8120901705) (lf 3539325) (lf 1130507971215212582)) (node (lf 9076653869361651925142) (lf 1603340847750348836) (lf 2080894) (lf 972865486348091400)))) (node (node (node (node (lf 4630585349) (lf 118759604551688) (lf 4630585349) (lf 4630585349)) (lf 105015911211163) (lf 15772246187) (lf 136350985551916)) (node (node (lf 1237015) (lf 7969885240535582031904) (lf 1237015) (lf 1237015)) (lf 46734143692867) (lf 1007725) (lf 139652204838996)) (node (lf 11208532131) (lf 1695947) (lf 3244369) (lf 1103486372377247766)) (node (lf 1433647) (lf 1126021967331803290) (lf 109963377180726) (lf 16844980272))) (node (node (node (lf 9731940485) (lf 828750302298767380) (lf 9731940485) (lf 9731940485)) (lf 69823216705591) (lf 811091) (lf 8043681236124437119030)) (node (node (lf 5972959241) (lf 101166210220070) (lf 5972959241) (lf 5972959241)) (lf 125908377182341) (lf 3195139) (lf 9150639028225121796196)) (node (lf 6778298373) (lf 981901281160872082) (lf 3539301) (lf 1130525562596212762)) (node (lf 1466419) (lf 1144037465621381278) (lf 136351925076026) (lf 1130514570432561222))) (node (node (node (lf 5435957261) (lf 7969849205141493235732) (lf 5435957261) (lf 5435957261)) (lf 7084410014100092207262) (lf 1859763) (lf 9150449853951027707962)) (node (node (lf 4228128799) (lf 891820490707484740) (lf 4228128799) (lf 4228128799)) (lf 48933166948361) (lf 3326231) (lf 16845832200)) (node (lf 3288653833) (lf 1098995421161226388) (lf 3424633) (lf 1103490771363348516)) (node (lf 1499191) (lf 876643) (lf 1736788) (lf 720658405899026440))) (node (node (node (lf 12013707411) (lf 6125057710773940551712) (lf 12013707411) (lf 12013707411)) (lf 106115624272032) (lf 25233924214) (lf 9372062984415078187066)) (node (lf 14966579351) (lf 129207314768067) (lf 3522871) (lf 738671711003901972)) (node (lf 1053944579064430763) (lf 136904298930377) (lf 3441023) (lf 1103500667102363686)) (node (lf 136902151184567) (lf 1099004218327990436) (lf 136354072559706) (lf 972867685371379720))))) (node (node (node (node (node (lf 548899) (lf 972868784883023880) (lf 548899) (lf 548899)) (lf 16644571321) (lf 2040009) (lf 139653010145376)) (node (node (lf 12013756563) (lf 7305649331493499338784) (lf 12013756563) (lf 12013756563)) (lf 5033746499) (lf 16711884985) (lf 9372062987713613070400)) (node (lf 53330676293649) (lf 1654924) (lf 3408193) (lf 137998642053140)) (node (lf 24741897609229) (lf 136354476007624) (lf 109962706092076) (lf 1130507971483648042))) (node (node (node (lf 11074117765) (lf 108857020432392) (lf 11074117765) (lf 11074117765)) (lf 9224227823600260169882) (lf 2089195) (lf 8412724198492798189612)) (node (node (lf 12215107735) (lf 7969759141945038684196) (lf 12215107735) (lf 12215107735)) (lf 13490495683) (lf 2007229) (lf 125359358771296)) (node (lf 12013854883) (lf 12396644407632502259728) (lf 3539285) (lf 1103500666028621846)) (node (lf 4228243499) (lf 1826911) (lf 125356540198966) (lf 138002266783818))) (node (node (node (lf 1216014783430770704) (lf 8191093040436098662420) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 140200686117051) (lf 2007267) (lf 8412670160794827784246)) (node (node (lf 120407194820755) (lf 891813892429758502) (lf 120407194820755) (lf 120407194820755)) (lf 13826064583) (lf 3547567) (lf 134700509380616)) (node (lf 1026915284114751620) (lf 51132995510293) (lf 3441003) (lf 1130507970812559392)) (node (lf 12550856883) (lf 53332689952801) (lf 125357211287616) (lf 1130525565817438282))) (node (node (node (lf 5436088337) (lf 8191093041535610290198) (lf 5436088337) (lf 5436088337)) (lf 9371806279240076607646) (lf 2007253) (lf 119859250413626)) (node (node (lf 4228112407) (lf 909835988728627270) (lf 4228112407) (lf 4228112407)) (lf 14564270277) (lf 3195179) (lf 134703462531080)) (node (lf 58827831877675) (lf 6510288981) (lf 3187075) (lf 1103503965503078436)) (node (lf 101717107859607) (lf 1053967672365564066) (lf 136353669906516) (lf 101165404733448)))) (node (node (node (node (lf 1597573) (lf 5369102344) (lf 1597573) (lf 1597573)) (lf 11585104751532957909034) (lf 13355992207901063921738) (lf 136355146301546)) (node (node (lf 696341) (lf 828753601639006240) (lf 696341) (lf 696341)) (lf 15235326147) (lf 1007723) (lf 136352864600136)) (node (lf 123156108132496) (lf 5436465223) (lf 3342661) (lf 1130491477466808342)) (node (lf 95119232770189) (lf 50033349713947) (lf 123156845821996) (lf 1130525563669954602))) (node (node (node (lf 13221798021) (lf 828753600296828940) (lf 13221798021) (lf 13221798021)) (lf 105565801365676) (lf 2089135) (lf 9150638997438796218412)) (node (node (lf 5972877333) (lf 972867685371478052) (lf 5972877333) (lf 5972877333)) (lf 125908377182403) (lf 1720444884832141374) (lf 8412724223781565628506)) (node (lf 8338730055520019054755) (lf 6107603027) (lf 3440993) (lf 1130494776270176282)) (node (lf 1433771) (lf 123710025195679) (lf 105565599039546) (lf 138003608961118))) (node (node (node (lf 1433759) (lf 101165002260500) (lf 1433759) (lf 1433759)) (lf 140200686117023) (lf 2023651) (lf 8412724203990356328502)) (node (node (lf 119857371898002) (lf 999900283486847014) (lf 119857371898002) (lf 119857371898002)) (lf 48933166964805) (lf 3244301) (lf 137999715434504)) (node (lf 1368103) (lf 12544200348022960848916) (lf 3391859) (lf 1130494776941264932)) (node (lf 12550824083) (lf 123710025179297) (lf 116561655005256) (lf 720657306387382280))) (node (node (node (lf 1543675923) (lf 972878684648833046) (lf 1543675923) (lf 1543675923)) (lf 175926222913568) (lf 1040503) (lf 8412697184591615311930)) (node (node (lf 10805829783) (lf 111063023091786) (lf 10805829783) (lf 10805829783)) (lf 1486237360290619458) (lf 3309873) (lf 16844980232)) (node (lf 102816082665643) (lf 66526963769417) (lf 3416479) (lf 137999849750566)) (node (lf 135801968320663) (lf 1603340847750594596) (lf 1867876) (lf 101165807435784)))) (node (node (node (node (lf 106663500726404) (lf 108863999754248) (lf 106663500726404) (lf 106663500726404)) (lf 103916399583387) (lf 13355992207350703931434) (lf 8412670155297269645356)) (node (node (lf 116558232961156) (lf 972878685319921696) (lf 116558232961156) (lf 116558232961156)) (lf 14161633475) (lf 2056427) (lf 125358553464916)) (node (lf 123158188531856) (lf 6375989319) (lf 3244363) (lf 134700241125398)) (node (lf 95119165653132) (lf 122610245001371) (lf 139649520484396) (lf 138001997414448))) (node (node (node (lf 1155085) (lf 828744804740546580) (lf 1155085) (lf 1155085)) (lf 69823350956087) (lf 974899) (lf 7379562420672666271798)) (node (node (lf 2214764553) (lf 7969885242734605287460) (lf 2214764553) (lf 2214764553)) (lf 15369674949) (lf 17114587327) (lf 9150612001129799385178)) (node (lf 6778363941) (lf 14295916691) (lf 3391845) (lf 1130507970409906202)) (node (lf 3288719405) (lf 1144037465621479630) (lf 123157785346106) (lf 1130525565012131902))) (node (node (node (lf 1187857) (lf 891813891221798932) (lf 1187857) (lf 1187857)) (lf 140200551866543) (lf 2056403) (lf 8043645209526441345082)) (node (node (lf 1302559) (lf 972870983906361386) (lf 1302559) (lf 1302559)) (lf 48933166964745) (lf 3244303) (lf 16442064904)) (node (lf 12215238823) (lf 119311307415701) (lf 3252619) (lf 134702523777060)) (node (lf 20669939732) (lf 1859683) (lf 128656283091016) (lf 101165002031112))) (node (node (node (lf 5570256915) (lf 882806692369694746) (lf 5570256915) (lf 5570256915)) (lf 106115557171361) (lf 17114783927) (lf 8634103149472806371386)) (node (node (lf 12819095707) (lf 7969885260326791331908) (lf 12819095707) (lf 12819095707)) (lf 14698504387) (lf 3473717) (lf 138003608223752)) (node (lf 129205167022243) (lf 123709622493385) (lf 3359103) (lf 1130512369261789222)) (node (lf 9076626847213796245654) (lf 15369789637) (lf 123159932829786) (lf 101166075904008)))) (node (node (node (node (lf 2483134469) (lf 122058139484168) (lf 2483134469) (lf 2483134469)) (lf 9224227824150620029098) (lf 1126029114627145898) (lf 8265123224305089069100)) (node (node (lf 1252030385236402194) (lf 972865486348484640) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 55531042021443) (lf 1007709) (lf 8412724220483030745172)) (node (lf 11476967587) (lf 14966972615) (lf 3342673) (lf 1130512368188047382)) (node (lf 3288719403) (lf 1126020317460381850) (lf 116560447045686) (lf 134704670638128))) (node (node (node (lf 11611021453) (lf 7969714097152671875092) (lf 11611021453) (lf 11611021453)) (lf 96111964126363120197550110) (lf 811059) (lf 8412616117599299239990)) (node (node (lf 50031738740763) (lf 891803990382477350) (lf 50031738740763) (lf 50031738740763)) (lf 8412670170696942895236) (lf 3227907) (lf 137998104625160)) (node (lf 125905692565667) (lf 1744981) (lf 3408231) (lf 1103472079396962336)) (node (lf 450611) (lf 1144036915530023070) (lf 139650460008506) (lf 134703462613062))) (node (node (node (lf 2214731785) (lf 7969885233938512265236) (lf 2214731785) (lf 2214731785)) (lf 9371810785588751548590) (lf 1728691) (lf 8043681238323460374586)) (node (node (lf 6375612447) (lf 909834889216999492) (lf 6375612447) (lf 6375612447)) (lf 48933703852041) (lf 3195163) (lf 134702925594632)) (node (lf 3288637449) (lf 1098997070629994644) (lf 3449251) (lf 1130514568150859812)) (node (lf 34638307581975) (lf 15772459235) (lf 119860995244116) (lf 747680004065902600))) (node (node (node (lf 14161191059) (lf 6272631663363885400096) (lf 14161191059) (lf 14161191059)) (lf 106115490054304) (lf 206716307161176) (lf 9371846814931498893376)) (node (lf 14966841503) (lf 1053962173398212802) (lf 3473723) (lf 1130494775867523092)) (node (lf 1053944579064422562) (lf 1117015867454554312) (lf 3473791) (lf 1130522264866586662)) (node (lf 12886417590) (lf 196820501020742) (lf 139652607492186) (lf 999889283538255880))))) (node (node (node (node (node (lf 1161964990027153412) (lf 93461709930504) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1531963) (lf 16644866248) (lf 128658162139236)) (node (node (lf 14161240211) (lf 738678305187987488) (lf 14161240211) (lf 14161240211)) (lf 13356277955) (lf 1121531563521802424) (lf 116561655005256)) (node (lf 123708011454623) (lf 1605772) (lf 3522881) (lf 1103500665894404116)) (node (lf 26941055082509) (lf 1117015867454554312) (lf 116559775957036) (lf 1130512369530224682))) (node (node (node (lf 13221601413) (lf 972886377069330440) (lf 13221601413) (lf 13221601413)) (lf 12953559227) (lf 1925327) (lf 9150593961442522431532)) (node (node (lf 100066162565266) (lf 101166076002340) (lf 100066162565266) (lf 100066162565266)) (lf 117111478853827) (lf 16779215036) (lf 128657893703776)) (node (lf 15235080355) (lf 1513254010252492816) (lf 3359067) (lf 1103503964563554326)) (node (lf 4228243495) (lf 69825498701915) (lf 128655075131446) (lf 16845832272))) (node (node (node (lf 1302673) (lf 747678905225494548) (lf 1302673) (lf 1302673)) (lf 106115691372703) (lf 2007251) (lf 136351656640566)) (node (node (lf 120409073901723) (lf 909828290939273254) (lf 120409073901723) (lf 120409073901723)) (lf 13826056386) (lf 3383707) (lf 137999044263944)) (node (lf 125355399856260) (lf 12544200349672429731908) (lf 3457387) (lf 1130514567882424352)) (node (lf 12282388643) (lf 12986944728738600517712) (lf 128655746220096) (lf 134704670638160))) (node (node (node (lf 5436219409) (lf 828753600967917590) (lf 5436219409) (lf 5436219409)) (lf 1581121) (lf 8523817079) (lf 125356808634426)) (node (node (lf 6375596055) (lf 108863999836230) (lf 6375596055) (lf 6375596055)) (lf 118760746303684) (lf 3244331) (lf 138001997414408)) (node (lf 58827831894059) (lf 66526426865737) (lf 3219847) (lf 1130525563267301412)) (node (lf 100617327796375) (lf 1876069) (lf 139652204838996) (lf 738678302235164680)))) (node (node (node (node (lf 1335443) (lf 118753161773064) (lf 1335443) (lf 1335443)) (lf 105016045559963) (lf 13355992207901063921706) (lf 139653681234026)) (node (node (lf 10000416900) (lf 101165807566880) (lf 10000416900) (lf 10000416900)) (lf 13624729795) (lf 1007707) (lf 139651399532616)) (node (lf 123158188531870) (lf 6376005711) (lf 3227975) (lf 1103472078725873686)) (node (lf 103915460059277) (lf 104576584825608357357961290) (lf 125355869110316) (lf 16443179056))) (node (node (node (lf 73733) (lf 7969759128750899150860) (lf 73733) (lf 73733)) (lf 1564735) (lf 139653681889454) (lf 7379535399074901999670)) (node (node (lf 2214780937) (lf 891813892295540772) (lf 2214780937) (lf 2214780937)) (lf 14295834821) (lf 14093884496544902398014) (lf 8634085152666482901082)) (node (lf 1351717) (lf 5704933395) (lf 3490145) (lf 1130496975293464602)) (node (lf 12819226791) (lf 140202833862815) (lf 109963645616186) (lf 1130512370872401982))) (node (node (node (lf 1695903) (lf 972858889278455828) (lf 1695903) (lf 1695903)) (lf 105015911309487) (lf 2023635) (lf 9371972910223507357750)) (node (node (lf 119859250970779) (lf 891803991053746214) (lf 119859250970779) (lf 119859250970779)) (lf 40136939708425) (lf 3326221) (lf 134701314785288)) (node (lf 450599) (lf 119311307530437) (lf 3424627) (lf 1103475378200330276)) (node (lf 837769598262853778) (lf 15101313240) (lf 1638472) (lf 738671705165299720))) (node (node (node (lf 1812111379) (lf 999900282413105174) (lf 1812111379) (lf 1812111379)) (lf 106115691421881) (lf 974903) (lf 8634058113476532584506)) (node (node (lf 12819112095) (lf 118759604551760) (lf 12819112095) (lf 12819112095)) (lf 1486246156383641666) (lf 3375413) (lf 134704670638088)) (node (lf 102815948431523) (lf 6510288969) (lf 3441021) (lf 134702523793446)) (node (lf 7010591510958326464662) (lf 1603336999258325028) (lf 1917034) (lf 891800691847462920)))) (node (node (node (node (lf 872488965) (lf 111063023042568) (lf 872488965) (lf 872488965)) (lf 105015911276715) (lf 15772442827) (lf 9150539918246993887276)) (node (node (lf 116558232961156) (lf 999900283084193824) (lf 116558232961156) (lf 116558232961156)) (lf 15235375299) (lf 2056411) (lf 128657088397396)) (node (lf 1335331) (lf 13893198023) (lf 3178833) (lf 137998776008726)) (node (lf 103365704237196) (lf 1126021967331868874) (lf 102266795671606) (lf 138002265882672))) (node (node (node (lf 1206988890464952324) (lf 675621313334919188) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 69823350956079) (lf 1007699) (lf 8412580088802280210486)) (node (node (lf 5972959253) (lf 972867685371740196) (lf 5972959253) (lf 5972959253)) (lf 14295801989) (lf 1148555360443547838) (lf 9150639022727563657306)) (node (lf 827429) (lf 14698569923) (lf 3424613) (lf 1130512368456482842)) (node (lf 4362477613) (lf 1008928926708908190) (lf 125356808634426) (lf 1130512371275055172))) (node (node (node (lf 1140957193) (lf 101165002522644) (lf 1140957193) (lf 1140957193)) (lf 140200551866527) (lf 2056371) (lf 8265006138411358617658)) (node (node (lf 2214846491) (lf 104465953177648) (lf 2214846491) (lf 2214846491)) (lf 48933703852101) (lf 3293455) (lf 16844718088)) (node (lf 3288653861) (lf 1098997070630109380) (lf 3375481) (lf 1103486373316771876)) (node (lf 169328146415636) (lf 827491) (lf 136352864600136) (lf 81369229328392))) (node (node (node (lf 10134659219) (lf 891813891624452122) (lf 10134659219) (lf 10134659219)) (lf 106115624304824) (lf 2039929) (lf 9371972912422530613306)) (node (node (lf 14966579355) (lf 972885277557784644) (lf 14966579355) (lf 14966579355)) (lf 15772246211) (lf 3506485) (lf 1130494775330652172)) (node (lf 837765199746654370) (lf 136904298930389) (lf 3383707) (lf 1130514568285077542)) (node (lf 9076653869361651826838) (lf 15369789605) (lf 125358956118106) (lf 891802890870751240)))) (node (node (node (node (lf 4630618117) (lf 891820483057057800) (lf 4630618117) (lf 4630618117)) (lf 9224227824150620029082) (lf 7315742821) (lf 8412697176895033917484)) (node (node (lf 100066162565266) (lf 828753601907441700) (lf 100066162565266) (lf 100066162565266)) (lf 55531042054213) (lf 893021) (lf 9371972926716181774420)) (node (lf 12013838499) (lf 1695943) (lf 3391829) (lf 1130514567211335702)) (node (lf 3288719399) (lf 6510321755) (lf 1490998) (lf 138003608223792))) (node (node (node (lf 11610988677) (lf 6125057704176870785044) (lf 11610988677) (lf 11610988677)) (lf 106115691405495) (lf 679987) (lf 8633977046484216512566)) (node (node (lf 50031738707987) (lf 972868784883105830) (lf 50031738707987) (lf 50031738707987)) (lf 1468216364308684866) (lf 3252619) (lf 137998641561608)) (node (lf 125905692565637) (lf 48933972369429) (lf 3457383) (lf 1130494776672829472)) (node (lf 483379) (lf 1843297) (lf 116561118134336) (lf 1103500669249847366))) (node (node (node (lf 3288473609) (lf 972858889278717972) (lf 3288473609) (lf 3288473609)) (lf 9371810785588751548574) (lf 9224480056518695862450) (lf 9371846811632964010042)) (node (node (lf 2080595991) (lf 107764488208452) (lf 2080595991) (lf 2080595991)) (lf 119310502125765) (lf 3293467) (lf 138001460477960)) (node (lf 162730271342600) (lf 1777753) (lf 3473785) (lf 134701180911652)) (node (lf 11437512784544503578662) (lf 15369789603) (lf 123159530176596) (lf 101165136265224))) (node (node (node (lf 10403111059) (lf 738678303040503840) (lf 10403111059) (lf 10403111059)) (lf 1597507) (lf 25233924184) (lf 8412670166292385923136)) (node (lf 8191210140627843104918) (lf 13624713357) (lf 3522875) (lf 137998641790996)) (node (lf 1417261) (lf 123159866671304) (lf 100067101294636) (lf 1130525563401519142)) (node (lf 136352328261814) (lf 196820501020710) (lf 125359358771296) (lf 101166210138120))))))
set_option maxRecDepth 524288 in
private def p16634 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc1a4ddc38b05d6125c24a899106360bf413f89bb033606cc4bd87b2937712541c589910e5b0c6c39649918f6206cc0f187a485d70e2c104899105d606b44dd89bf893212540d6817d0026125c4dec31b05f926ee24984950f760c7c2174991841225c61c58497092a12644b3831b05fa004c13f897112f6142c3c5497b80c20b4c25f4971892a12640cd81a102fa1e024b3c49509321e244d881ad0ebb05f43bb811d02b21d724a5c9b10f151e46394838b0e3d1df624b84950f5e1ed4498838b0f610bae4c9838b0f1905ae1e28916800b06941048003000a030c175816a8ea7134402247418dfa06843c2465784120f1432b473f92f61f12396c493085d1c462b6854d8a9a110237fc017006d1bf60d2819d0f251bde027804d0183124c24a842e805f00bc0ad80c10f2114ae003804512e212ea274c52b09d10306017815902b603040cd81a30993125424c875312e61e02060c02f02b611dc25180c10e8202d405786ff0e2e027c264451180ee115e07d80a0818305640ad875301821e4c13982048183115c37f80ab0e2e258c39882050402099c0ed806f045e125424c80c1136e0474285c1ad02f9030607080c088af08bc22b844b040207e4280c0770479137e2aa850a8063050c0a3811d032d00be01787710062027c38880af13221cfa04fc077013d00c6017877108ee128c0188077047a132613c8204847b03b4050406d8a061442018c457089607e4100402f8ee200bc018803308ee1bf403680b9015602d43be87110e7e258c4b3872d0ee60384102820104ce076c3b6815d03421d3426489b90ed20824060c23d0182140429584de89931bdc4a584c90ef1252e24984990bb216bc4d0894b133913261718775061a13224dcc025031a04740a04917808a0ca448b84d080db01bc036872d12c61c424dbc78104121e4a4dac477040126ce0db826c9363125424c89aa935f147428184ce935b00a404749ab824606a40be49a98e5a056c39849a7811a178a4d2c47b134712842ac856d0ad513862a484e08987130c29149a188ce11ea2adc55d0ab5135e26b80448a3f15b428f499f837e07524cec1bf03a525b6075896492c703cc4b14969892e126403c80d08f0701a44b046f18de21e0c3b8815b0db50ee61dc86c68f0712640d98493133a09943788969092a07a4217815106120c84007896d12f2124c24c826104ce1e0c3d3819d00ce06e24cec1b309261254395499b80e213024ccc19d033e1da2397c78d0e5e039c04e4997850a001a378c6f10366078c4b7899703c21c4439f80af0da1265e0d98493092a1264395826483c7124c24c80f903c609924cac04712c11c36025842e8de306cc4b786f10012027c0ad898f0d921b0c014870b81521afa378c70d0de2027e07c809e8de306cc4b789850e16067c0ad86c90d8602c43788485040a099c276c493092a13b4217472b809e10ba386c00f0282263a385c1b312de125c249849901aa09940f180cf0e561c2c06b870c9327125c24a878912621e1a4c8c0ef12de09cc024810a931f055c0ad86cc931b03e40f180a49317125c24a86e912621b9a260c045098202724c4c289060d261e0278264930b018c02f86c89307074c4c0c94b08f51cae06c80df0e55132e2b384ca9223110425089110a9525ae1f6844112d614ca264c045007213442b284c892ff1354022497d8aaa143a4bdc9310f811cbe035807112da1cba276c3090371130626c855509a906e602284d703721304276497992ee1cec073870a92ef037c071872892eb019c02f86ec92b3128c24c8493008e01a44ac4973823a05f225fc30d01c6011426a84bf0a1e0afa4b8c56709a525be24c849301de09cc130496d81ea25524b5c5770a9525a624c8495029515e62bc85438ada150a04fc1e3013d258e24c849712c5052e0d5817a8287050c005814a92cf126424981e304e609724b2c499092e033a4b1c07f01a52586011804092bf12642498047009209924aec1af12b7046c0a8495984fa0982481c467095a240c23c4957850e0b0a2bac00d00260502263c46d095a15d426385698ad212824aac499092e034a482c31d0779097e233890484bb097c026825c92a7013c13044fb88ca0abc1ab44c5898a13ea4a8c125024e117a261c4c30ac1253e23284a6929b11a423c494b8ab213c62b684f0897312e428b8326929303f413080510775251e239846103f6121a257c48b095d25162ba857709dd153e2a784408a4f15dc29349438932087c11081cb02f1250649f845e89e71574279493f801e00441f2493d825606b40bc493b835205e249cc2b5060124de17c8300878f0f1c296c55b0aba14b249ac11d031605da499c245043d24c618b828f05f9088e24c8229044524be24c8222925b011c02583b69257124c494c22b094d249e025804f02190fce1f98925894214dc2ae856e8243047c090845e92470c5c160492186320bf248fc32100a5247603e833a822b03c41db409180ee0242087c115008e043a48dc46108e2121a48cc04d0221245e2b2851687731ba41c586f4876b0ee402783b4922b1284135856b0ada1412489c4a10a4e24462bb8568921f06b40bd490d88f60fb4485c5590a6b15b429a490988aa241e22384a6920b11ec25689038aae24062bb857491ff021c066447d88d611f247ec333066a005247dc43503a5) (q (ReplayFast.packedGroup 6 0x11426985670a260a1439683210f6a0e2c1764071808e012c1de400380e6128c13c89b100e2000a08bc31f0e5901ce03980df80021b1a039c0730187000436f40c180d2042a05ec0010dad01ce0398495035a12640be811d00021b5c000898f0da101ce249849500e60276026872a80e7000403986e88007000424b84990da61b5c36483b90412000a039c1a701c2000436886ed0da61b5c033830b0412046402284d30ace13940b4817f0306060435e86cd004a01cc03ac069008101ce104849709260bac1e88001092e12641dc86f50dda1b241e2866a805f165c11a85ac800b000436480650dd9000637b8965000a00bc37b8493093206bc13281e100021cca038c3210e5901be184872c800b000400280190e6901b618d872c800b0014396802f803200044d440058dee125c24c831f005e258c0698079000a1c740558702800b126402884970dee00bc069800f02a20012035c6fd0e821e02002c499092e1bdc01780d300f2258c002872301561c12002c309034e000419080050182045a017c00106420014060831f06121cc439c87370342045a00cc6f712c9001607280e90e52258c39d400181820002001c2690ca9000600083090e5a01aa000c001000a000c37b8493093206cc1328019033a00bc0ed877903d21c8c03880df098100be0ad800480330014001878b136200ba000c00300da001403589b10e820114269856709ca13744a587b30006006410480c3000201bc0b4817f0306060438286f90ec21cb4014804b008101b607087b280d70014001802f82b61de2002c79b0007000c18684b90e7d000e00186f70926126400281b304ca00bc39681e1013900be017806b0eed00be3ca831f0eed00160018019005e01b44d8872d0e820c8418d831f0f221eec3d780050f0d01b6001802f0dee125c249806b0e3e000c0178167000600bc00c84970912124c24a849903420114269856709ba01b4104866f0ce6030c03a807307b611b41fe87110a7901b6001802f017a01ae18f815b0ee900be00c84970912124c24a84990f261e540708931063e13443cb872d0f0226dc0d3866f0ce6011420584d308da159c1fe84dd0a7a030c2b6807500e61532001c003092612543b380030e5a1bdc24b84930e3e0b4c036806b005e08240b3c15b0ee500be00c849709321974202802f0ce101ae37e804509a6159c26e816300321bdc4db80c300d601c438b406d80da000c05ec493092a12ec3b4406d8f261e044df87b6800702f402886f70926126419080030f221d744bb400386360c8405e89b100a20b4c00c86f7092e124c24a849903c609940ed81e900da000c35081670cc9000e169804509aa155428784d9000501b63c48713050a1cbc26d806d057d078e16987a5063602f44d880190f0a1e043c481a10ef902f619080bd01c6078a05ec4c902c602f44cc81a30ed902f626486f70926014424c87ad04c2099c18d82d3008a13542aa850f0f4602f402284d30ace144c00c828505e213b40b2879e8f471e5c3a6c285057d132624c80510f5a12543d1817d023a1f04264819f02ba1d3238bc0a10e2d1f0624a805109321bdc249826104ce1e8c0bd817f09da1326028876d02b213223d6c31b0f5a1edc3b9815b0f251ede00c81a712ce1df602282850ef91eb616987a58dfa066a3d1c7810ed3056c3b4477d8efa134a38fc3bd0f21027618f87a280070afc0018285013a1c7a3cfc49709321992002c04509a6159c26e84e50a2600123c8c0e101c61ed2002c00505d91e3628b83288eff159c289473f892e1254187830b0e7d1df62b3851305d91dde24984950ecf06cc217475d83d209923a4c497092a0bf23a3c2d906491cb62498495036210ba00cc4b90031069e0d081a70ed913462498495097706b421744b9892e124c37b82eb86420ef208bc04509a2159428b82d3064d030602f80610f35006600c811706360bac06041178032045c175c1b103c71e7c0ad877e822f030400c87c50f920c7c3e082eb0f6a045c3c684b903c625da25cc2d300321f1403084b9033a1e7a25cc30b03350bae00c831f0f820b4c185806101c2045c3c681a50337011425c84d0822f125424c89b102fa1dfc08e81590ecd006600c81b1033601441c58497092a02f449882fd04fe0a2408b877902b61e6a08bc0e300c20c3c4bd80450f6e134416c84b8817b1e5c0ad87768033124c24a842f003202f41c580e30dee124c24c830906361ec44c887c304ca1e4403081db00e213040ce8796817b0e2c2498495085e125424c831b0f1226c43ae40198926125417580bd034a0e2c0718019092612543e18061061e0114269856709ca045c21742eb863610ba08bc04b022e0bac0b44117822e04640a8877685d705fc05fc3050082009c18040bd8716259c4df89711325006605e80bf09760bac39681b300321ed2396c72900321ed4057874912de1eb2175c2eb092e12543a3831b05fa09fc396819b03661ecc4bd877c8e5b125439687468de30604378474785d60e2c25d87910f6206cc057874712de1e9225dc0bf017a256400c87b50366078e0f187ac8033125424c82090f1a26c40d689bf02fa1dfc3e28117023a069c3b380190f92124c24a806106160114269842f0ace0c7c25d89970f81256617589bb0efa06cc37b81e30716125c24a899106360bf4029828912b2) (ReplayFast.packedGroup 6 0x12ec25b847506fa1f7a4e8c4bb138f11c425b409780f2025a1b0c36106c61a324c7c2f3138a272418389cd0d860bd424b82bd138e08ac4e784bb096e11c40d6847502fa003c04b82e50fbf07fc3ef898e939f03ac08849cd93920bd411480c902de0054183802d03312726179803d1391272e0b680c700a527260c78497138f271449ec93d094d27160d580f500a5104e246841f07b2104a4d1c48b08ce1b4a4cbc9a308fd24f622184b709751a8618f86a09277116c4cb47a3861624ea39fc41f0e7d1bfe03f87a280af015c37f4549844e15221c9c0f70725106620c893c93870a241ad49c18732117449749bf864206b402949bb88a208724dbc375079d26c60e281f0890f0ddc24349a9826a108c3964999801e00240a34997843e0894114893c932706c40aa411b8236054a4c8c6d708f1263e3e0881a8fbf1f043ef87c101621fb20a2c11d0289262e198839892770a0c17648a9824624ea407c80f02b622a24c4c0ed018125ee09981370b1d25de013804092e324a4085496f87420cb41a3496d856a0e0a4b5c939070513a60a083fa89af05a427484d692d3113c22e81f891530564454480788b20d6a0d1c19f0346201a4b3c55f08fd25963ea885505a6215a4acc2d311dd252e16e88e68de31bc4268434987420d22448c89305a6224249ac43503a924ce2ac84f10ee9057e27a84e102bd248e1ec841f07d9242e27881d892070b3c46f48bd88ce12aa455c559114f13c40e948a1826e267244bc837102909f6115827c906f0b4c16c88da906b056c456480f9142057445e47e182ae056440747d78eee074a3e4c08f0e151f1640d80b10fbd1f0e05487de8f831f0405780b510691f0641d80ab10c11eee3f080a90fad1ede24b84a68f6b02bc44b47b3815e02d441b47b1848a089c13c47af82b6056445347ad88b2117409647a58452087a3d1c0f301411e7e027804b02251e6e14b845e8f2f002c04742bb857600a41fd479582120f423c9c53d0f231504206478b8d8e0c12397c51d09dd1c5e113872e8a4b02342f044fb8932089c25343f186f213ea1a5c29f0a4a0d2c21d843f07e21ddc0ea45258a42149429c84f90e2d0fae1ec83ea8e3f11d412484b68adf1c7c2b7471d8e3a10323c4c39f074e0e3a3c3c7ff11860b3c4624785839e117a3c0c40506fd1de61ba83568eef14e427a4775837a07523b9c463094d1db61ec83ec86930cb41a444c5898a158a261c4c3069106a60d4812302a1131e2458421098d04ae094812b08bd135e0ce84d68ed30c4c284476180be0184455475d88da12b23a9c0ef00a51d1e18f82c48e8b04740bb4741921611ea39fc3d907e11cee0fe84868e7300a404a47378356014a39ac22b0e6700f40cb473181e601fc053472f847e071410e472d87ae0fb204cc3d712d5024e04c800901251cae157835c8e530cc427d472386620d5a38fc1ad12691c761f585370a891c5e0eb8713887a0fc2385c33106b11c16198835a8e07125425346fd86620ad41ad44138a7a150420946f9856a0fea111c17104451bd617c83968ddb119c23c46e98452129a373c42d00a51b8e10784a68dbf05c410e46db823a05e236bc55b0a891b4e4d184788a5314a42ad84788da30f6420946cd80d2014a364c00902811b1e4c482fc8d8703cc03f80ca87270e4c47f46bf81d6032a043c0cb019e021c1cb46bd81f20282184c3e306111a8600882c68cd70f9422f429385260a4422f466581f2014a32ec39f0a25090e12180528ae703f42b942bf85020afa32ac42700a515de14682bc863b0c7416345738366247a2b8c31d058915be1ee841c841b06fc106456d8026051a2b5c191094d13fe23084a6888313fc22045678366096a2b2c287058d15760128069032201022aac0f901490a36146828b08bd154e07185088aa303bc085454f80ee02820fbc2e3058907be0f7845103ed1536030874684bf122c12f454b8916240a2a4c499126510562468414882312342084413891a104a207c48d081d1036246840c871f123c1c744ab891612aa106c491041912b624584ac8a8f15742a745378aba14da298c56d0a95001e2aa80068a1315943a945078a12141a27fc50909fd13e628484f889d7142427544e38a12138a297c5310a5d148e29885228a8315242a3453f8a9214fa29cc5490a7112f62bb84bc8a3b15dc2a045038a061472286c5030a1912862b984a08a9715ac250453d8ae21282289c56f094111062a984408a1f154422044bd8a961102003c4bd000d087e24c821e896f124c25b435988ca0d621ccc4970731107624a841c8737125c1cd439d892e0e721cbc497072d0fee23183fa86bb11941ae435788ca0d5a1adc46506b5121e2308486844b126411242218932088210ec499043913b6000898a89cb0a3c49144dd80021bd226dc0010dd9136600086e889ab000437344d380021b8a268c0010da5132600086d08983000436644b980021b22205c0010d850ee600086be86130f8400a42f18456064a0f1c0ed0149069e07883bc82cf0f3402cc0f10775007602c8187003a00da001c00312da000c4b180010d861b244b4870a822f000436d4073826e2432001c00301bd01be07883ce8007000c0398045001626c418280690946011408d8193008101160d881508007000c3d8807300de1d1406b879300c626c403581170f5e))) (q (q (ReplayFast.packedGroup 6 0x75434b89ff0c8613cc2c3454587060f3a279c42105d20f6c206854509e617560998a0c8b0b0ba42c286150c2e107c1ec8a130ba71b5c20645cd827217320eac345131e17bc4ff82e90b1210842cf81bd07b611bc24681d4868312342c785a508420f6c23781bd03ab10342a2854109e6151c29e834103a91736234890c897b06f423784bc88231e443ba4345931e0ba41a285d308c6100c27d85cd0bce161c2f185bf084210042f285d50bbe0f3c1e8835f020210422eac2e908ce0db445545d3868a263c17485870bc616162f08413884204e42c244118842119c23c85590ac6150c283826d081a104421e818113a10fce3bb81d8868b0d1420183f3068a10044c7834508060ba420985d5093e0e8c2e986030c020d9c23388ab88f215643cac543138117563ca85d506ce0d8c2e9479589160ba430686d18b261084455853c8bab119c24586d30b1210842f744138b2a1814308860f074612342108a1087e7274c1e7434b86ce1a221a2c98f09320d141f9834b0826170c09c85d50c1a282c2e345d588460ba42c2c3d90da10d2e1e7835f05d227dc2c285910c1a108c09c89d90baa269c1a54585879e0d7c1e8841f07b2285c4ec87950b0a02344bd834a942f04042c981391246289c29d49f785d2181c2c784210a4a27dc4bd81d893ef13d4455c5411381170e24c85931416160a209c5c5143218221f9c345131e104c30386010c1e164430683a3091604e421183f3053e10142ea4413931e104c17485c3027202340ec8a2909e91c4e1ec841f0da11bee09c89fa8b87286c2c644138bfe163c1d1842112f6050c29286fa868b263c20985c3079e0d7c30785910c0e122c23381390846265c23c85590a6a13c40ec81d3068a1c4a2e1c5c30c0d11f64fb847c8b871804307859107460d8c2458423132d104e179898f1446104c1e7835f1442170a3cac1390da3287449145c387a21e542e244139446263c50b8a250826170c1d186050b1a168c2338139037a22ac23c45c3883e12344cb441385d2104c09c89fb0746170c04686d0945314e449144138b06163438b83a30825288e4c78a23079e0f441af8101145228861ec841f08fe156429a8a209453182c2c7846708f2158c513c5071365288e50b8a23144b0d8c2f54a23883e12344cb83a30c0a1634233813908f2156429a84f10e7e0d140ec4a17891a17fc305858f0746285a510c97b07d9287e1ec841f143b14cc28e840c94370e8c3c946fb83b213e425080930df51e5611384fb0f2a286a368c71702c619843684a1b8892041c0298241143524d620f8934943706b410e4a1988c213ea50bc4670842275250ac46f13491e463c884f49403089c5004a1388d211ea508c60508d22752507c139141b06f40e9479b852a1e6a505c22709fd27c61b186a489d3004c00684e893830f6c20649bb844e071411f821e89d30a5c14484e8931f1264114898f068e148437484470732086c4dd498f85ea2814114898f1382031c4f84a0988c624a24f8c9f1039626ec10e4a07852e0f92502c33901920e62501c1370e59280624c8245068d1526228854893ff094c4f9c475096d025e4fe809693770c6c4f9411f937612da04bc11f0452025c4ff80f5140127fe11489ff0439047e1148097023e280649789ff88921ba208fc229023e033404b8999032527f623186e893eb27c409e8192823f025c17982291382031c06482f513e2064c08f89f493f712341ec841f13f324941f649f7837a22aa4fac21d13e706cc39949f1802a00fc0cb4793891a0f6420f87928e671ccc02949e9808e27a24f7c99f03aa06f431849ed88ca1ba624c86e89387005404789c293d7063418349e9819a012c00882fc93cf08ac27f49e58a8a14dc1f549e386b6278603c808e93bf0abc4e5807906b5272e157808f06b5095e064816f1396005401e82b7060d05b60b6842b096e0bf412b828900a600f418349dd81120752209c16308251b4620f86d0939b00440068094842f0a5c17e4097842e025c4a2c50b002626f2294c46706c614a420a457b939a15ea256c9450959276e0f980f381e601fc06649d586c61b4a4e8c8ab08fd24f624589c4926b14c4289855909e624d423d478992261052333c4850fd919862a284f303b114b627781d2842f0c6c10b44fd9216156220ac32d0f11085e20a809705fa0a5c14a84fd08c612ec10b845109661e9210bc49908be085c25b45218932095c1a344fd85d2058c2f784130bd911060068146882b086c114849912790d1e25b820d8886129a0c5c52d08fd025e04b83990656113c4e8818b05d2263c0b184b7045e178c20984fd080212343308699037e083423483db0881062e04b85ef131e27441cc8459089e111c19582f5092e0ba40b184a7096e062c0c7822f035605f400589d50cce0fec14c82b1080210541a383610bd5105620a85208ccf104c27ec66709fa08324ecc37b079d275e15883fa93ab0f3c18382e5057a274e200838293a30e6422384970dd127261598306926724cc23e40979392025a4e6c55b134127264e689c8939f13cc0ea49c987a203ac065800f0a1527162988559134113f627e84158a820f6c20a498f85e612ea04bc9cd0fbe025c005800902fa013406547df8092011c0be800f0195025e04b89c9060e273436182f3092e27144c784630562129c11589cf13a2) (ReplayFast.packedGroup 6 0x1c36024870c8df71c7437d465b8392005231cc65b047618e2399c0f904c11c760ae81570ffd1c2e1d282428df722ec3d78808851b073c14646ed80560252371c235046618ca36bc4730da501ee03d807d08bd1b4e0e481f08af703bc13042438af622f2120c24104851a461b586908d2f0dac34b468d8d320da434646b98d720c121f9c13907e51b46024804704c510361ec840c89d70c6c029418989d6062235cc3190d8d1ace3bf85188d630dec1e946af865a1a621a1c34307d91ab6157830085530aa41ad469f8d3e0fb2316c423083e18b234fc53912cd1a264f286608cff046426bc19d09ad19861ec840e8c8704dc32141d1891a0742275c4eb0a75190e50687770ed9189e09c861f8fae1db21ffc14f07fd186619089c68c2f0c6c3cd82fc8a53126429446158106028a308c1e10439164e2c9839c8bf7003c009833a8bbb012c1dd45d38abe14fc1ff45cd88560eda135c1b704d50d860e5821c86970d2c1b083710d310d2e349834b0d51170e05081ee8b270c641dd45858396087a08ac321022915e61b986888397072c0e680148a9315242824547891e123435b4221848a250c0d682208a6f01441db4529843a106620c845e8a0b091425b443f865610fc28245138266074a282c9dd06b50506090814089570714129821e882b0714129821c882707a411243f393420d164868559087a229a1a1c4350fad095e27e847e812f025c2f7416d8c0e108c2c8411f86ee0f3a04bc097023e049e18d82fd0026004400682951385047e0b6809708ca0cc41cc811f08e212aa08fc09702da1194374840103aa025c0b683310732047c15b8a05024e12043e44127812e05b41988499140a0e6423284a7042610042f6820f0dd2031c23b82e908be281c09380a103f217cc2cf8343046a104c2e1411f8662047c4f1416d812e05b412b8344867f0e9c19f434587e605b41a284c7082913ce1d386a8898f180c1cf85fa8823119427d43f382da025c2328257068a107c1ec86e9082a0fcc1cf85cd0b150fce2e6858c84af119412b434582da025c23286e9068a17b21e0c5f7073e17fa12bc6e909e5095622d821c82db025c23284fb012e0cc41cc82f305ea131c0b68a0504ae095424682e90da10956198839905e60bd450282570b920cc415a835b01120ba41f983db093e09544ff84110b5109562c9849f0c221e5412a8505078226ca1f9c2b506620d6c1f9849f01120ba431381330cc22702263c16d012e0ba426382b506620d5c1af849f0f2a15644a644c782da1234263851284af08a412b89f48a27025c19882b506b602241ab835f0da6144c21a89ce898f10844c785888957126437184b687e70f443c1830682db025c198898f095614a424f86090b2604e41f982e906620e6406384c706620e640b6838487e70d5c385829901120fca294c98f095614a2263c3d9098d12ae255849f05d217b42a385590a6e0dc423f454787b2190a29bc537079e263c255809706620ba424f853706ae0a64385808907e604e430c453786be0f642e9847e87e70fcc39f44c787a2042c034830705321c72255c98f03aa12341a0c5130ab6284a0eac41f0842163a0b6c2af13be047e1ad8023060d025e04b85e303aa12ac1a281d5023e12ac0b6809703aa13cc1a3831b05fa0a5414b834105d2131c4e3822f091a1e4c33f8615084206dc48a44c78f261a7c33f86450c2a08d426344ab8a6e05b21a1c9c10af21d721a0c46109320714239845e823f047c18d82fd002210bc113804d048206b4066822082db0d0c0ea83410686025c0b68584868f151c2ee434383aa0d0c04b85e5068e0f6420f861705d20f3c1af84ab0c3d190e2a1840c8c3f025c2f34617812e075430b8346878f0f1c376461d838a089230bc5dd05d21e4c2a3c39f0bbd148620f874107d50d1e04b869484ab27042bc833e812f025c2f7411f83aa05b408f409783aa095404b816d09e5095604b81d504aa0d060b6834484ab025c4ff81d505d205b42fa8793068105b60ea849904521ba421583470a42110c12a816d0e65047e1138245023e0c6c21686d705f91056174879283a324941f5409783aa18740e881d50a8e105404b8344882b07540e882e90c2e183c24585470c0217e42c88607082a108c489461d89e6185e0ea81d10bf20e8404b456989f223ea2a3c3a107461aba0e8c1d503a20d1427982e90a8e25ec3894547891a17fc30585f70b1e0e8c32141d183a214de23086e883a307540e8834393fa0d120e8c1d503a20d0c27945298b261bec304434383a207541748343079e0d7c04b849f074217dc2fd83d90957119c4c8840c8687075404b83a10bf907460ea81d10f120d1219fc46d095507463c481d505d21acc19f83a1091a074435c841f0ad2149c20a860283a30cb41d0848d08ce14a42a3841f07b2185c28989a312220d0c29b81d08a8f189421089f113450cfe19f849f07461ac430e86ad08ce04e41ec890c867f17ec24684670c3e107c1ec86170a26268c19f85370a8e0d0c0e8c1d10e7d187e30f86ad08420d8c4d146b385d21acc3c9860a8beb0e841d185f48f1307543c48097074217d23c4c3a3012d1ace1d083a30d651b5e00981788c9b0d8c32646b9891a1ae431486b50c8710843c444f3863613ca30bc48d126913ce17e86c707a2003403a434589d226f20eac98f068a)) (q (ReplayFast.packedGroup 6 0xc1a4c3c475075612da2b5c56b060d180e26284590df117262e481030c0523d607b80ce8cbf19a432f46058c0a0d8c2f348f387b60ffa3e5c0b10f9509860d98260904f179c1b385d8847702342f3402f805e209c2e5823b0b31209e11982310b551d76480875c904306fc327c1370c3d18de31b864e80ff072403f481f85ea261a0a5c49902951ace22289de857f0c3415f461f883e187a313c4210c4d06ae05681aa8d1b08ac0cc46878d0e1a32344c41f0d1108861138220852700ec4e441ed86260f143d186b30a99079e00880a303ce07b41494677872a248216dc1ad08361b6a166c2db0cee0b5416882cd10410b6e413881f05b60b5c412481f91e60b7440f4827904e23d244bc89711cd277e226845b08a61dda0d7c1af02a9277617182c293b700c40cc49d988ea12ac0e2825313b523e601e86b8904f209c47c49d1845609da34dc36b0d351a1e1b9836b0d0d23de1aa88f6939f263c149494d86aa024a492c37701251e5e0f981f5035e0b8229ec88d10ce02bc3ff450d821e1cba1f6c13707d9070e24881c30e2100e600f82a10a1a00e21f6c53d094214e427c894d07d90f1e284845908650c26184841c875302342df436d8d260f9449f879686470db419183a9078d0c66234898285130c6414448f78056273415e488b804e15da2b3c567096d19f6118823b0cf921ee25d876704391fae11589248eef0a4c16146a9802606b40bb43ef826e0fbc0ec43e387c6142234cc6990d521fac0ac888a8d5305740ab87e88d3321fc3f3815b10f506260c483ec80ff26ec38b823f00fe06a40fc4655885219521f7c77707dd0a2614482fc8d270044006808e86cb0d941b583710d250d9635483650d3122a6435885701562062430c44f08ba07ca413c67705b2209a419c22701951f1637f81f28ca31f14328482981fa0eea411c1710839142617c841c83e3116c22681f081d30c3c07485088ea706cc3a9476981261cba170c95102a10a1e14382e081bb03743b44741882e1d023bec0e307161df23a0c39905f90bbe3d288a9044905ae06e816a857f0b2c15f428386160a0c177469d81021d020b5c30f02d5036e06d86838342142214ac31905290b8617082c28cef19dc41182d311ed19de16582cf10510c7e246831e8cb30dac1b8869c8c9f193c34182310ced18de419863704761962419c235046618c2328c8950fda02cc43046398c7219423e3c0b3017202ec419466f811a161a18fc48f092219ba163c31f008a004c16347998f321f1a193c3270a321dfc177470188c2081438049c3863e0b1a4dec9af064d1e4623082050db11a0604280ca8cd308d43c846498cd21924118868082930af400981489347002c00982bc90a302ac42841d784a618720afc15f03ad26461bc872a931f004c00881ce900f0ad44034643883e190a4c3c011066e23561ce88d5072d24d624f89348b0b005406485848f7f0f7c09e86f88f330b4c3df405f80c2017c3cc4981826e182a4b3c46b130228322b6c02d0ada0af2312c137026618924a6c43d03a5250e21189428f730dac2ed45e585b60b743dc4549807a06620e8c41f03a111be04685e487ff11bc1ff40eb81e203ac2a44945848a089c13b4295852a0e4417e476d83e207d407c876d0141250e09c834291671fe416a88b2926b04dc1a144c5856a0d5a0efc23b08d6077c26289a0898303dc26041df829e077a0a5c4a30326052a1f9c46708460fca492c4650f6d22f61d388bc80f301e403e83989233092c25b4613826e04cc30947c58f8a02ec057886c922b01ec047491380ee00ac0474911825605da47dc3890199236600c80de91ab03dc06540a581f602920f4c1e903ca09ea146c01300220a32286c50d099d22460a785a2814f1d340aa8083009a029a18bc317051e0b1a219c2f907390d161d5839886870d142198342868b0d1423d4149805a05222a0c3d90a72150444883ec915b08ac13c48ab805a1eba3a6c95102a50c46188874c90df09c425341dd9196077446c426d80ce09b23dac86f0f6a2072453c44309f52296157835a83bf070c0ef44c3898611e2448c661025e058c0c946df84521b7a403c80707f5103620f840c8cc3107c33045f589261dca1a3c5f5068d19ce20d894487d7107c1f5448b891619ca33cc48b0cf1218e0d989c6907b0ebc1e846e788561b9a418c2f3072d20be24984a68497093412580529057042413c480987560f423f1c4e506011f0e22d844d03e51f0607e82608e7f05440f7468580922462328c6510d0912b611984ad13391cbe3e087ed0f861f520b2c1650f121cbc20746798922123433c4673891e124433942ad855a0ccc1ad41138e7e044a260c0fd043d061626088d51062061445644c1898206040c3882e898320ac0c188a4829702f4001814b09810f2e1d183ca8faf13a417e47c981ea034a364c00f0d911ebe14480148e9306cc4c346f18de220f43ec80af10711bc60d587e3016a218a0d5c0a901561fca0bec1ab02f9052e24a814b0de11af63a480028d4707d435e81f089e713cc3514795835e0542328c67b0462194238ec3dd083a047438e479385ea0c02371c8910fd91abe35786a28c731b8c31c4791846618ba37dc6fb0fea1ebc44f457986e215e23c4c13313391db60fa87418106117a39fc049008e098238ec41d085205da32dc1c70cb5) (ReplayFast.packedGroup 6 0x15fc4bd89668cd3041c506449d86ea19a213ec9d104fa109c0848752825304a42854437893a10da14bc31b052d0f861f0882488671254488416b892a10ca032c06502d51e6e124897e887710ec4cb46a78dde1e740ae876286e30dc435346698e4619a232fc98f0f35016e0e2865f043d00de02d80368cc726cc30889d88923124424686628e13024c24689a70e11200602889528e73203c40087f680f701ec39c4a2b86420eea369c6d308ae07ba13bc24904ed288617283d2943f0b941e748d3820e234a506c1090ca9281e09989669367287c3d24611835218424b7c36712dd1fe63fc87fd078a1f9a096c12d08bd202e01e86e6825b04b447e4801901e20040ab880a8a3b1474491466b824219aa4b1c4930256142a37ec3710bd50ab637e82ac8adf0be42b7495988ea07cc22b84b68f7702942b347b38f661eea4a5c0ef096d085e183802300820c040258216923b1a5437349058e1a010217dc01505f60c22345c3730d15240e081858c91e723cc18043a18b0e0e842c54263843a098c10e80f5125d21a61d085e890a3069c1e9443b942a10ea354c3e10d522092118c8370461209617b841c8b27164c1cc44f389e61aaa132c85110d1036607e826481af035c06c80df12c6102a18ac315061e20923e7c7cf02ae1f4245fc011057922de1ef83fa906b241441a47fb8ff61ffa451c8cb0166219a41ac8e912b2206a3fdc8c505a623223f0c8a30fc220d43fd48a3917e281c45148b58ff622dc16988b491a7042437348cf915e0b4c458414987f20522401c8cf10060b4440048cf85aa0b7446748d1900a234416988d2912f0124026810c89a7136c26982cb09a920de44b883712062062482c90510320b4440a490585aa252a41bc8370596204a3dfc79503e9199e33387f2855b0ab4403464d8e820f42156c2b5055a0c1c01289f70f7e010402582fd127103061e9864d00de0302334c9b705ce01bc48245e18cd21782326c6b9079d19164a1857e8877193432241c38a3e070a1a6c43b069923e6210899691e70c5c17347b9855e23e2101c5ef0406167a3bac4030d0d080e10187b904060dcc1af87750806173a3bac46b08f6156427885ed0a420a641ae80890ee91e4e09e83fa8407080c2d3820308d611e42ac84f1141a1dd409781370112269c40386068b330aac3c9447f826e2832101c59911e6080c2bf847f0ac6141c2af84e1036e26cc0998161016a095a2d2c9b3016a0582101c8f3123a169447984770406100c2cd80330706206a48ec4770406288448e87bf056a0c1c0a981910df5288647985a5944216922ccc8f30b3128861ec841f0d3f04dc34f49d59242025a479c46b08f2157c29f88f2929f100c1c243eb8a6a0fac14c854306020ba4206491d822e253a47cc77906020a544db429185860a441ab425184a228823a0c3ab11f10a5e22c82968bff114451540cf81ea033a12ac22904a90a2e145891c85530ccc15440db87462752031c06301b50a5e14b87408b8b171408185fe945711745158344946b16741d085a094670d7c1e983648bf3123c24685f894630abc18342a7811e005415389f6945f03ec07c84b68737031c517839b08ba1302517c0c7073914b604b839a83ab12d4296416d83aa05b21b0c22706c128b6125876694570eac10c84b68a5303dc2944a29807a0c124bfc47512fe1c7a415c04d0db509be13784a68d2b11d412c882a86d70dac34a49158352256c0c946538922194a430c86105c10db61b689148bbb011c2ee4a2788ee0e12512c24f04a2014a511c86b015e2062445c305072e00ec4f847c5838a26c43e282ee8d1f0c0444583048cfb0dcc347467586421c7a334c3a10bed197e37f81f88ca7123433a436184820d8231ac22b0e05070e19681c28a83107c2a04231846218d4118867d0ca508c632f82310cd21902510c1c501f603dc17781f8943f03cc0fc4a1d8766271c07a898a8cc3124c29bc22b129d14ce11684a68a3b14cc28e866084b714dc12d4a018096013c08549f5837e189a415c3af096d045608a84b68a5b0ebc41586e680ff14b423a89bb0e3e01fc1d780cc8b9b17342824529872603340e685288a5b0eac50044bd810e0e6a1ebc13707ae06f425e852c91f30ebc21288f90dcd0fa61e783d30d7201a403a80bf001a24820e1c1c307d225ba219c4630866113c4fa443385f20f7420e81750866286c49b821505720aac2c24a1b8866032437a82f904360c242b98a1780760c1212ac17104aa208a4fac3dd094e24dc28482b902ea08444fa454587561512508c3770d3b0eac1e740cf8436033a261c69d01410a8614082a0812b0cf404a4437886210dc26146cf82ae1b3a505c7ed103a0f1440c4847840209ea3e9c8470fa6056442046b18d6208120eec1dd10d91bb61aa86ec8ba7284c1eb85d2940f05744024911883a06b44884a05814a15544e34649943e0faa069c64901a503761e280dc935f08a410e403786160c944d7803693fb0dd41ae49f791fa0d6a4fac49708be27c619c8337002901be03783d2923b0d4c48e47398e721bb41fd49e58636208a428c8511021278e1148171032d1926066822481bb0c2c03280dd0f19086607a82190d0100be017864893bf0914113821c92ff115c0fc42a5854a1e4a35dc19d12fd062621181b7026a0622316c62d0c52108435d49c987f2)))) (q (q (q (ReplayFast.packedGroup 6 0xe2c0678872833f03844648055064904f62a9813d0a7903fe46488cd061e038402a80ff10ce039c48b40ff91922334187805501fe154c09ec6ff10e504663ff80171176232418780e100aa012401b832502fe060c28b86fb1172154c074874510e6086c46040ff81c2232402a878c81c31fec164874681af060c44f80d585b622e2061c53d016a144442440bd8a7a02d404cc54f109101b62ba86c9067501ae2ed83a30bd5018e28384e30b4900161ce87ad13e10006000800507f227aa002c0010946114c1fd82b1055623640cc8499092a26ac26482ff007a000c26c84db017a0c2c033819f058615cc26a877d09b90006251819307f20c1c000803d07f205fc180806d05d2236426880bd09b613b44ba84c9061a046418d87530186082407084d6800301ac000803d02fe018c1fc830105d201b405e88d909a2030c26d800509da1324104830d0cfd018e1fc8063060101ae06b84b880c706cc275400187f2125c24a804f0002004400cc2fd060100061fc84a3027a01ac0008279048e0262000c3f900d6013c023804d09320c04174828f00c609fc000866511b2134405e80c309ba136c25c82690cad000600c827f0932035424980ff04ba076c00088d909a202f426e840b062a00140ce899a84ff125c24983b480c701342498499077e0f443e084ed017a030c26984db0972001418680630f1901ae13f80ef00060a3c035409988060262035c0f101de000c174806b09da236405e84dd09a6136c4ba84be85f7032417d434d8a460d32032c19d00c910ce4d5842d025219d438f850b121e07e407d811d115a1b34346438d8a4a001c23743138c72001c31b420b8362256a0efc4690ba5068e0d181df0fe20b443f941df85a60b5444e41a391321fbc16e889a82fb200c468417387120ed2079c7170836089c38b8173137608fc21380f3018e09e40b8c6cd060903ce113871702ea071421989bb047e03cc0b881f88297089c24a877281bf04dc0998628813300440098499092a124c24b80010132054c26480df0006136412e895f0e9205f43e480bd04ce068c0a5857502fe06cc2b987530cca13744bc8985062606e206fc497092a0034008801312621ebc269409983be125c2448493092a126400880130ad2054c264859b0b5e18f431f8641083e11b437b850b017a2554268815701be082c04c8713071a18ea2d7c01302a6053c264459b829e18ba2b4c4010bad077e24c85af0926166c0ef85d8894312842b489a482cb10840b2405b838a184402d45fb916a22cc16e82d10fed16ae11d882710b104fe460881102b6235a09ec13f027a00522d3c1fd08e608120e5c1cb044903e623880a501f2271a2d1c02d004e06622d0c817103a0e2c3f2459789820ef22c9c3750e5503e607c87ba8b17155c48088bc8a9b0c2c2a644e78bf60482245c0ef01e2271a0d5c6f10f8e122c0d580b70fb5122e3e387cb0f99121e00488be88d70b444064413838a1bfc209444b83922502184c44f06110a2e1a8828b05cd11061e786f9070510fe3668198886706a43ca821c88470f7c3c9441188e6121a207c2f911a90a7623183dd053910360a885fb05c10f8615582b90cb50ec6252839312a10d8e09b89fa868f1a8c4ae895b03e60134050434388e6118443081ee865f003c0e38958865b130c49f80a085531a4c154430988b211743b643038d9a065a176c1c50dbd0a7617c8432840f11d4103427d80a60c6c05f42638662164a120c47504a61f12106c2e905321922103c2531361070e1d8883082e3112c106416980261102017c22b0481001e0038203084a00ba09dc3a70bd100be1a18007040604ec2f9802f04bd04ee11481710dd210a42248262818b0be41208937060a009c01e818f078e0c2406286548263109410140db87ce036623b840680e70abc4db83750ef227f41e982950f060c0a003c46900e6001c232892b04fa03641ec848d0a420a6423d855909e210fc38881bd0b5501ce00384110385010e14c8688800f03641a383e101b6001c1ec841f0b3a11ac039400782fe081c1ec841f091a0d8c23581bd08f624342908559027604c414e85430e220cb41978007081a139c28a82ed008605a4207436387b2107c2d183630d3d036e1f080db01b10f861a3836101b209f42d583d908d6107c1f3898112190d861138499094e110c0ea8504868f036432188210b2d036e20f848d0c8a11ac0de86270b1a036c2c341c381b2190c2bf89f50b2d036613e842301b21194495860f01b2119431a842281b3108c06c85a7026e259a06cc42501b205c44f183e10e6a00fc213836081b303641158241091609f41a385ab08d6285413e847b0ab218142de85e70b56070c2fe424185f21edc2238397073a03dc514865481b310941158703089211143348429048222b406c83d08847108c13e84250b2a109413e813912ce16aa2a0c8d3101114d611589090ef109f64d0827d0a6a08ac2a0855e88ff08ac2a0427d84fa169c4d0855909e211fa29ac27d1342156429a83e712f6248c211c9430b21095617c882304aa116450d424182e21b7c4f2873504810fce2c5839f0b1909f61a1822b07e609f44d0855909e211fc2d089a10aae240445e85a287e71edc22386f486870f9c211897b068509f61f98477040209f21f9c3e707e6203a37ac70b0de9108e1f38423101f) (ReplayFast.packedGroup 6 0x7fc03e8026819f0264002814302d615d406180cf0cee025a067c099000a050c0b5852d0756031e1fc8307004a2412061c3f906010056512861c800b00140b5800508c613ec00a8401017f07fc01380bd829e264c00b4027840616a200ac00508c613ec04c8015004e032410384010409009e00280270572166424b846301320bcc04b8677052a02f400e84bb039502f60e2825308ea10640e54027800a166404c830107f622dc17980970cee009c024870d02f2075a013ca25127500560028497013206a400a8027017a27fc06440bd88c60e4c05e8049017d02f624b82e108ea0322013c0990c3a094c06440158352118c27480970cee0a540614005892e0054063800505ea025c33b8295017a009c06780c38c3a093c06140cf812e0a5405e874d08a206bc1124035826e04cc3154027804e001400a80c7012e0bd433b82f30c3a094c3868a24804f00540638005012e0bd433b80bd09f607f437d4005802a026424b80bf0092035c002899302a2049420a825308ea27cc1d88224800b026400a8497060a02fc03480d70f6220241808027006a001406a8393096212d406784a50426117c1ea86990b8217140c4890281af026400a80c7019103561cb87ad1115033e25384490439031e17c83c707c60bec0638a170ca9032638680be817b1294224892e802b02f4252801505f2025c14a809905e606b424b8179025612c425d40bd802a0be405e8497013213fc25380c9044212ac0ff897b0ea9032624b801505f202f42538449012e1304179821f0e1a1cda05ec395012d00561828099017e02f424b84a7042a0e741988339066e113c108806900760054180868f080a048c1728a2106ca1f8205ec305088e0e74064809908c202fc180804900d200ec05e8175019e005205ec46502f2004c15e82e512f61cf436580bb0ec5026611480bd01320e6c06a8199032600f44df40d5813208a424b84a7017a03540c6830481ab11241148197135e00f42b940cf854a101a061c1eb05c1026605e8229092e0e5417980c3094e08a422484c10f4a24bc39b803d0131030e05e82f505e60e54114800f001207342c284c1125e1cdc01e8199092e1dcc4cc40bd84aa025c24b8229120e0e5a055c36510b10266114819703320c1c0b788aa812b04bc28e4091820a09b41e5408f8046278203ec14f002d0196119825e80bb08ac12486750e3e11d42168425115a03c4219830280af1cc40528615073100e61d581b3096d00de421884d02ba1f5200ec321096a1d9a00bc0171191006e049808f00fa0d5a00bc0170036223401c8037003a042a01bc0370036223407688670ffe1fec45180ab1092024c1ba85ce803b00e400e801b111a041c3ff80570f0601d442480090156028443340578ee21dbc00b801b111a00e408389708073006c4468017021a03b443380ef021e00743ff80ab109227443c140378ffe00dc3f1801d0036223401c88490f06008c3ff8037002e015c0768989012214d408640578ffe0b8c45140398ffe006c44680ab10ce1a8411e4037803a006c44680170ede1dc401b88490172232c16f8956806f1e0c4b880ed129a228a00fc0770dd9007600e88c30ffe007c1728036803f007446187ff003e00de46588a30172244c424401f802e007446187ff003622343b787710df60fe447b88490156219c076810b1252050a00ec01d05b21ffa00ec7ff105a22ec00e84df0ffe22ec416801f003b133428a8057003a05fc0c1889f1172047416d81ad02f2231c2048282803f1ffc00f801b111a25f437d8037109200a401c805d118a140445182e30e8d01764248095054100e6424801100ee228c4ee82bf118900de00d888d017202ac4658867006e2314171823d00220b0a01bc28105460f9c4cc823c80371ffc08080b50a7a212403b8037119a006c05086ff009e21cc2b283171186231c1c581ed1191006e08080bb119602d4424853d00ee01744628093067a0d5446187870502023c01180391059005e3ff80171196011c45180b90131005e05e882d0036231400b87ff00ca1bec44688c9061a038402a89bd0096012445d83cd00ae05fc0c188b9021e1d144a2816680cb01943ff40bd802e01a401bc88d01861ffa00dc01705c615c200bc8c90096233400b83c31196006c0fb88c48037233400d88c7008e012402588c9078a2234366882d117600dc0bf818701ad00de0238049009623241e2888d0d9a20b43ff830f01c201544de8056803723241e2888d1176011c024804b0d9a20b43ff830f01c20a1400d8057099a25f4188401b9192038402a804902fe061c0c1889f11721b6c2048326802f232446680e1003620b43ff88bb002e02f44638119036a00da05ec7ff1176232418780e100aa0c9428c86fb0996015c0bf818301a9019608080470179006e06788c5119a03fc463828500d2223445d87ff11922334070801b00ca230a00dc01b0a9a146c28c80dd02ba137c3bf819d05461474141406580d2223445d88c901c204f403288b8827b009c37d818d07f2051207fc8c9061e038402a832900d2232418780550a2e076c09e40cf919a03fc06788c7033e20b40edc8bb033a22e401e82db0df5067e46688c9061e076c2678503033d076e07f87ff117606d402b40cf91920c3c0cf85190efe22ec46481a1033a230445c80cf050e230a067c7a30712)) (q (ReplayFast.packedGroup 6 0x11d421289ff04a21b9c002892c82d7009c0b3840306f9059e15a802702ce1c8c2018401070900a6014814082cf109421587d712710506249814082cb0004504415f94261564298893d091e17f20abc4a1086210e44c1407b88c601ea0a4c321096a20a207fc0ff0b9105162b983d081ff03fc4a185c4827f1b8c24281a2827b121441b4135885619343a08425021a122c4318052824b121404f40c986ee027a03fc1d9093e13d429c8a02808317f421285fd008204942e784050d6e1ad420f8a030a7613e4064807f098e0d8a03fc465026e267433886e90c46283c03f40c9826e1adc20f8a030a7613e44ce86710a8e04d435783d700ff192c03f80c8826b107c03583ec825703ac3d84123848a089c11080b10a09010602085d080b7016c02e40418246100c09585f7000e11d4124842d084a04d4115805d122a010209ac94307e60d8c310412b8b9e009c212804980921ee404941238256049409a866d08d204dc0914135837e17dc09b8318825711dc21280c90405049620185d0824711ec2ac84f1133a16ca08ec24903f611c425b832f008a1b4a055c3810155046e4198443105d046603e8646821b00f43c5410b80720d9206bc093021e172406b405b804e052c11f81c5044e22b4493805b10f5042612686e6820b17ec0be815702b21f84235873881af11bc41d40c182a2256c45b40bd800e196205bc525026a19ba056c0f1123d027e202809e814702342ce409f8b9e251c01980c10b3e053c04480bd128e027c056815302aa003c009805101461af40d5827509fd02b640280b7015a1fa40f187dc8183173c01989470b3e053c0de815f025e04dc09985ed0b120304301809281831f641dc83690a6e176a05ec0c1128e02f2060c9470b3d006e01384068033006400d85ed080615e200dc0190036041200cc01906e6173c1b8801b8f72035a00cc6fd083e035c060801b06be24f40e8829906ae0ccc00c849d0cf90066215801881af030400d86910d2e123c06b836b083e0fb206bc4770ee903061af810901820d7c23b83650d0e00e434d80d706d60ac447940d7891a006c06b40c186be0302084c69701830dcc39485ce803724d4060835f0212006c2f6410990d2176a082c0270d15030637e8039093e03042f685f308ce26842ac85430bde148414c830102030ba44e040c1804e1bf2037c99f0b690126024806f09620f42037c04908e211d410084430b26124c2538993002e12c450f83070aba0e343ea815910850126082849300de11242c980390dce012420680c10e82050c08581008183041421586e700720302037c105007201bc21586e7021203061e88425018104262528039092604241e9842505ca185c180410b880a11bc2928469021228cc23c84250ab20fac4d341098e8200e41e68107884a0fa2037c493094e10ac08280390dce109403783d1018301a43c5406f820a101403786e70b2600e435c82e501820c02082c3af129620f2060c42b007201240238069084a0f4417e84b503aa004c0088701040a05442e1838c80df00e41e9806f0dce042421280c082031f4c3e7815d02b620fa07fc9030b0503864ce85b480370ad400d82ac819f0aa415a80cf0601037609b81d907de0d3427b40d7883e271204ec469013902c629488f4805b00b40a4409f84e606bc3f48805016e02c43e8809f0fb9035646787f4817f118c495403990120eac05f89ff0d2a11d421585ff130e00e436680d50a82037436186bf001e035a06ec3ab13fe1a5425e85ff130e11d42a08497068a0a5c22383390986081406b86a3068e048c0ca853281af08143df40d5817e1a741bd8a1108c211d424b8027123a17fc0348307090a15dc24386a30016011205fc541075602fc238848b000a159a05fc541084a02fa02dc22b04ee11d4124805b00b9033e00289d480370d5c00d8459057503261028240818f27fc3d882028133113c22e8335068d01060e289b2804f026402083d107a6009c32688090802100c4b584e91241025e1d08a071469009e200809907a2010423180c7004e1edc253845300020fec14480c8804f010404c80c7004e033c386840312c2201c04b40278082031c38684a3080602641e983d10ae2118c49486e9064210bc2b981b112da0fec013820503e1009e0ff8026819f100c18382b50132025a063c9c9019e01040c880c6819f010423180cf094d0266020846301320fe4183855d094e17d4067c001018d030e1ed81648133100404c409d88da1aaa04cc4630132041c084809d0186274413e81b10df5030e08b886e813b0104231827304ea1edc3b9845300060fec17f831b0d8d026604e8069060e026404e80690856100c02083f50f161be42a2409d8132100c08583af01de12dc226844081330104386809d021501062018041084a10043348099056a0fe406183cf074a033c102809308de00da067c243040a024c2d540c38132100c15a89d281330104231870307ba0fec2ae830680830f7402086f90806100404bc38307a5010621283d108c61c0c1fc8937060e064401280710081009e12e8231027d005615a82af080d001604c8497000a050c3b9816b002a025c2968397041e113c25b80c8802b001404c81430186033c24b80050132050c23184fb02d615d41798677052a0fdc2008027038a117c23a85dd077620ac00a40278236) (ReplayFast.packedGroup 6 0xf3417382ff056600c406c405980be0c8407183a508861124252846100b228ac13c80fb03f207fc05f409b894a09e4057407180be0c8422484a5013601c41da81a705d6165c07d806701c6118c2218449094a11840a282790d6207e405e409b80be0c840718463084a026c17e40d380be03dc069839505d610944f486e681a7034c07289b90609034e222805f083a007407b80d301cb038c06c40d3894a112410e8463088e266446a80d281c7031c03382c900be0e94252820b132606a40c980e30d961d7c3a8875b0ec21d3c3aa830d033a07940f0870f0eae03940cd40e388c6118423280df0032090c01a40c788c6270c163809b82d20362033c09b018e173c03382d505ba1ef204dc0c70b9e019c14385e480cf031c2e786eb05a20b5c37282870dc1017e033809b01d6118402f879d0f521c9410081e502b61dea02fc06700be039c164809b08c211941c083bf07a2038c38c87150e421c9c102830f04e60ca438d8517034203a2071c463047a003c4cc804501b1019e07382c9013603ac23084650daa1bac37986c10dde019c18783810dfe1b641df86c5131a0ca407186dd0d06145a073c0eb018f11842328747018e173c230846507061e6204dc0eb01ce082c04d84610be1026e23185ed0136119400c81010a9617ca080c443089208bc0fc800681cf1184231840701d6129406c81a9058e064c35382e502021b2c3af87650ea21d3c3ad875900be039c18786bb12fa0afa080c46312f5019e02f80670da903ae1af83cf08c211941b240d981b203ac365815b0e9503ae0ae86ce81b31b543a881590ed5031e1c186ee815f118410287430f2202d4057854f0e0102fe2318449094a11843d087ab09820c4a057c7190db202bc3a140bd86261e8202ac7fd111202bc432401980aa02f40358019026e016a00cc055017a0f9c212801914261564278806b008214c420f816d026e22840e985b90376094c00282290cc502f621285ed012f0064000802480b7126c0ab4055804e015401c8a130ab210940b6805b0bf214c202dc3a11286178202ac055085a10ac21286950072043402940198032080a020c04108ea015600c8130808311c42f8401980820594212801900aa02fc18f804100b601b4012809702a6265a036c6f9100e0ad410b405b884a0104364805b135a0ab202dc0bf008202f4231805500b60fdc036405b80b6010205fc425008202f42318055024501b6364849309ce01b43c240bd8082009c212842d08a202f4113822113be05e4007811b01d6130406340bd8082059c0358055063e054c1a0407d83160f22024c321096d01062128049017e015425480d905920104247807d142601742ac84f102560e7c0b6853080fb012421680bf08ee001c23480bd0cc208040aa810100fa184a05ec00708ee02f41c684790ab213c44f7412b8c4a0382080c01908f21564278816a8093012406c40bf80aa0d8409588a70b99015e249865f05f9015623b805702020ecc02a842509621b9c203833108ca124c452829306d901560ba84a50202015c00283b3084a05bc40f803904ce12c43738149121e015418e8019017e11dc2498093070202a4196884b1072213c42d885f10ba0694072830d0372060412b4175820200141d9842502de006405f803908ee20bc049838101521c1a0b7c22b0dce10b439a89730a9105ae4ce847d0c6104062128005020224ac223844303860e6425b824b0fbe1cd2080c71f000a001c02b803902da006423484790ab2150c329816b072e0404303416b866201ac21d4153803211a423c855909e2042c094c5b908421602085c1bf0a26162205fc48d0922269c21b4057817e00e423b8381017e015c097803908c611dc249892b094e042c27d856f0e12095c054c06b0cde23e44d3405782a60ae42498463094e24ac094844f004a015c03a8271096e0e441824057817e124c23184770216024c0a982b100720e1c02b816b04de02ac44a80a910d904a623b8463017e124c253810b02a600e4158838707ea04a42598475057213ec049892b02d609d403a889702de061433780aa82df05dc0bd800f081d05ae23b8846825302fc01c847702a60ac41c382b908c613ec40f8493021624ac22f829d0cb604a40b58219073a0bfc0c2857f0cde24ca0b5c0bf007211dc0a982b1070e0ae423184fb103e196c495829d0252042c25b83b30d020e7417f820101260614337803682a7118c05f84770216124c253803907f611340b5816f096e054c02d80a482a7054c02d89b482a70fec1ef809308ee1f0c0a981dd014602aa0b7c493049209c413785550ca105ae01c8380817f02fc0b3413b8bd604ec2f94001800205ac1fc84630ad505ae2018401004e05ac1fd845902de0e14262416f82d6108c2018401004e0e141a580450fc105ae201840102ca009c1c289570b9e081441a414f8dce09641d989f28283053c2d44135933a16f2060c0390269016e02d80248053123c32e4025880205ac2498463004a00a4364842d12b61e6c0b785328053009c216816708060d2c012802908ea124c23181410492024c06083f5098607cc2fa82750355030606087e0828305bc24984630a65009623a817507f2118c22e8141004a0c1a014c47502ce10b4249846304b227cc1d980f101f610340fc896902ea00a40d5417588b60f841fd416f804e))) (q (q (ReplayFast.packedGroup 6 0x156056831b000608bc2158165000e11fc01183d90afa123404e80ab0152143c25780c100a9000e001807c815b102451688ad01b606b425d80ad0082246206dc165081228b417881690d7a01f204ac1630129001e003860880ab001c02a40d7800e0502067c00701ad031600380de8157001c35740a9800e13ca04bc00708dd024600384c68117001c3194089800e16ea037c0070c3501b600385f080c3001c2d4405b800e183201bc007004a18b201ac3310bd100a624c81c500e5001e00380968033125403e40078002006401480370266001c2928034806f0064003858e8053018400cc589026600642128a130ab213c4013802901c207644ce855712021aa420182c30b9e0f7423b8037026a0df42c581070bd206a417c871d020900de04480370b7900a60138019084a16240998a130ab213c40ec8089005211dc00284030bd2173c02d82b5129e0d7202dc1331426156427881d3086a10f42af853f09c2147c02d85cb0bce06dc4b78161059e0ff202dca130b1617aa014c14b0031008617283008033006401080c501550086010809702ca006404b82ad00da022409780348033008404b8a130ab213c4062806b003204cc02d81d902ca100c2e783730151006604b802102ca284c2ac84f1018a01ac2c8848d0032042c0144019812e006401081651426155c48080c5000a033c2f44029825214c2010c019012e00a401080011426156427881290f1203f2010c029018a025c00c806f0002127c50985630a0e158429785571202156428f84f1080600142e785e906ce25bc1a480210536022c06784210a26171c3078601038202441358323046e08e429540cf8b2a0cfc2c6406f812e000401480cf0b0e10842f140298032284c2ac802902be14c400286788053025c0628a130ab213c42ad806b055a033c044806f005202ac2f440c5804e025a055c09700460cc451384c4812f001c2f64065885600e401f878b101608b200cc0970032018623b810c806f0ad4382858b0bd100be38285e8800f036c0118a130ab203d408d8037000e00bc2f481190032284c2ab8901047622f405540078032001c07a8065075208ec12f822f04660bb403040ab811a177a032c09308ee08140554037823612540118093003203d41f3847700b201f410280c5006e00641d4823b00ca018208dc023142615641f5811a8243045c03a411b934e046609b890a818b125403a80c503220c1c213840705ca214450f410d8046101a083c509117a17a2072c45501c904061cb85e881ff262c2f440fd8b0601942ca40fb845a00fa07ac9430b1103ae077843e81a30dec04f40c1893201f205ec8e311ba0e2c43a402d880202f4242802d06f6173c1bb80c10ae2050c04980d5016e2592016c0bd06f611c44318377018200e424980eb090a00b406886fa81e704f42e740eb817a0dec2e78747027902f60608039020d015e16682e70b9d00260058009001a02f40e7833b00e5007600e805681d300741b640e7803a273a072c01d0611038e00e844a81b3007419640d3803a0b82068c01d0819032e00e8962818f007433540bf803a1dda058c01d016102be00e84c2814f00740f3409b803a0a3204cc01d014d023e00e857680fb00744944079803a048203ac01d094d01ce00e845e80c302342d84023880a100c01180af004608044c9811880ab06fc33d403f803a20ba01ac4fd1425008e00e82af004628c4154809b11e60dd41bc803f0602000401a88fd13ee0a9c0a3808f00ee0154102810f022e1e5c23a806105e600141318079009a1cfa030c3b502761ed202ac01d0fd613ec33982f0806b008c51882af11e60dd41bc803f001e272c22a8537003a11540008205021e0264184814d01b217140ef85c880470abc20180350e0a28c449b8073092e023c011899504c5008e00e802308ea0db201ac035024e1ab201ac01d055e01841ae82e301a60d6c22c8335089e0cac1af8a3101ca038c2c980f306020bdc04d82e9092a17a41648403084a1c0c0a180cb01a20ed4063812b00aa002c022830904ea00d44bd87f9027602d44224055803a050c03a812d006a07a43d9897b078a0152030c01d14620abc18082f700460c5c1738375082e026c24a828b08be11d41da8783132a272c05f86c9080625ec09d8054806b018406f80350c4a0e9c03e40e5855e0c0417b899101ce0fc2071c01d01a60abc24a80e301ca164c1ad82050612104c28640e5855e0c0417b80e501cf270c14540e5803a28c43c182af06020bdc04d84950ef2105c22f80e513ae03fc2d380d881cb100c0a140e3892a038a030c87d110a221c44487e7110621c443f819d0502018425f40e3803a14ca06cc8810fda057444740d3855e106c18040cb898e24d41e040c78bd213bc27c85270ac60e3c50984f28137117432d802306b501e619889490136262c03c80ca817f153c050833506b502f6005800d07c902be00385ec813720a407a839880e320dc2e7406786de173a02fc29f0b9d016600e86e880630b5c2e7401d81a6017c223801d073a00c425a80fd05d500c60188461094a09e40718791040a1e3c0ad80168063111c069801d073a017c19080f1034e10b40b8401d81c611842328071003a00e41b283810dde1dec0ad879c803b01c402f803105f20072018c067018e038c038805f08c6129402c83ad0136) (ReplayFast.packedGroup 6 0x22440108a0a802b0074012805f002a1a4c1aa82c300e1005600a80230e5d0096029801506fe007200ac025003a00fc04980150ed20994037807a804b007401f809300d6005401287d5008e005400e803f004a024c03580350011009611d80a3046a006a00ec053001200740168287007a23a200ec02500620074409402591c2009440d402d806e00b440d407583ea07bc0e280748037006c1d4406d8cce01b203ec01b100101ee00d855080f310440364077868601b203ac01b0af501ce08f806c80df006c368406b86f601b2034c48300d90196240806c80c311cc036405f86f201b202ec01b0b7d016e242806c807f0ddc036403380361702011c01b021d007e036801b0392003c239815103ea1ccc36b400980da0024454803f124a006c00f810f1125002600d806d003e224c07688190dfe140405081e310ae020c05c88ef00120ddc087400980da11cc3d381c900e6007c449805306fe0f34004802309ca00cc1fa8486803f014c40c80bb016a288c4778857003e01dc038845709ca1bfc2a78023009e03fc4e682c0805f00bc036405592ae0a42017c0210ccd002e00d8a0101e2002a00dc06d013e1214036802f013e015400d878080ab00bc04980530faa215c01a8047850e214c01288568087017c06e40358faa00b442a402f80da027c242806d013e00bc1bc80c912ae010c054897705fe011c50c80010bba021c02080348087010c036802f045610042d189da808701b4017809f06f2255c2008018805f01b402a802f013e12141bc80c9000205cc03884e5058a0b0c027801111f6010a02ac06d013e0de434982c301e5014e202806c809310040364035806a0402021c023017a00942d040418046168401688eb10ee0e2c47240398072204c01688da807300e40128814807f21ac47780b3103100f600e88148067237c40c803311cd009e3ae84ee804700f4476401b8036008c01f807d0036009c04b80b70286049445887f50e8e00b4457403f8036025c04f8485022d008e06880968037008c064801a807b23c41c58878807700d41ac40398596173a01bc2d10b9d00ce16785ce805b0b4c2e7402585b2173a010c0330b9d007616e85ce80170e241de4009873217a2003c39d0bd1001617c85e88007125c2f44001800e000c0028009080a1d1c0048401080a000400584850033173c0a1803e801700242388007003a1cea004c009000e00740d7802080130154004801d000e002c23884850e75002e00e800703fd002621280410016001c00184931276006451780f1005a0094004807b0e5d00b600081670012009620287470076246a004c001002a016c04880088033012400c400b803a000400a849301ee109401284b1001610040b380ce804b009407b84930962002a012c01d000e10040ff401d800e000c2128001044209141138005008202c4282400780020094003801d023a101a00ec49300ea001c0008025045a101c4ff81c504a6001c2128001004a10b423a84930e8e0074242820705de0e4c06940078002009420280c5000e109402d8475092601d428e8163005a08b412989ff0c3a0944002800a805b10942028001004a001c062849300ea00dc396853b09f2089c01640098012001a016c99d011100762e7814312f617ea000c4250002016400140018bde00740168001000e053c01e8307041a0c12016c015003a17bc048800106c6001a00ec0590bde101400a80010e8e007401684050b9e005402e810f0b5a040c09f402d837e193c2f6401d8b6a06fc32786a4803300541db400b819a23fc042802c801303144fd4003800611c40058493080200742128009080a173c3a38019092600e201dc5cf080212140258836803b0074005800308e2005401d81150916096c2b3403b8006007421284710802124c01d891b132603e439783510df605a44cc80c700f2073a01dc1fd003b000c2388405140a002c249803b0086109400e805304e213fa029c09f090a1004180804b91ee1cba021c09f090a11c400a811504f500ee02581090c3100e604d82bc805b24fc039400b800611c401d809f090a00e400584010286124c01685cf007f25ec06a403b801603ea01cc4050005002e00184050006124c4f38471001610942158401002a10b401c80530ace00f41828307032a0a544cc8079115500e624989e7143a07f41bf891a805b039c1614019827a0b32005c425000611c40658331121e142c0058337080200fc0c78405057a0c1a001c9930032000c010c1ff01ae005a00cc42500b601bc1ed80190186022a00cc5d509ea14fc1ff4015803200b40378015084a00b402d8027000e00840de8626804300b40304015805a009c0038139092600e4212804300b611d421686950856014c3c5803b0c3e1c4c0dd82e90602008400a808e803300b432687410032015602084b680870f3c3a083e8803300040038055003203bc0018113000603bc02a8019084a016c088879f096a01a4032819502c6010c1834065825e1c4c17484bd0f15015600c80ef000608a434281110f3e01a407589e3025e016c000800707b2107c24689f913da01aa00cc00301de0164130842500c9000e0018165080d000e001801900b5000e0b280070456000c39a80950a91000e056804f06360c8404e800307a20152001c0ad0636000c13980a98456048204ec0050979)) (q (ReplayFast.packedGroup 4 0x16001800f0b0d000e02980050002001c001800b0075001e00480070bd5002603380090066040c0174009877e008a001c05500060032003c03f07a5001602d8008800700ac4f08049001201a41a9802b0022000c003800501d10046000800b8046002c039400f82fe01240a18033001e024c0db897b1081003e00d8049036e05fc29280b71352018c29d400d8012016c02b400980020074004806b001a0044038400d801200740358117058a0b0c359800d014e003a008c009002a0074035804900f215b400886fa801b0054004801d00d6045c03082c5001a02fa008c04913460112007c01500c2003c014804f00fa02bc0f7400f81ca0052006c1c5002a014403e80768013014c00a801d06fe018408b800d0012003c00981c705861a8c038834f01a5003608b8015002e0f9c030804d00a2225c162800d08520362006c01d07ce012c0384009822e002400a806102a200340fa8077038a01f401082c50071003600a8151001a039400e837f022e005c1f380610dfe0094008808101c6007c16182230031009637f80a108ae013c07f82c500e21ebc020400d803a0dfc00682c3056e01c2010c01d002e0f9c47b801500c201d439740178092014c019801d06be1a940108103004601b200ac053002a007408b80a500ca026400b81e307a2) (ReplayFast.packedGroup 2 0x66000c0248001000e0014292860b00b216dc1198027133d001e00280490b1e000c00740058006002402e800708da04dc2568005000601642d8400580120012003c0090002001a004c08d0012014c0214009826e01fa003c0030bcd)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16634 : (runProg 6 (evenMask 217) (s16634,get4 s16634 0) p16634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4085 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h14 h28 h30 h43 h64 h68 h76 h78 h84 h88 h90 h102 h104 h107 h110 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4085 u14 14) u43 43) u78 78) u107 107)
  have u67 := (R (R (R (R Z4086 u14 14) u43 43) u78 78) u107 107)
  have u5 := (R (R (R (R Z4087 u14 14) u43 43) u78 78) u107 107)
  have u69 := (R (R (R (R Z4088 u14 14) u43 43) u78 78) u107 107)
  have u12 := (R (R (R (R (R Z4742 u14 14) u43 43) u76 76) u78 78) u107 107)
  have u20 := (R (R (R (R (R Z4912 u14 14) u43 43) u78 78) u84 84) u107 107)
  have u26 := (R (R (R (R (R Z4943 u14 14) u43 43) u78 78) u90 90) u107 107)
  have u51 := (R (R (R (R (R Z5024 u14 14) u43 43) u78 78) u107 107) u115 115)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2928 u88 88) u104 104) u118 118) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2930 u88 88) u104 104) u118 118) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s16634 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6811 u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u120 (R u116 Z2703 116) 120),(R (R Z5038 u14 14) u78 78)⟩,⟨⟨(R u65 Z427 65),(R Z7401 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u1 Z1663 1),(R u116 Z3105 116),(R (R Z5624 u43 43) u107 107)⟩,⟨Z758,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z3611,(R Z6130 u28 28)⟩,⟨Z1077,(R (R Z2291 u76 76) u107 107),(R (R Z4923 u14 14) u78 78),(R Z6452 u88 88)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6858 u68 68) u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1497,(R u62 Z2781 62),Z5288⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7494,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R Z1734 u38 38),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5792 u43 43) u107 107)⟩,⟨(R u65 Z847 65),(R u119 (R u71 Z2023 71) 119),Z3712,(R Z6214 u104 104)⟩,⟨(R u7 Z1137 7),(R u62 Z2354 62),(R (R Z4958 u14 14) u78 78),(R Z6534 u28 28)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z7084 u88 88),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1581,(R (R u57 Z2948 57) u58 58),Z5453⟩,⟨⟨(R (R Z620 u5 5) u14 14),(R Z7588 u28 28),(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,(R (R Z1813 u67 67) u107 107),Z3326,(R Z5962 u68 68)⟩,⟨(R (R Z911 u84 84) u90 90),Z2143,Z3801,(R Z6308 u88 88)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2458,(R (R (R (R Z4982 u14 14) u43 43) u78 78) u107 107),Z6644⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z7192 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1603,(R u126 (R u121 Z2992 121) 126),(R (R Z5542 u43 43) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z7744 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u116 Z1847 116),Z3512,(R Z5998 u68 68)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z2253,Z3863,(R Z6384 u104 104)⟩,⟨Z1372,(R u121 Z2550 121),(R (R Z5015 u14 14) u78 78),(R (R Z6759 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6829 u28 28) u68 68) u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1461,Z2719,(R (R Z5045 u14 14) u78 78)⟩,⟨⟨Z440,Z7408,Z440,Z440⟩,(R u65 Z1692 65),Z3124,(R (R Z5673 u43 43) u107 107)⟩,⟨Z804,Z1977,Z3620,Z6155⟩,⟨(R Z1102 u30 30),Z2295,(R (R (R (R Z4928 u14 14) u43 43) u78 78) u107 107),Z6472⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6874 u68 68) u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u126 Z1535 126),(R u120 (R u119 Z2855 119) 120),Z5301⟩,⟨⟨(R u12 Z547 12),(R Z7515 u88 88),(R u12 Z547 12),(R u12 Z547 12)⟩,(R u102 Z1743 102),Z3211,(R (R Z5800 u43 43) u107 107)⟩,⟨(R u65 Z854 65),(R Z2055 u56 56),Z3737,Z6224⟩,⟨(R u71 Z1167 71),Z2409,(R (R Z4964 u14 14) u78 78),(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7097 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1586,(R u121 Z2953 121),(R (R Z5480 u43 43) u107 107)⟩,⟨⟨Z644,(R (R Z7592 u28 28) u104 104),Z644,Z644⟩,Z1818,Z3372,(R Z5972 u68 68)⟩,⟨(R Z915 u90 90),(R Z2159 u58 58),Z3830,Z6340⟩,⟨(R u121 Z1277 121),(R Z2477 u64 64),(R (R Z4989 u14 14) u78 78),(R Z6680 u104 104)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7248 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1614,(R u57 (R u51 Z3020 51) 57),(R (R Z5558 u43 43) u107 107)⟩,⟨⟨(R u7 Z725 7),(R Z7750 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1871,Z3524,(R Z6008 u68 68)⟩,⟨(R Z1044 u5 5),(R u12 Z2257 12),Z3873,Z6404⟩,⟨Z1384,Z2566,(R (R (R (R Z5021 u14 14) u43 43) u78 78) u107 107),(R Z6780 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6839 u28 28) u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1478,(R Z2743 u55 55),(R (R Z5056 u14 14) u78 78)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z7446 u28 28),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,(R u65 Z1700 65),(R u62 (R u57 Z3131 57) 62),(R (R Z5753 u43 43) u107 107)⟩,⟨(R Z808 u78 78),(R u7 Z1990 7),Z3651,Z6184⟩,⟨Z1119,Z2332,(R (R Z4933 u14 14) u78 78),(R (R Z6496 u28 28) u88 88)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z6988 u88 88),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,Z1554,(R u57 Z2938 57),Z5425⟩,⟨⟨(R u12 Z553 12),(R (R Z7526 u28 28) u104 104),(R u12 Z553 12),(R u12 Z553 12)⟩,(R u102 Z1750 102),(R u119 Z3254 119),Z5821⟩,⟨(R u26 Z873 26),(R u121 Z2115 121),Z3763,(R Z6252 u88 88)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z2441,(R (R Z4969 u14 14) u78 78),Z6580⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7128 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1591,(R u121 Z2957 121),Z5508⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z7614,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,Z1823,Z3382,(R Z5980 u68 68)⟩,⟨(R (R (R Z966 u67 67) u84 84) u115 115),Z2166,Z3839,(R Z6358 u88 88)⟩,⟨(R u26 Z1296 26),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z4994 u14 14) u78 78),(R Z6735 u68 68)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z7293,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1635,(R u121 Z3045 121),Z5564⟩,⟨⟨(R u71 Z740 71),(R (R Z7760 u28 28) u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1897 u5 5),Z3564,(R Z6016 u68 68)⟩,⟨Z1058,(R u12 Z2261 12),Z3877,(R Z6412 u28 28)⟩,⟨Z1389,(R Z2585 u58 58),(R (R (R (R Z5027 u14 14) u43 43) u78 78) u107 107),(R (R Z6788 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1485,(R u119 Z2758 119),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z7469 u104 104),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,Z1712,(R u126 (R u121 Z3157 121) 126),(R (R Z5759 u43 43) u107 107)⟩,⟨(R u1 Z823 1),(R u71 Z2018 71),Z3690,(R Z6194 u28 28)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z2344 u110 110),(R (R Z4953 u14 14) u78 78),(R (R Z6514 u88 88) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z7049,(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,Z1563,(R u57 Z2944 57),Z5441⟩,⟨⟨(R u12 Z561 12),(R Z7568 u28 28),(R u12 Z561 12),(R u12 Z561 12)⟩,(R u102 Z1757 102),Z3318,Z5841⟩,⟨(R u26 Z882 26),(R u121 Z2128 121),Z3780,(R Z6276 u104 104)⟩,⟨(R Z1206 u56 56),(R Z2450 u107 107),(R (R Z4975 u14 14) u78 78),(R Z6610 u104 104)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7133 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1598,(R u121 Z2961 121),Z5515⟩,⟨⟨(R u7 Z710 7),(R Z7737 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1831,Z3425,(R (R Z5990 u28 28) u68 68)⟩,⟨(R u20 Z973 20),(R Z2185 u110 110),Z3859,Z6370⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u57 Z2512 57),(R (R Z5001 u14 14) u78 78),(R Z6744 u68 68)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z7357 u28 28) u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1656 u88 88) u128 128),(R (R (R Z3092 u52 52) u58 58) u64 64),Z5583⟩,⟨⟨(R u71 Z748 71),(R Z7823 u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u102 Z1905 102),Z3570,(R Z6084 u104 104)⟩,⟨(R Z1072 u69 69),Z2282,Z3882,(R Z6432 u104 104)⟩,⟨Z1393,(R u116 Z2602 116),(R (R Z5032 u14 14) u78 78),(R (R Z6801 u68 68) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6813 u68 68) u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1445 u76 76) u84 84),(R u120 (R u116 Z2704 116) 120),(R (R Z5040 u14 14) u78 78)⟩,⟨⟨(R u65 Z428 65),Z7403,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u1 Z1666 1),(R u116 Z3106 116),Z5642⟩,⟨(R u12 Z777 12),(R (R (R u102 Z1973 102) u104 104) u118 118),Z3613,Z6144⟩,⟨Z1079,(R (R Z2292 u76 76) u107 107),(R (R Z4924 u14 14) u78 78),(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6859 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1498,(R u62 Z2790 62),Z5290⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z7497,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,(R Z1735 u38 38),(R u126 Z3199 126),(R (R Z5794 u43 43) u107 107)⟩,⟨(R u65 Z849 65),Z2035,Z3713,(R Z6216 u104 104)⟩,⟨(R u7 Z1141 7),(R u62 Z2360 62),(R (R Z4959 u14 14) u78 78),(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7085 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1582,(R u121 Z2949 121),(R (R Z5464 u43 43) u107 107)⟩,⟨⟨(R Z625 u5 5),(R Z7589 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1815 u67 67) u107 107) u115 115),Z3337,(R Z5964 u68 68)⟩,⟨(R (R Z912 u84 84) u90 90),Z2151,Z3803,(R Z6310 u28 28)⟩,⟨(R u57 Z1248 57),Z2459,(R (R Z4984 u14 14) u78 78),(R Z6656 u104 104)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7198,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1604,(R u126 (R u121 Z2996 121) 126),Z5547⟩,⟨⟨(R u7 Z720 7),(R Z7745 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u116 Z1852 116),Z3515,(R Z6000 u68 68)⟩,⟨Z1023,Z2254,Z3864,Z6386⟩,⟨Z1373,(R u121 Z2551 121),(R (R Z5017 u14 14) u78 78),(R Z6760 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6832 u68 68) u88 88),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1464,Z2738,(R (R Z5046 u14 14) u78 78)⟩,⟨⟨(R u26 Z450 26),(R Z7412 u88 88),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u65 Z1694 65),(R u62 (R u57 Z3125 57) 62),(R (R Z5674 u43 43) u107 107)⟩,⟨(R (R Z805 u76 76) u78 78),(R u7 Z1981 7),Z3635,Z6172⟩,⟨Z1107,Z2310,(R (R Z4929 u14 14) u78 78),(R Z6476 u104 104)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6955,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u126 Z1541 126),(R u120 (R u119 Z2859 119) 120),Z5302⟩,⟨⟨(R u12 Z548 12),(R (R Z7517 u88 88) u104 104),(R u12 Z548 12),(R u12 Z548 12)⟩,(R u102 Z1744 102),(R (R Z3232 u55 55) u64 64),(R (R Z5816 u43 43) u107 107)⟩,⟨(R u65 Z856 65),Z2083,Z3756,Z6236⟩,⟨(R u71 Z1169 71),Z2430,(R (R Z4965 u14 14) u78 78),(R Z6558 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7114,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1588,(R u121 Z2954 121),Z5486⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z7593 u28 28),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1819,Z3373,(R Z5974 u68 68)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2160 u58 58),Z3833,Z6350⟩,⟨(R u121 Z1279 121),(R Z2480 u64 64),(R (R Z4990 u14 14) u78 78),(R Z6731 u68 68)⟩⟩,⟨⟨⟨Z387,(R (R Z7252 u28 28) u104 104),Z387,Z387⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3022 57),Z5559⟩,⟨⟨(R u71 Z733 71),(R Z7751 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1888,Z3534,(R (R Z6010 u68 68) u104 104)⟩,⟨(R Z1049 u5 5),(R u12 Z2258 12),Z3874,(R Z6406 u88 88)⟩,⟨Z1385,(R (R Z2581 u52 52) u58 58),(R (R (R (R Z5022 u14 14) u43 43) u78 78) u107 107),(R (R Z6782 u68 68) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6840 u28 28) u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1479,Z2744,Z5216⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z7448 u28 28) u104 104),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,(R u65 Z1701 65),(R u126 (R u121 Z3151 121) 126),(R (R Z5754 u43 43) u107 107)⟩,⟨(R Z809 u76 76),(R u7 Z1992 7),Z3663,Z6188⟩,⟨(R (R Z1124 u88 88) u118 118),Z2334,(R (R Z4935 u14 14) u78 78),(R Z6500 u88 88)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z7038,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,Z1557,(R u57 Z2939 57),Z5429⟩,⟨⟨(R u12 Z555 12),(R Z7547 u104 104),(R u12 Z555 12),(R u12 Z555 12)⟩,(R u102 Z1751 102),(R u119 Z3255 119),Z5822⟩,⟨(R u26 (R u20 Z875 20) 26),(R u121 Z2117 121),Z3775,(R Z6256 u28 28)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z2443,(R (R Z4971 u14 14) u78 78),(R Z6584 u104 104)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7129 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1592,(R u121 Z2958 121),Z5509⟩,⟨⟨(R Z651 u69 69),(R Z7623 u104 104),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1825,Z3384,(R Z5984 u68 68)⟩,⟨(R (R (R Z967 u67 67) u84 84) u115 115),Z2171,Z3841,(R Z6360 u88 88)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z4995 u14 14) u78 78),(R (R Z6737 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u1 Z404 1),(R Z7322 u28 28),(R u1 Z404 1),(R u1 Z404 1)⟩,Z1638,(R u121 Z3048 121),Z5565⟩,⟨⟨(R u71 Z742 71),(R Z7798 u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u102 Z1899 102),Z3566,(R Z6018 u68 68)⟩,⟨Z1064,(R u12 Z2262 12),Z3879,Z6416⟩,⟨Z1390,(R (R Z2586 u52 52) u58 58),(R (R (R (R Z5028 u14 14) u43 43) u78 78) u107 107),(R Z6789 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6844 u28 28) u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1487,(R u119 Z2761 119),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨Z493,Z7470,Z493,Z493⟩,Z1714,(R u62 Z3181 62),(R (R Z5760 u43 43) u107 107)⟩,⟨(R u65 Z840 65),(R u119 (R u71 Z2019 71) 119),Z3691,Z6198⟩,⟨Z1129,(R Z2345 u110 110),(R (R Z4954 u14 14) u78 78),(R (R Z6516 u88 88) u104 104)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z7072 u28 28),(R u102 Z286 102),(R u102 Z286 102)⟩,Z1566,(R u57 Z2945 57),Z5446⟩,⟨⟨(R u12 Z564 12),(R (R Z7578 u28 28) u88 88),(R u12 Z564 12),(R u12 Z564 12)⟩,Z1758,Z3319,Z5858⟩,⟨(R u26 Z884 26),(R Z2131 u107 107),Z3783,Z6284⟩,⟨Z1235,(R Z2452 u107 107),(R (R Z4977 u14 14) u78 78),Z6632⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7141,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1600,(R u121 Z2962 121),Z5519⟩,⟨⟨(R u7 Z713 7),(R Z7741 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1833,Z3430,(R (R Z5992 u28 28) u68 68)⟩,⟨(R u20 Z976 20),(R Z2187 u110 110),Z3860,Z6374⟩,⟨Z1341,(R u57 (R u51 Z2518 51) 57),(R (R (R (R Z5012 u14 14) u43 43) u78 78) u107 107),(R Z6749 u68 68)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z7398,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1657 u88 88) u128 128),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5586⟩,⟨(R u71 Z749 71),Z1914,Z3579,Z6115⟩,⟨(R Z1073 u69 69),Z2285,Z3883,Z6434⟩,⟨Z1427,(R Z2611 u118 118),(R (R Z5034 u14 14) u78 78),(R Z6802 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z6814 u68 68),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u120 (R u116 Z2709 116) 120),(R (R Z5041 u14 14) u78 78)⟩,⟨⟨(R u65 Z430 65),Z7404,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u1 Z1672 1),(R u116 Z3117 116),Z5652⟩,⟨Z778,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z3615,(R Z6152 u104 104)⟩,⟨Z1082,(R (R Z2293 u76 76) u107 107),(R (R Z4925 u14 14) u78 78),Z6460⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6864 u68 68) u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1499,(R u120 (R u119 Z2853 119) 120),Z5292⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z7508,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,(R u102 Z1739 102),(R u126 Z3206 126),(R (R Z5796 u43 43) u107 107)⟩,⟨(R u65 Z851 65),(R Z2052 u38 38),Z3715,Z6218⟩,⟨(R u7 Z1143 7),Z2401,(R (R Z4960 u14 14) u78 78),(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7092,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1583,(R u121 Z2951 121),Z5467⟩,⟨⟨Z638,(R Z7590 u28 28),Z638,Z638⟩,(R (R (R Z1816 u67 67) u107 107) u115 115),Z3339,(R Z5966 u68 68)⟩,⟨(R Z913 u84 84),Z2154,Z3805,Z6316⟩,⟨(R u121 Z1274 121),Z2463,(R (R Z4985 u14 14) u78 78),Z6664⟩⟩,⟨⟨⟨(R u7 Z343 7),Z7212,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1605,(R u126 (R u121 Z2997 121) 126),(R (R Z5551 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z7748 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u116 Z1858 116),Z3519,(R Z6002 u68 68)⟩,⟨Z1032,(R u12 Z2255 12),Z3866,Z6390⟩,⟨Z1375,(R Z2556 u115 115),(R (R Z5019 u14 14) u78 78),(R (R Z6769 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6834 u68 68) u88 88) u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1469 u30 30),(R Z2740 u55 55),(R (R Z5052 u14 14) u78 78)⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z7413 u28 28),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,(R u65 Z1695 65),(R u62 (R u57 Z3129 57) 62),(R (R Z5678 u43 43) u107 107)⟩,⟨(R (R Z806 u76 76) u78 78),(R u7 Z1984 7),Z3641,Z6176⟩,⟨Z1108,Z2313,(R (R Z4930 u14 14) u78 78),Z6484⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6961 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1547 u78 78) u90 90),(R u120 (R u119 Z2860 119) 120),Z5308⟩,⟨⟨(R u12 Z550 12),(R Z7518 u88 88),(R u12 Z550 12),(R u12 Z550 12)⟩,Z1746,(R (R Z3233 u55 55) u64 64),Z5817⟩,⟨Z859,(R u57 Z2089 57),Z3760,Z6244⟩,⟨(R u119 (R u71 Z1171 71) 119),Z2431,(R (R Z4966 u14 14) u78 78),(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7118 u28 28) u88 88),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1589,(R u121 Z2955 121),Z5488⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z7594 u28 28),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1820,Z3375,(R Z5976 u68 68)⟩,⟨Z917,(R Z2161 u58 58),Z3835,Z6352⟩,⟨(R u121 Z1280 121),Z2487,(R (R Z4992 u14 14) u78 78),(R Z6733 u68 68)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z7253 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 (R u51 Z3029 51) 57),Z5560⟩,⟨⟨(R u71 Z736 71),(R (R Z7754 u28 28) u104 104),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1893 u5 5) u38 38),Z3550,(R (R Z6012 u68 68) u104 104)⟩,⟨Z1051,Z2259,Z3875,(R Z6408 u88 88)⟩,⟨Z1387,(R (R Z2582 u52 52) u58 58),(R (R (R (R Z5023 u14 14) u43 43) u78 78) u107 107),(R (R Z6783 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z6841 u28 28) u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1481,(R Z2745 u55 55),Z5271⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7449 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u65 Z1703 65),(R u126 (R u121 Z3155 121) 126),(R (R Z5755 u43 43) u107 107)⟩,⟨(R (R Z810 u76 76) u78 78),(R u7 Z1995 7),Z3665,(R Z6190 u88 88)⟩,⟨(R (R Z1125 u88 88) u118 118),Z2336,(R (R Z4936 u14 14) u78 78),(R Z6508 u88 88)⟩⟩,⟨⟨⟨Z247,(R Z7043 u28 28),Z247,Z247⟩,Z1560,(R u57 Z2941 57),Z5431⟩,⟨⟨(R u12 Z557 12),Z7548,(R u12 Z557 12),(R u12 Z557 12)⟩,(R u102 Z1755 102),(R u119 Z3257 119),Z5826⟩,⟨(R u20 Z877 20),(R u121 Z2119 121),Z3776,Z6260⟩,⟨(R u20 Z1183 20),(R Z2448 u107 107),(R (R Z4972 u14 14) u78 78),Z6592⟩⟩,⟨⟨⟨Z334,(R Z7130 u28 28),Z334,Z334⟩,Z1594,(R u121 Z2959 121),Z5513⟩,⟨⟨Z705,(R Z7639 u88 88),Z705,Z705⟩,Z1827,Z3385,(R (R Z5986 u68 68) u88 88)⟩,⟨(R (R (R Z968 u67 67) u84 84) u115 115),Z2177,Z3854,(R Z6362 u28 28)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2507,(R (R Z4998 u14 14) u78 78),(R (R Z6738 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z405 1),(R Z7354 u28 28),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1644,(R u121 Z3057 121),Z5573⟩,⟨⟨(R u71 Z745 71),Z7799,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u102 Z1902 102),Z3568,(R Z6020 u68 68)⟩,⟨Z1067,Z2279,Z3880,Z6424⟩,⟨Z1391,(R u116 Z2589 116),(R (R Z5029 u14 14) u78 78),(R (R Z6796 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6845 u28 28) u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1495,(R Z2770 u118 118),Z5285⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z7479 u104 104),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,Z1720,(R u62 Z3182 62),Z5768⟩,⟨(R u65 Z843 65),(R u71 Z2021 71),Z3696,Z6208⟩,⟨(R u7 Z1132 7),(R Z2346 u110 110),(R (R Z4956 u14 14) u78 78),(R Z6518 u88 88)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z7078,(R u102 Z289 102),(R u102 Z289 102)⟩,Z1574,(R u57 Z2946 57),Z5448⟩,⟨⟨Z615,(R Z7581 u88 88),Z615,Z615⟩,Z1762,Z3321,(R Z5956 u68 68)⟩,⟨Z897,Z2136,Z3786,Z6294⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z2453 u107 107),(R (R Z4978 u14 14) u78 78),(R Z6634 u104 104)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z7154,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1601,(R u121 Z2963 121),Z5524⟩,⟨⟨(R u7 Z714 7),(R Z7742 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1836,Z3443,(R Z5994 u68 68)⟩,⟨(R u20 Z982 20),(R Z2188 u110 110),Z3861,Z6380⟩,⟨Z1358,(R u121 Z2538 121),(R (R Z5013 u14 14) u78 78),(R Z6751 u68 68)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z7399,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1658 u88 88) u128 128),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5597⟩,⟨(R u71 Z751 71),(R Z1923 u69 69),Z3594,Z6120⟩,⟨(R Z1075 u69 69),(R Z2289 u107 107),Z3884,Z6436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R u51 Z2634 51) u52 52) u55 55),(R (R Z5035 u14 14) u78 78),(R Z6803 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z6818 u68 68) u88 88),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1447,(R u116 (R (R Z2716 u84 84) u115 115) 116),(R (R Z5043 u14 14) u78 78)⟩,⟨⟨(R u65 Z431 65),(R Z7406 u104 104),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1689 65),(R Z3120 u128 128),(R (R Z5663 u43 43) u107 107)⟩,⟨Z794,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z3619,Z6154⟩,⟨Z1088,(R Z2294 u76 76),(R (R Z4927 u14 14) u78 78),Z6468⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6865 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u126 Z1530 126),(R u120 (R u119 Z2854 119) 120),Z5296⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z7512 u28 28) u88 88),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1740,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R Z5798 u43 43) u107 107)⟩,⟨(R u65 Z853 65),(R (R Z2053 u38 38) u56 56),Z3733,Z6222⟩,⟨(R u7 Z1146 7),Z2404,(R (R Z4962 u14 14) u78 78),(R (R Z6552 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7096 u88 88),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1585,(R u121 Z2952 121),(R (R Z5479 u43 43) u107 107)⟩,⟨⟨Z641,(R Z7591 u28 28),Z641,Z641⟩,(R (R (R Z1817 u67 67) u107 107) u115 115),Z3341,(R Z5968 u68 68)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2157 u58 58),Z3806,Z6328⟩,⟨(R u121 Z1276 121),(R Z2475 u64 64),(R (R Z4987 u14 14) u78 78),(R Z6674 u104 104)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7217 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1606,(R u57 Z3019 57),(R (R Z5553 u43 43) u107 107)⟩,⟨⟨(R u7 Z723 7),(R (R Z7749 u28 28) u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1866 u68 68) u104 104),Z3521,(R Z6004 u68 68)⟩,⟨Z1038,Z2256,Z3868,Z6392⟩,⟨Z1381,Z2560,(R (R Z5020 u14 14) u78 78),(R Z6779 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6835 u68 68) u88 88),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1476,(R Z2741 u55 55),(R (R Z5053 u14 14) u78 78)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z7434 u28 28) u88 88),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,(R u65 Z1698 65),(R u62 (R u57 Z3130 57) 62),(R (R Z5679 u43 43) u107 107)⟩,⟨(R (R Z807 u76 76) u78 78),(R u7 Z1986 7),Z3645,Z6178⟩,⟨Z1110,Z2316,(R (R Z4931 u14 14) u78 78),(R (R Z6494 u28 28) u88 88)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z6978,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,Z1553,(R u119 (R Z2877 u115 115) 119),Z5419⟩,⟨⟨(R u12 Z551 12),(R Z7524 u28 28),(R u12 Z551 12),(R u12 Z551 12)⟩,(R u102 Z1749 102),(R Z3234 u64 64),Z5819⟩,⟨Z864,(R u57 Z2093 57),Z3762,Z6248⟩,⟨(R u71 Z1172 71),Z2437,(R (R Z4967 u14 14) u78 78),Z6576⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7124 u88 88),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1590,(R u121 Z2956 121),Z5498⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z7613 u104 104),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1822,Z3380,(R Z5978 u68 68)⟩,⟨(R u51 (R u20 Z926 20) 51),Z2164,Z3837,Z6354⟩,⟨(R Z1282 u90 90),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R (R Z4993 u14 14) u43 43) u78 78) u107 107),(R Z6734 u68 68)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7254 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1633,(R u57 (R u51 Z3033 51) 57),Z5562⟩,⟨⟨(R u71 Z739 71),(R (R Z7759 u28 28) u104 104),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1894 u5 5) u38 38),Z3563,(R Z6014 u68 68)⟩,⟨Z1054,(R u12 Z2260 12),Z3876,(R Z6410 u28 28)⟩,⟨Z1388,(R (R Z2584 u52 52) u58 58),(R (R (R (R Z5025 u14 14) u43 43) u78 78) u107 107),(R Z6786 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6842 u28 28) u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1484,(R u119 Z2757 119),Z5275⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z7450 u28 28),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,(R u65 Z1704 65),(R u126 (R u121 Z3156 121) 126),(R (R Z5757 u43 43) u107 107)⟩,⟨Z811,(R u71 Z2016 71),Z3689,(R Z6192 u88 88)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z2342 u110 110),(R (R Z4952 u14 14) u78 78),(R Z6512 u88 88)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R Z7048 u104 104),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1562,(R u57 Z2943 57),Z5437⟩,⟨⟨(R u12 Z559 12),(R Z7557 u104 104),(R u12 Z559 12),(R u12 Z559 12)⟩,(R u102 Z1756 102),(R Z3260 u128 128),Z5833⟩,⟨(R u26 (R u20 Z879 20) 26),(R u121 Z2126 121),Z3778,Z6268⟩,⟨(R u20 Z1193 20),(R Z2449 u107 107),(R (R Z4973 u14 14) u78 78),Z6604⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7132 u28 28) u104 104),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1595,(R u121 Z2960 121),Z5514⟩,⟨⟨(R u7 Z707 7),(R (R Z7688 u28 28) u88 88),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1829,Z3388,(R (R Z5988 u68 68) u88 88)⟩,⟨(R u20 Z971 20),(R Z2183 u110 110),Z3858,Z6366⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u57 (R u51 Z2509 51) 57),(R (R Z5000 u14 14) u78 78),(R (R Z6743 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z7355 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1654 u88 88) u128 128),Z3071,Z5576⟩,⟨⟨(R u71 Z746 71),(R Z7808 u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u102 Z1903 102),Z3569,Z6052⟩,⟨(R Z1070 u69 69),Z2280,Z3881,Z6428⟩,⟨Z1392,(R u116 Z2590 116),(R (R Z5030 u14 14) u78 78),(R Z6799 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6856 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1496,(R u62 Z2777 62),Z5286⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z7491 u28 28),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1726,(R u62 Z3191 62),Z5778⟩,⟨(R u65 Z845 65),(R u119 (R u71 Z2022 71) 119),Z3708,Z6212⟩,⟨(R u7 Z1135 7),(R u62 Z2351 62),(R (R (R (R Z4957 u14 14) u43 43) u78 78) u107 107),(R Z6524 u88 88)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z7082,(R u102 Z292 102),(R u102 Z292 102)⟩,Z1580,(R u57 Z2947 57),Z5450⟩,⟨⟨Z618,(R Z7584 u88 88),Z618,Z618⟩,(R (R Z1787 u3 3) u43 43),Z3322,(R Z5960 u68 68)⟩,⟨Z909,Z2140,Z3789,Z6300⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2454,(R (R Z4981 u14 14) u78 78),Z6638⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7163 u104 104),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1602,(R u121 Z2964 121),Z5531⟩,⟨⟨(R u7 Z716 7),(R (R Z7743 u28 28) u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1846,Z3447,(R Z5996 u68 68)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z2242,Z3862,(R Z6382 u104 104)⟩,⟨(R Z1363 u28 28),(R u121 Z2542 121),(R (R Z5014 u14 14) u78 78),(R (R Z6754 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z7400 u88 88),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1659,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5611⟩,⟨Z754,(R u102 Z1957 102),Z3596,(R Z6128 u88 88)⟩,⟨Z1076,(R (R Z2290 u76 76) u107 107),(R (R Z4922 u14 14) u78 78),Z6440⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R u51 Z2635 51) u52 52) u55 55),(R (R Z5036 u14 14) u78 78),(R (R Z6808 u28 28) u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16634 ok16634)
