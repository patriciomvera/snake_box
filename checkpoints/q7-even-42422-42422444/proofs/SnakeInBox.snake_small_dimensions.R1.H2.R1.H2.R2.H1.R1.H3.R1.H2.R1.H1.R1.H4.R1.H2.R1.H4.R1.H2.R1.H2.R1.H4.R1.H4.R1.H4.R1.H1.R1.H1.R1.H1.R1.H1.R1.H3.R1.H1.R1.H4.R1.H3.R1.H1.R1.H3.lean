import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s39297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 8781650055176219508748) (lf 57349)) (node (lf 162730472685604) (lf 1053947873035026456) (lf 8781560015069509140550) (lf 162730472685604)) (node (lf 5436432453) (lf 954857684774584364) (lf 5436432453) (lf 5436432453)) (node (lf 1892581) (lf 9150639022727563657306) (lf 1892581) (lf 1892581))) (node (node (lf 774704907278172292) (lf 3424613) (lf 855785094336987158) (lf 774704907278172292)) (node (lf 16040452263) (lf 8412490002516081475612) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 1026920777310191670) (lf 48933972369429) (lf 48933972369429)) (node (lf 140203773452463) (lf 1130522263792844822) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 1008892084880637959) (lf 972886377069330464) (lf 1237015)) (node (lf 12953559213) (lf 8634085118581622439964) (lf 12953559213) (lf 12953559213)) (node (lf 52233044189259) (lf 128657893703776) (lf 52233044189259) (lf 52233044189259)) (node (lf 16712130777) (lf 1130514568553513002) (lf 16712130777) (lf 16712130777))) (node (node (lf 12819095707) (lf 1053965465221333003) (lf 8191327237512327004198) (lf 12819095707)) (node (lf 125908377182403) (lf 1117009263874179112) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690051161) (lf 9371972920119112007752) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178773) (lf 828744804203675660) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3408201) (lf 936830091722489876) (lf 1335435)) (node (lf 1417261) (lf 1053958868151468056) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 8634058105779951190060) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 9372063008604333998182) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 3309935) (lf 8191327228716233981974) (lf 1695903)) (node (lf 11879686289) (lf 109961632350236) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 8634103147273783115830) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007715) (lf 134701180551200) (lf 1007715) (lf 1007715))) (node (node (lf 48930482233365) (lf 12214255623) (lf 7305703376888051138596) (lf 48930482233365)) (node (lf 140200686117023) (lf 954857684640038952) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956933029675210) (lf 8633977051981774651456) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056413) (lf 134703463465030) (lf 2056413) (lf 2056413))) (node (node (lf 2617548835) (lf 1053928081825431576) (lf 891813893100847152) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1053965465221333032) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709958062288) (lf 8634058127770183745620) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293467) (lf 738667307118886924) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1613957) (lf 3342673) (lf 7453277320681902964756) (lf 1613957)) (node (lf 95119232770189) (lf 1035951066443415576) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 109963377180726) (lf 14966972619) (lf 14966972619)) (node (lf 893029) (lf 1130512367516958732) (lf 893029) (lf 893029))) (node (node (lf 1204243) (lf 3219847) (lf 909828290133966874) (lf 1204243)) (node (lf 34638307680295) (lf 9150449837458353291292) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 139650862661696) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 134704670638112) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 15704342535) (lf 8191237164420267802660) (lf 1286173)) (node (lf 106115691389105) (lf 1035927976698888232) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305051) (lf 8486484164185122619456) (lf 15101305051) (lf 15101305051)) (node (lf 140204310388927) (lf 1130514570432561222) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1351717) (lf 94563771711512) (lf 882809992917844030) (lf 1351717)) (node (lf 114912455614661) (lf 819749695953223724) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 9371999948313946046548) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 828755799320117260) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106507) (lf 3440987) (lf 828747003898052630) (lf 106507)) (node (lf 4228259887) (lf 85767678656540) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 8265042165009354391606) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503584176538450182190) (lf 972858891627593748) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 196619) (lf 909820588183601184) (lf 1220629)) (node (lf 105015642742935) (lf 9371900838335818137628) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 136353669906516) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800631) (lf 134702523793446) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282651873428) (lf 119852807929863) (lf 909828290939273254) (lf 990895282651873428)) (node (lf 15235326147) (lf 105558888153128) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424664121374) (lf 8486457146985404858440) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326211) (lf 6051198665889813790732) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 12885426200) (lf 999910180299456586) (lf 1368103)) (node (lf 1712329) (lf 7379562415175108132908) (lf 1712329) (lf 1712329)) (node (lf 61029808136231) (lf 1053968763756265558) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506477) (lf 7305766414088694906892) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 6051225691885624573972) (lf 155659)) (node (lf 10994466657705893576714) (lf 981894675969933336) (lf 7969930299621600002122) (lf 10994466657705893576714)) (node (lf 7315480645) (lf 8634031084182186917932) (lf 7315480645) (lf 7315480645)) (node (lf 1892553) (lf 9150612004428334268512) (lf 1892553) (lf 1892553))) (node (node (lf 647185) (lf 3359079) (lf 936849887629803542) (lf 647185)) (node (lf 35737416622125) (lf 9371720694350722990108) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 1144014369366655030) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958097) (lf 1130493676758532122) (lf 1958097) (lf 1958097))) (node (node (lf 84022336846697872777953286) (lf 327691) (lf 999910174259494944) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 8634103132980131954716) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 128658162139236) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056315) (lf 1130534359763107882) (lf 2056315) (lf 2056315))) (node (node (lf 14966841503) (lf 1117021358502264843) (lf 891813892698193962) (lf 14966841503)) (node (lf 1026937276696404162) (lf 125351037157416) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 53332689952801) (lf 9371999941716876279880) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 8781325796003048243212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3195211) (lf 7305649324896429572116) (lf 1597603)) (node (lf 59926403964941) (lf 123151745466392) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302214727) (lf 8634085127377715462188) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962027) (lf 1130484879725854732) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 3391859) (lf 891797393312579610) (lf 2214731789)) (node (lf 450611) (lf 123155772080156) (lf 450611) (lf 450611)) (node (lf 9003002018649834291348) (lf 9150620988537844842550) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 811059) (lf 138000118136864) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 12885426187) (lf 855785095276511268) (lf 1269787)) (node (lf 1144019871287656622) (lf 1026915279751708712) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9224371956382669815962) (lf 8043735284817523802176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2007229) (lf 118759604838488) (lf 2007229) (lf 2007229))) (node (node (lf 6644097059) (lf 105557411561496) (lf 999900284157935664) (lf 6644097059)) (node (lf 126457260597442) (lf 1053967664244621352) (lf 126457260597442) (lf 126457260597442)) (node (lf 7181475939) (lf 8486511196778003169364) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 891789696731185164) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 936849887495585812) (lf 11074183301)) (node (lf 130304007577765) (lf 1035953265466703896) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 126456051843126) (lf 16040845519) (lf 16040845519)) (node (lf 15906726117) (lf 1130485979774369812) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812127763) (lf 3441021) (lf 7969885237237047148570) (lf 1812127763)) (node (lf 65425170161687) (lf 8265042150715703230492) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287348809) (lf 123158724870216) (lf 53332287348809) (lf 53332287348809)) (node (lf 1728691) (lf 138004682096672) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 17046683659) (lf 7969930278730879074340) (lf 18143888187405)) (node (lf 106115624272048) (lf 12885426216) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101304989) (lf 8634085138372831739968) (lf 15101304989) (lf 15101304989)) (node (lf 1148555360443678910) (lf 1130517869235929162) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6778331173) (lf 1035922479140667416) (lf 891820490707484740) (lf 6778331173)) (node (lf 119311039013063) (lf 9371765739143089799212) (lf 119311039013063) (lf 119311039013063)) (node (lf 1603340847750594596) (lf 1035947767908483158) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3457321) (lf 7969759128750899150860) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155211) (lf 3244383) (lf 909809593067241494) (lf 1155211)) (node (lf 7449468971) (lf 1035913683047612444) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 9150485880549023481910) (lf 1728595) (lf 1728595)) (node (lf 110621361574202983892762670) (lf 134700240994326) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46731190542357) (lf 116557561364504) (lf 936845484885409824) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 1035913683047989276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103971162662587912732344344) (lf 15301640278) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114800375) (lf 1130512369261789222) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302559) (lf 125353654517846) (lf 1071957877524906022) (lf 1302559)) (node (lf 14161633475) (lf 1116998268757737512) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195679) (lf 1008916274136924232) (lf 123710025195679) (lf 123710025195679)) (node (lf 3383707) (lf 828743704692031500) (lf 3383707) (lf 3383707))) (node (node (lf 56628540137507) (lf 14630469656) (lf 1071978769453793374) (lf 56628540137507)) (node (lf 58829979639883) (lf 8412580083304722071596) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911075) (lf 1144042956669141078) (lf 16040911075) (lf 16040911075)) (node (lf 3244337) (lf 7453367388276404027404) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 7453178241490100633620) (lf 548883)) (node (lf 129204361732267) (lf 1053952271081603096) (lf 129204361732267) (lf 129204361732267)) (node (lf 7315529797) (lf 1008900880974135340) (lf 7315529797) (lf 7315529797)) (node (lf 16711983305) (lf 9371981940512506298464) (lf 16711983305) (lf 16711983305))) (node (node (lf 1187979) (lf 3391851) (lf 7453340372176197894166) (lf 1187979)) (node (lf 11215841098488869093392) (lf 819740899860201500) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200348022960848916) (lf 8634058111277509328950) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1941681) (lf 138001058578458) (lf 1941681) (lf 1941681))) (node (node (lf 100066162565266) (lf 954857684640038923) (lf 828753601907441700) (lf 100066162565266)) (node (lf 11732417495893667069982) (lf 9371981903129110954012) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584825608357357895706) (lf 136354877866086) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089211) (lf 909823890007081008) (lf 2089211) (lf 2089211))) (node (node (lf 53330676293661) (lf 10469212184) (lf 7453376411968333201450) (lf 53330676293661)) (node (lf 1026937276495052932) (lf 139646433148968) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12986944728738600517664) (lf 1026937269984608340) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293463) (lf 7010456379322219577356) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 828753600833699860) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 136347495612440) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 8634103141776224976940) (lf 7449731143) (lf 7449731143)) (node (lf 9224444023324234498218) (lf 137998104789004) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5436088337) (lf 3375481) (lf 828752501724708890) (lf 5436088337)) (node (lf 12282388627) (lf 136349911810076) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 116561118134336) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056437) (lf 16845832224) (lf 2056437) (lf 2056437))) (node (node (lf 10404368998033136959498) (lf 704523) (lf 936849888569327652) (lf 10404368998033136959498)) (node (lf 1144019320927797406) (lf 1144008871808172072) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 761947) (lf 981890277923536960) (lf 761947) (lf 761947)) (node (lf 1126034063100707004) (lf 1130511271360757822) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 11476967587) (lf 123151745089560) (lf 7453376415266868084784) (lf 11476967587)) (node (lf 44535120453701) (lf 1117019159478976552) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789635) (lf 8486529211176512684116) (lf 15369789635) (lf 15369789635)) (node (lf 3244321) (lf 6272631652368769122316) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3408215) (lf 7674728321559367811092) (lf 319495)) (node (lf 8707709976289488486564) (lf 1117019159478976536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 7379562420672666271798) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 1130493676355878932) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 3359103) (lf 8781559990880253329434) (lf 12013707411)) (node (lf 105015777091763) (lf 9371846795140289593372) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106505241) (lf 136352864600136) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007253) (lf 1130507971080994852) (lf 2007253) (lf 2007253))) (node (node (lf 10478164982626875768844) (lf 981894675969933323) (lf 8781623046772594769956) (lf 10478164982626875768844)) (node (lf 5033730115) (lf 14630469672) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 9150620994035402981440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3187075) (lf 1103503968455868496) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565667) (lf 12214255640) (lf 999906881764573252) (lf 125905692565667)) (node (lf 1646791) (lf 11543429164) (lf 1646791) (lf 1646791)) (node (lf 15369789637) (lf 1026943867054456918) (lf 15369789637) (lf 15369789637)) (node (lf 3244331) (lf 7453277316283856453644) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155085) (lf 3375457) (lf 7453232285785140805654) (lf 1155085)) (node (lf 11879702699) (lf 6715389547731715719196) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 8265096208204882935862) (lf 5839151171) (lf 5839151171)) (node (lf 16040943791) (lf 1130496975025029142) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980732527781374738436) (lf 125351036649483) (lf 108863999754272) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 8265123215508996046876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 123159932829786) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114783927) (lf 1130522264866586662) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375612447) (lf 1008926169741606923) (lf 7969876236634862157862) (lf 6375612447)) (node (lf 5704818755) (lf 1117002666804314152) (lf 5704818755) (lf 5704818755)) (node (lf 140202699612319) (lf 1117002666804428872) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260685) (lf 7453151215494289850380) (lf 3260685) (lf 3260685))) (node (node (lf 88859811120685952352403462) (lf 15704342552) (lf 7674755366246876266558) (lf 88859811120685952352403462)) (node (lf 129206509461699) (lf 7822320301741961707564) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040911047) (lf 9150593986731289870426) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 8191246158425383026700) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 101165002129428) (lf 1204357)) (node (lf 8633859947400709554314) (lf 981901273039798296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285802479628) (lf 1144008871808516140) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 61030211084363) (lf 9371981942711529554020) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1302667) (lf 3162479) (lf 8781541974282720559126) (lf 1302667)) (node (lf 11879702701) (lf 8486322014807327686684) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 8486511180285328752694) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007735) (lf 1130514567479771162) (lf 1007735) (lf 1007735))) (node (node (lf 100066162565266) (lf 1026915282369413164) (lf 7674611236765148987428) (lf 100066162565266)) (node (lf 106115691372719) (lf 819749693805658152) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066955) (lf 139654620758136) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007709) (lf 1130525564072607792) (lf 1007709) (lf 1007709))) (node (node (lf 87046200935750735069642768) (lf 981870486713761816) (lf 8781559999676346351658) (lf 87046200935750735069642768)) (node (lf 56630687899719) (lf 1053962166686400552) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025179345) (lf 1144030862041071700) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162395) (lf 7674539165976971395084) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 7969741118750436147220) (lf 4630814725)) (node (lf 103915728511147) (lf 1035947767908483096) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448519) (lf 9150638997438796218412) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 1130496974353940492) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3473785) (lf 7453232287984164061210) (lf 14026940557)) (node (lf 20669939732) (lf 8043645193033766928412) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151126) (lf 125357211287616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 134703730999328) (lf 2023651) (lf 2023651))) (node (node (lf 8043492070650799079562) (lf 15033171979) (lf 7453340379872779288612) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 100061329932328) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510321693) (lf 1116998268757917760) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529118) (lf 1130525565012131902) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013854883) (lf 11543085080) (lf 7969903263730184568880) (lf 12013854883)) (node (lf 12101460473106039095364) (lf 1144050653250650152) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15504007331) (lf 8634112170965712289876) (lf 15504007331) (lf 15504007331)) (node (lf 3211559) (lf 8191093036038052151308) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13422952580) (lf 3178841) (lf 8191264177221939052564) (lf 13422952580)) (node (lf 8707709976289488437388) (lf 819740897712603164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 9371810780636921724982) (lf 123709085573321) (lf 123709085573321)) (node (lf 61030076833839) (lf 138001058529300) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 3473791) (lf 972867685371379744) (lf 14161207443)) (node (lf 101717107859607) (lf 8412670146501176623132) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 123159530176596) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147479) (lf 1130525563267301412) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230797) (lf 116554004594699) (lf 7453277330577507614758) (lf 121506572230797)) (node (lf 6644392003) (lf 15704342568) (lf 6644392003) (lf 6644392003)) (node (lf 52232909938767) (lf 9372062987713613070400) (lf 52232909938767) (lf 52232909938767)) (node (lf 3252619) (lf 1130534363252768862) (lf 3252619) (lf 3252619))) (node (node (lf 1026915284114751620) (lf 981884780365135896) (lf 999907981276201030) (lf 1026915284114751620)) (node (lf 14564270277) (lf 126455380754476) (lf 14564270277) (lf 14564270277)) (node (lf 9003074083391570215076) (lf 1035953265466703958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 891813890684928012) (lf 3375405) (lf 3375405)))) (node (node (node (lf 95118293049477) (lf 3514795) (lf 7453277321781414592534) (lf 95118293049477)) (node (lf 11745452199) (lf 7822194192156302082076) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 9150539923744552026166) (lf 14698569923) (lf 14698569923)) (node (lf 140203773485287) (lf 1130507970141470742) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 116558702747794) (lf 85764591550475) (lf 130854232637472) (lf 116558702747794)) (node (lf 136352328261814) (lf 9150566931048665137180) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 136354072559706) (lf 136354006204616) (lf 136354006204616)) (node (lf 206716307161176) (lf 138001058709546) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228112407) (lf 1053962166686400519) (lf 7674755353052736733222) (lf 4228112407)) (node (lf 55531042054213) (lf 1008922871206674472) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918371161129118) (lf 9150593976835685220424) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244303) (lf 8781316788803793485836) (lf 3244303) (lf 3244303))) (node (node (lf 126456052433063) (lf 105558888153112) (lf 7969885260326791331908) (lf 126456052433063)) (node (lf 1053955576127045770) (lf 8412616112101741101100) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407143526599) (lf 9371972930014716657754) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359031) (lf 8191264172823892541452) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 6051207677487115059220) (lf 155653)) (node (lf 162730942472230) (lf 1116998268757737496) (lf 7969930297422576746566) (lf 162730942472230)) (node (lf 7315529803) (lf 8043735273822407524396) (lf 7315529803) (lf 7315529803)) (node (lf 16711999717) (lf 9371999951612480929882) (lf 16711999717) (lf 16711999717))) (node (node (lf 139275) (lf 3457381) (lf 882806692101259286) (lf 139275)) (node (lf 16040583343) (lf 8486276978811053899804) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 1035927976699150390) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372022478413690945710) (lf 1130525562327777302) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47830433718291) (lf 1053928081825431559) (lf 1071965570347876384) (lf 47830433718291)) (node (lf 12953559197) (lf 9150593952646429409308) (lf 12953559197) (lf 12953559197)) (node (lf 52233044189211) (lf 136354475212896) (lf 52233044189211) (lf 52233044189211)) (node (lf 16712130745) (lf 1130517867088445482) (lf 16712130745) (lf 16712130745))) (node (node (lf 14966579355) (lf 1144037459110920203) (lf 828759099868315690) (lf 14966579355)) (node (lf 125908377215173) (lf 1144030862041055272) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690051105) (lf 9150620998433449492552) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195157) (lf 7010438364923710062604) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3424585) (lf 972858889278324756) (lf 1597579)) (node (lf 26941055131685) (lf 1117009263874179096) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 9150566939844758159404) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609034) (lf 9372063010803357253738) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695919) (lf 3342703) (lf 738675003700281370) (lf 1695919)) (node (lf 12953460881) (lf 116558702215196) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 9150611981338590085174) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007699) (lf 137999715434528) (lf 1007699) (lf 1007699))) (node (node (lf 10330573015638421454868) (lf 12214255627) (lf 7453277329477995986980) (lf 10330573015638421454868)) (node (lf 140200551833775) (lf 94563771711528) (lf 140200551833775) (lf 140200551833775)) (node (lf 9224371956933029675162) (lf 9150485886046581620800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056381) (lf 108864000188486) (lf 2056381) (lf 2056381))) (node (node (lf 2885984291) (lf 1116978477548142616) (lf 909828291610361904) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1117015860944044072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709823844560) (lf 9150566961834990714964) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326235) (lf 792710503452639244) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 7969786154746709934100) (lf 10000375941)) (node (lf 103915460059277) (lf 1053965465221333016) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 119858981978166) (lf 16040714443) (lf 16040714443)) (node (lf 7315693613) (lf 1130514566540247052) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 3375485) (lf 999900282681540634) (lf 1543675923)) (node (lf 34638307680279) (lf 9371810766343270563868) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106603593) (lf 116561655005256) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056371) (lf 134705073340448) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 15704342539) (lf 7674737337554715590692) (lf 18143888236565)) (node (lf 869299194305118384) (lf 1053942375476805672) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832853205) (lf 9150566950839874437184) (lf 14832853205) (lf 14832853205)) (node (lf 140204310257855) (lf 1130517868967493702) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6778298403) (lf 981879282806915096) (lf 891817192172601406) (lf 6778298403)) (node (lf 119310502125765) (lf 8043600165833586163756) (lf 119310502125765) (lf 119310502125765)) (node (lf 55531981545509) (lf 9372062998708729348180) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375401) (lf 7010528436916257636364) (lf 3375401) (lf 3375401)))) (node (node (node (lf 221195) (lf 3473755) (lf 7453178242589612261398) (lf 221195)) (node (lf 7449485359) (lf 981870486713860124) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 8412616117599299239990) (lf 14027399313) (lf 14027399313)) (node (lf 13503516619794991923246) (lf 1130525562193559572) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677893651) (lf 109955994812427) (lf 101166881308704) (lf 1677893651)) (node (lf 135802505322663) (lf 981870486714236956) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287234073) (lf 139652204838996) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986798679) (lf 101166210834470) (lf 7986798679) (lf 7986798679))) (node (node (lf 990895282651873420) (lf 119852807929867) (lf 936849888703545382) (lf 990895282651873420)) (node (lf 13624729795) (lf 981890277923356712) (lf 13624729795) (lf 13624729795)) (node (lf 105785658223678075989245982) (lf 8634031099575349706824) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3449251) (lf 6124985642184786214924) (lf 3449251) (lf 3449251))) (node (node (lf 56627600613411) (lf 13422362648) (lf 972891881070067792) (lf 56627600613411)) (node (lf 1777865) (lf 864785692227010604) (lf 1777865) (lf 1777865)) (node (lf 13208400242012121219142) (lf 1117019159478976598) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522861) (lf 7453340366678639755276) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 828747003763834900) (lf 286731)) (node (lf 90068884478223274941366282) (lf 1008916274136809496) (lf 8191327257303536304202) (lf 90068884478223274941366282)) (node (lf 5033730061) (lf 9150539918246993887276) (lf 5033730061) (lf 5033730061)) (node (lf 16711999689) (lf 9371972933313251541088) (lf 16711999689) (lf 16711999689))) (node (node (lf 385035) (lf 3408231) (lf 972878684648833046) (lf 385035)) (node (lf 35737416605737) (lf 100066027552796) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200349672429731908) (lf 8265123229802647207990) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1958065) (lf 1130494776270176282) (lf 1958065) (lf 1958065))) (node (node (lf 84023517438318590189256710) (lf 109955994943499) (lf 972891874627551264) (lf 84023517438318590189256710)) (node (lf 35738356211759) (lf 9150611967044938924060) (lf 35738356211759) (lf 35738356211759)) (node (lf 50033349713947) (lf 136354743648356) (lf 50033349713947) (lf 50033349713947)) (node (lf 1040507) (lf 138001058758704) (lf 1040507) (lf 1040507))) (node (node (lf 35736342732825) (lf 85764591550488) (lf 909828291207708714) (lf 35736342732825)) (node (lf 954873085387358340) (lf 126450683002920) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 53332555800609) (lf 9372062992111659581512) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211543) (lf 6051225687487578062860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 873787397950750852) (lf 3260747) (lf 7453223277486374420500) (lf 873787397950750852)) (node (lf 26941055082509) (lf 125351037157400) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 9150593961442522431532) (lf 6375989323) (lf 6375989323)) (node (lf 131407411765419) (lf 1130485979237498892) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 3424627) (lf 909811792090497050) (lf 3288473613)) (node (lf 417827) (lf 125354795368476) (lf 417827) (lf 417827)) (node (lf 52232775721031) (lf 9371981917422762115126) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 138000520839200) (lf 679987) (lf 679987))) (node (node (lf 10404098780955983101962) (lf 13422362635) (lf 882806693040783396) (lf 10404098780955983101962)) (node (lf 1144019871287656606) (lf 1035922479140667432) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810525) (lf 8412670166292385923136) (lf 1810525) (lf 1810525)) (node (lf 1941725) (lf 138003206307928) (lf 1941725) (lf 1941725))) (node (node (lf 3422904355) (lf 109955994943512) (lf 7453340386469849055280) (lf 3422904355)) (node (lf 126457663258823) (lf 1117018059967332392) (lf 126457663258823) (lf 126457663258823)) (node (lf 7181492323) (lf 8634085149367948017748) (lf 7181492323) (lf 7181492323)) (node (lf 3522845) (lf 909804095509102604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 972878684514615316) (lf 13221666949)) (node (lf 103915460010125) (lf 1053967664244621336) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 128655075131446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726061) (lf 1130488178797658132) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570224147) (lf 3473789) (lf 8781541976481743814682) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 8412616103305648078876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 125357748158536) (lf 66526963769431) (lf 66526963769431)) (node (lf 9224480056518695862450) (lf 1130496975964553252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478164982626875818004) (lf 1144019866924613639) (lf 8191291207615796346916) (lf 10478164982626875818004)) (node (lf 106115490054320) (lf 13422362664) (lf 106115490054320) (lf 106115490054320)) (node (lf 14832803997) (lf 9150593972437638709312) (lf 14832803997) (lf 14832803997)) (node (lf 1148555360443547838) (lf 1130525565817438282) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3020201989) (lf 1053936877918584856) (lf 909834889216999492) (lf 3020201989)) (node (lf 14027399367) (lf 105564659515436) (lf 14027399367) (lf 14027399367)) (node (lf 1603336999258325028) (lf 1053962166686400598) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522857) (lf 8191120057635816423436) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1269899) (lf 3277151) (lf 828752501456273430) (lf 1269899)) (node (lf 4228243495) (lf 1053928081825529884) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 9371846809433940754486) (lf 5839167571) (lf 5839167571)) (node (lf 16040943847) (lf 137998775877654) (lf 16040943847) (lf 16040943847))) (node (node (lf 1677893637) (lf 9328836632) (lf 972874282441244704) (lf 1677893637)) (node (lf 9076653869361651925142) (lf 1053928081825906716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 15435874390) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712130791) (lf 1130514568285077542) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846491) (lf 128649974693899) (lf 7453340380972290916390) (lf 2214846491)) (node (lf 15235375299) (lf 1144019866924613672) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862863) (lf 1026930672914841672) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178765) (lf 7010429357724455305228) (lf 3178765) (lf 3178765))) (node (node (lf 88858040197222780681601030) (lf 15033171992) (lf 7453367415764194721854) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 8486367059599694495788) (lf 58829979607107) (lf 58829979607107)) (node (lf 15504007367) (lf 1144050653250650198) (lf 15504007367) (lf 15504007367)) (node (lf 3309873) (lf 8191237151226128269324) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 7674539170375017906196) (lf 548899)) (node (lf 129204227498147) (lf 1117002666804314136) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436383245) (lf 1026915279752052780) (lf 5436383245) (lf 5436383245)) (node (lf 2040009) (lf 9150639026026098540640) (lf 2040009) (lf 2040009))) (node (node (lf 1302673) (lf 3441003) (lf 7453367393773962166294) (lf 1302673)) (node (lf 11215908654132681342992) (lf 8043600157037493141532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429617172) (lf 9150566945342316298294) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 15906513073) (lf 1130507970409906202) (lf 15906513073) (lf 15906513073))) (node (node (lf 10604437650) (lf 981879286095626284) (lf 7453232293481722200100) (lf 10604437650)) (node (lf 11732696719620923834398) (lf 9150638988642703196188) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 104576584816600607743361050) (lf 139653412798566) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056427) (lf 1130514568956166192) (lf 2056427) (lf 2056427))) (node (node (lf 35736342700049) (lf 900805692213133336) (lf 7674755355251759988778) (lf 35736342700049)) (node (lf 1026937276696404100) (lf 1008926169741606952) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 12986944727638820388896) (lf 1035944469373567060) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326231) (lf 7231817308207136849932) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 7231871355800711905300) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 139646433148952) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 9150611975841031946284) (lf 7449862223) (lf 7449862223)) (node (lf 9224444023324234301610) (lf 738667312957390860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436219409) (lf 3408249) (lf 7453223280784909303834) (lf 5436219409)) (node (lf 100067571941522) (lf 139648446742556) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232641372183) (lf 12885606464) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 138001460477984) (lf 2007267) (lf 2007267))) (node (node (lf 120407194837147) (lf 14630469643) (lf 972878685588357156) (lf 120407194837147)) (node (lf 1581121) (lf 12214255656) (lf 1581121) (lf 1581121)) (node (lf 6241869853) (lf 1008911876090413120) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 1130512370872401982) (lf 2089087) (lf 2089087))) (node (node (lf 12013838499) (lf 125351036780568) (lf 7969885249331675054128) (lf 12013838499)) (node (lf 48933166964805) (lf 1144040757645852712) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789603) (lf 8634103163766457532500) (lf 15369789603) (lf 15369789603)) (node (lf 3277089) (lf 828752500785184780) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3424599) (lf 7969885233938512265236) (lf 581639)) (node (lf 8707655931444491223180) (lf 1144040757645852696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 864791189785149494) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 1130494775867523092) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3383707) (lf 765702099425329184) (lf 14161191059)) (node (lf 105015777091751) (lf 954848888681562140) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 139651399532616) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023543) (lf 1130514568150859812) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 1053952271081603083) (lf 828755801064947750) (lf 86322065875085)) (node (lf 5570601027) (lf 15033172008) (lf 5570601027) (lf 5570601027)) (node (lf 69825498701915) (lf 9371981922920320254016) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195139) (lf 1130525566220091472) (lf 3195139) (lf 3195139))) (node (node (lf 125905692565637) (lf 900819985864507416) (lf 909835988728627270) (lf 125905692565637)) (node (lf 14027399365) (lf 119858310889516) (lf 14027399365) (lf 14027399365)) (node (lf 15369789605) (lf 1053965465221333078) (lf 15369789605) (lf 15369789605)) (node (lf 3260715) (lf 7969786150348663422988) (lf 3260715) (lf 3260715)))) (node (node (node (lf 3020136461) (lf 3408225) (lf 7969741119849947774998) (lf 3020136461)) (node (lf 11879702695) (lf 94568469331996) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 8412670160794827784246) (lf 14698586323) (lf 14698586323)) (node (lf 17114718439) (lf 1130500273559961622) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108525670547) (lf 128649974185995) (lf 111063023042592) (lf 117108525670547)) (node (lf 136902151184567) (lf 8412697168098940895260) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454554312) (lf 125358956118106) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16577781943) (lf 1130525563401519142) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 7453376409769309945894) (lf 2080595991)) (node (lf 6778560579) (lf 1144024264971190312) (lf 6778560579) (lf 6778560579)) (node (lf 1144037465621479630) (lf 1144024264971305032) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293453) (lf 7674512144379207122956) (lf 3293453) (lf 3293453))) (node (node (lf 100067236438178) (lf 16643981336) (lf 7969930293024530235454) (lf 100067236438178)) (node (lf 129207314800843) (lf 900814489246040108) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911015) (lf 9371954915616207143002) (lf 16040911015) (lf 16040911015)) (node (lf 3473717) (lf 8781541968785162420236) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 882786895388737556) (lf 1335429)) (node (lf 1053937981860438154) (lf 1008922871206674456) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12249124504285399777292) (lf 8265123224305089069100) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 61030211084331) (lf 9150639028225121796196) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1433739) (lf 3211631) (lf 7674755344256643710998) (lf 1433739)) (node (lf 12953460911) (lf 8633895967397272535068) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237829) (lf 8634085132875273601078) (lf 121510599237829) (lf 121510599237829)) (node (lf 974947) (lf 1130517866014703642) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 1053936877918584843) (lf 7969759141945038684196) (lf 18143619768341)) (node (lf 106115691372703) (lf 11543085096) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066907) (lf 900825484362317888) (lf 122610245066907) (lf 122610245066907)) (node (lf 893021) (lf 1130534360165761072) (lf 893021) (lf 893021))) (node (node (lf 87046201075363972919820304) (lf 1008892084880637976) (lf 8191327239711350259754) (lf 87046201075363972919820304)) (node (lf 56630687948871) (lf 1117012562409111592) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976714764496) (lf 8265123246295321624660) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195163) (lf 7969687071156861091852) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3244369) (lf 828755799856988180) (lf 1155205)) (node (lf 97318390292621) (lf 1053962166686400536) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 9371999926323713490988) (lf 14966989007) (lf 14966989007)) (node (lf 7315742821) (lf 1130500272888872972) (lf 7315742821) (lf 7315742821))) (node (node (lf 1450129) (lf 3506553) (lf 828755800259641370) (lf 1450129)) (node (lf 169328146415636) (lf 8412580074508629049372) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511405016791359471638) (lf 126456722931776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 138002265882656) (lf 2023635) (lf 2023635))) (node (node (lf 981871590655615114) (lf 15301640199) (lf 7305793448880598712356) (lf 981871590655615114)) (node (lf 175926222913568) (lf 981884780365135912) (lf 175926222913568) (lf 175926222913568)) (node (lf 761941) (lf 1144019866924793920) (lf 761941) (lf 761941)) (node (lf 14093884496544902529086) (lf 1130534361105285182) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15235080355) (lf 864785690750451736) (lf 7969930285327948841008) (lf 15235080355)) (node (lf 1477229061188665412) (lf 100067101294636) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15772442819) (lf 9150621005030519259220) (lf 15772442819) (lf 15772442819)) (node (lf 3227943) (lf 828753600296828940) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1638532) (lf 3227993) (lf 8781559987581718446100) (lf 1638532)) (node (lf 1433647) (lf 10469310492) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 7822320307239519846454) (lf 14027448521) (lf 14027448521)) (node (lf 69826438324303) (lf 1130507970007253012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 3506559) (lf 999889283538255904) (lf 12013756563)) (node (lf 135802102669479) (lf 8486457122796149047324) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 125358553464916) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147447) (lf 1130534359360454692) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572181645) (lf 981901276328181844) (lf 855785095410728998) (lf 121506572181645)) (node (lf 13356277955) (lf 16643981352) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 954873077937373256) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260675) (lf 5534689831825006821388) (lf 3260675) (lf 3260675))) (node (node (lf 125355399856260) (lf 1026920777309929496) (lf 1071965575314260038) (lf 125355399856260)) (node (lf 1646789) (lf 128654404042796) (lf 1646789) (lf 1646789)) (node (lf 1892455) (lf 1053967664244621398) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 909828289194442764) (lf 3391789) (lf 3391789)))) (node (node (node (lf 6346382602072256233604) (lf 3539297) (lf 7674638250666331865110) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 774704903586414620) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 9371900852629469298742) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994831) (lf 1130512368188047382) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 116558232961156) (lf 10469212171) (lf 909831583300042784) (lf 116558232961156)) (node (lf 16644513974) (lf 9371927859933582409756) (lf 16644513974) (lf 16644513974)) (node (lf 136354476007624) (lf 139652607492186) (lf 136354476007624) (lf 136354476007624)) (node (lf 25233924214) (lf 1130507971483648042) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375596055) (lf 1053962166686400523) (lf 7969903258232626429990) (lf 6375596055)) (node (lf 46734143692805) (lf 1026937269984591912) (lf 46734143692805) (lf 46734143692805)) (node (lf 1144037465621381278) (lf 9371954905720602493000) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260687) (lf 6051207673089068548108) (lf 3260687) (lf 3260687))) (node (node (lf 1035927981531652258) (lf 981890277923356696) (lf 8781541999571487998020) (lf 1035927981531652258)) (node (lf 1053962173398212746) (lf 8633977040986658373676) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 135805726941383) (lf 8634112174264247173210) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424567) (lf 8781559983183671934988) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3326271) (lf 7969669061156398088212) (lf 286725)) (node (lf 162730942472228) (lf 954873077803057176) (lf 8781587036667273412678) (lf 162730942472228)) (node (lf 5436432397) (lf 8412670155297269645356) (lf 5436432397) (lf 5436432397)) (node (lf 15504023753) (lf 9372063002007264231514) (lf 15504023753) (lf 15504023753))) (node (node (lf 253969) (lf 3506533) (lf 891813891356016662) (lf 253969)) (node (lf 8781505959783715651750) (lf 8633850931400998748188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995624981) (lf 1053942375477067830) (lf 51132995624981) (lf 51132995624981)) (node (lf 1958125) (lf 1130534358420930582) (lf 1958125) (lf 1958125))) (node (node (lf 47830836387863) (lf 1053928084040663068) (lf 936859778536783904) (lf 47830836387863)) (node (lf 12684992669) (lf 9371954881531346681884) (lf 12684992669) (lf 12684992669)) (node (lf 51133398212635) (lf 139653010145376) (lf 51133398212635) (lf 51133398212635)) (node (lf 16711884985) (lf 1130522265135022122) (lf 16711884985) (lf 16711884985))) (node (node (lf 12819095703) (lf 1053967664244621323) (lf 7453277332776530870314) (lf 12819095703)) (node (lf 117111478853765) (lf 119852807929896) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690018385) (lf 9371981927318366765128) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 7453160222693544607756) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3457353) (lf 828752501322055700) (lf 1335443)) (node (lf 26941055131661) (lf 1144030862041055256) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 9371927868729675431980) (lf 6376005711) (lf 6376005711)) (node (lf 109412288167125515646877738) (lf 1103463281961631756) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 927837191354318986) (lf 3482023) (lf 101165404782618) (lf 927837191354318986)) (node (lf 864788446912544912) (lf 10469687324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 9371972910223507357750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007667) (lf 91267719807008) (lf 1007667) (lf 1007667))) (node (node (lf 1261056275853262868) (lf 954863182198259723) (lf 7674638258362913259556) (lf 1261056275853262868)) (node (lf 140200551833759) (lf 981879282806915112) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956933029609626) (lf 9371846814931498893376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2007277) (lf 134704134553680) (lf 2007277) (lf 2007277))) (node (node (lf 2886000675) (lf 94560953106456) (lf 936849889374634032) (lf 2886000675)) (node (lf 113263121064130) (lf 1144037459110920232) (lf 113263121064130) (lf 113263121064130)) (node (lf 1859683) (lf 9371927890719907987540) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 101164465258508) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 882806691967041556) (lf 11074117765)) (node (lf 130303739125901) (lf 1117015860944044056) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 123157516910646) (lf 14966972615) (lf 14966972615)) (node (lf 892973) (lf 1130525561656688652) (lf 892973) (lf 892973))) (node (node (lf 1812111379) (lf 3391869) (lf 7453340374375221149722) (lf 1812111379)) (node (lf 34638307581975) (lf 7822320292945868685340) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 13422477384) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 138003608223776) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 15704612970) (lf 7969885242734605287460) (lf 18143888236557)) (node (lf 106115624304824) (lf 1116992771199516712) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832853149) (lf 9371927879724791709760) (lf 14832853149) (lf 14832853149)) (node (lf 140203773386943) (lf 1130525565549002822) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3020234789) (lf 1008900880973791256) (lf 909831590682116158) (lf 3020234789)) (node (lf 13490512069) (lf 8412535047308448284716) (lf 13490512069) (lf 13490512069)) (node (lf 59930162274341) (lf 1008926169741606998) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408169) (lf 7305676342096147333132) (lf 3408169) (lf 3408169)))) (node (node (node (lf 352267) (lf 3490139) (lf 738672804677025814) (lf 352267)) (node (lf 3154468903) (lf 1008892084880736284) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 8486403093894271664182) (lf 15101206673) (lf 15101206673)) (node (lf 13503584176538449985582) (lf 1130534358286712852) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1946329107) (lf 109960491499544) (lf 882802288551657504) (lf 1946329107)) (node (lf 135802505322647) (lf 1008892084881113116) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 14630469718) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798647) (lf 138001058676774) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117414155484147122316) (lf 119856096297046) (lf 972878685722574886) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 1026926274868150312) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 9150539933640156676168) (lf 123710025195727) (lf 123710025195727)) (node (lf 3514795) (lf 6272559594774731063308) (lf 3514795) (lf 3514795))) (node (node (lf 56628003282983) (lf 14227767320) (lf 999917876880851032) (lf 56628003282983)) (node (lf 1663051) (lf 8043645201829859950636) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 1144040757645852758) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178801) (lf 8191210129628363997196) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 7231817312605183361044) (lf 548875)) (node (lf 10994736874783114616842) (lf 1026930672914726936) (lf 8781623067663315697738) (lf 10994736874783114616842)) (node (lf 6241738765) (lf 9371900847131911159852) (lf 6241738765) (lf 6241738765)) (node (lf 2040037) (lf 8634112177562782056544) (lf 2040037) (lf 2040037))) (node (node (lf 647199) (lf 3457383) (lf 999900282413105174) (lf 647199)) (node (lf 35737416605713) (lf 7379517370382741323804) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544200349672429731860) (lf 8412697182392592056374) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16040730801) (lf 1130496975293464602) (lf 16040730801) (lf 16040730801))) (node (node (lf 84023517546408279848181766) (lf 125351036780555) (lf 999917870841004064) (lf 84023517546408279848181766)) (node (lf 35738356211743) (lf 9371972895929856196636) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608357357961290) (lf 139653278580836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007723) (lf 1130507971886301232) (lf 1007723) (lf 1007723))) (node (node (lf 53328528777241) (lf 774704900767711256) (lf 7453340383171314171946) (lf 53328528777241)) (node (lf 1026930679425286276) (lf 128649974693928) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332287299617) (lf 981901273039814740) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 6272586616372495335436) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3342667) (lf 7674584206371291693076) (lf 1089541)) (node (lf 59926672416805) (lf 126450683002904) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731147) (lf 9371954890327439704108) (lf 7449731147) (lf 7449731147)) (node (lf 129207851638955) (lf 1130488178260787212) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 3506547) (lf 936833390257373210) (lf 5435957261)) (node (lf 417811) (lf 126454307012636) (lf 417811) (lf 417811)) (node (lf 52232775720983) (lf 9371999931821271629878) (lf 52232775720983) (lf 52232775720983)) (node (lf 13651140118577370775602) (lf 16443179040) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 85232590831888008332066826) (lf 13422911560) (lf 891813892295540772) (lf 85232590831888008332066826)) (node (lf 1144019871287591070) (lf 1053936877918584872) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6510321755) (lf 8634031095177303195712) (lf 6510321755) (lf 6510321755)) (node (lf 1941693) (lf 138003608961118) (lf 1941693) (lf 1941693))) (node (node (lf 6644129827) (lf 116553870016536) (lf 7305793455477668479024) (lf 6644129827)) (node (lf 126457663250626) (lf 1144039658134208552) (lf 126457663250626) (lf 126457663250626)) (node (lf 15504023779) (lf 9150593983432754987092) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 936825693675978764) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 1071957876316946452) (lf 13221798021)) (node (lf 130303739076749) (lf 1144039658134208536) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 136351656640566) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 137998641659924) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 3506557) (lf 7674755346455666966554) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 8633977032190565351452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348761) (lf 126457259802696) (lf 53332287348761) (lf 53332287348761)) (node (lf 2040053) (lf 134702523777060) (lf 2040053) (lf 2040053))) (node (node (lf 10478164982626875817996) (lf 954873077803057159) (lf 8781587017975575740452) (lf 10478164982626875817996)) (node (lf 1597507) (lf 14227767336) (lf 1597507) (lf 1597507)) (node (lf 1008927827197329564) (lf 8486529200181396406336) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1148555359906676926) (lf 1130534361910591562) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6778363941) (lf 1116987273641295896) (lf 936856486981271620) (lf 6778363941)) (node (lf 14564270279) (lf 109962706092076) (lf 14564270279) (lf 14564270279)) (node (lf 13134568224772871192612) (lf 1117012562409111638) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162411) (lf 8781415867995595816972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1400971) (lf 3318163) (lf 7969732112650693017622) (lf 1400971)) (node (lf 7449468967) (lf 1116978477548240924) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 954863182332723254) (lf 6107603027) (lf 6107603027)) (node (lf 17114718443) (lf 1130493676490096662) (lf 17114718443) (lf 17114718443))) (node (node (lf 5704458261) (lf 119852807421959) (lf 104465953177632) (lf 5704458261)) (node (lf 9076626847213796245654) (lf 1116978477548617756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930389) (lf 15704342614) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130743) (lf 1130517866820010022) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846487) (lf 128652189450326) (lf 7305793449980110340134) (lf 2214846487)) (node (lf 1613893) (lf 954873077803057192) (lf 1613893) (lf 1613893)) (node (lf 140202833862815) (lf 1035937872303800392) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195149) (lf 7231790286609372577804) (lf 3195149) (lf 3195149))) (node (node (lf 88859811084653856798556166) (lf 15301640216) (lf 7453376422963449479230) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 8633941012189639344172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007335) (lf 8412724223781565628506) (lf 15504007335) (lf 15504007335)) (node (lf 3375413) (lf 7453376395475658784780) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 7969687075554907602964) (lf 77978150488493595035746308)) (node (lf 129204361715875) (lf 1144024264971190296) (lf 129204361715875) (lf 129204361715875)) (node (lf 7315431437) (lf 1053936877918928940) (lf 7315431437) (lf 7315431437)) (node (lf 136354878750920) (lf 9371999954911015813216) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1433745) (lf 3457387) (lf 7969876227838769135638) (lf 1433745)) (node (lf 11215908654132681310224) (lf 8264961085922410414108) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 9371927874227233570870) (lf 119311307530437) (lf 119311307530437)) (node (lf 1712305) (lf 1130511268944838682) (lf 1712305) (lf 1712305))) (node (node (lf 12215050386) (lf 1008900880973791243) (lf 828755800930730020) (lf 12215050386)) (node (lf 96114251527134608588390430) (lf 9371999917527620468764) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 104576584825607806998102042) (lf 136355146301546) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056411) (lf 1130517867491098672) (lf 2056411) (lf 2056411))) (node (node (lf 53330676293657) (lf 954848888546885656) (lf 7969903260431649685546) (lf 53330676293657)) (node (lf 1630279) (lf 1026940568519524392) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 1053958868151484500) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408153) (lf 7305604284502109274124) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3539277) (lf 7453232284685629177876) (lf 2483200005)) (node (lf 11068532859376786243596) (lf 1008926169741606936) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100949364644900102929465414) (lf 9371972904725949218860) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224435015574619766954) (lf 1130493675819008012) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1187981) (lf 3424633) (lf 7969732114849716273178) (lf 1187981)) (node (lf 3422855189) (lf 7379562406379015110684) (lf 3422855189) (lf 3422855189)) (node (lf 65426780905495) (lf 119859653066816) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007251) (lf 108859906113568) (lf 2007251) (lf 2007251))) (node (node (lf 120407060603027) (lf 14630871130) (lf 999900283352629284) (lf 120407060603027)) (node (lf 35738356162593) (lf 900819985864507432) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321749) (lf 1026926274868330560) (lf 6510321749) (lf 6510321749)) (node (lf 69826975227967) (lf 1130514569895690302) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 15235063971) (lf 128649974317080) (lf 8781541988576371720240) (lf 15235063971)) (node (lf 48933703852103) (lf 1117021358502264872) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772475619) (lf 9150611997831264501844) (lf 15772475619) (lf 15772475619)) (node (lf 3326241) (lf 7453223273088327909388) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1179780) (lf 3490135) (lf 8191246162823429537812) (lf 1179780)) (node (lf 8707709976289488486540) (lf 1144042956669141016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223377) (lf 8043645207327418089526) (lf 6510223377) (lf 6510223377)) (node (lf 69826438324327) (lf 1130496974890811412) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 3408255) (lf 101166075904032) (lf 10403111059)) (node (lf 105015777091735) (lf 8043735265026314502172) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 14227783764) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523817079) (lf 1130517866685792292) (lf 8523817079) (lf 8523817079))) (node (node (lf 103914386186389) (lf 1053952273296474184) (lf 7453250308979743342630) (lf 103914386186389)) (node (lf 5033746499) (lf 15301640232) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701911) (lf 9150639008433912496192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3219847) (lf 1130534362313244752) (lf 3219847) (lf 3219847))) (node (node (lf 94569074278532) (lf 954863182198259736) (lf 936857586492899398) (lf 94569074278532)) (node (lf 14027399365) (lf 123156845821996) (lf 14027399365) (lf 14027399365)) (node (lf 15906676901) (lf 1117015860944044118) (lf 15906676901) (lf 15906676901)) (node (lf 3309867) (lf 855785093665898508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 7453250300183650320406) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 7084324429206577840156) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 8486457137089800208438) (lf 14295916739) (lf 14295916739)) (node (lf 17114718415) (lf 101165137092630) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108525670533) (lf 136348770959384) (lf 114361557975072) (lf 117108525670533)) (node (lf 12886417590) (lf 8486484144393913319452) (lf 12886417590) (lf 12886417590)) (node (lf 123159866671304) (lf 126458467762266) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050661371723958) (lf 1130534359494672422) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 4228112411) (lf 1026940568519524363) (lf 7969885243834116915238) (lf 4228112411)) (node (lf 5704851525) (lf 116554004594728) (lf 5704851525) (lf 5704851525)) (node (lf 1008928926708908190) (lf 9150566955237920948296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162383) (lf 7969660049559096819724) (lf 3162383) (lf 3162383))) (node (node (lf 126455515504802) (lf 17046683672) (lf 8191327250706466537534) (lf 126455515504802)) (node (lf 129207314768067) (lf 8043681230626878980140) (lf 129207314768067) (lf 129207314768067)) (node (lf 16577781959) (lf 8634103167064992415834) (lf 16577781959) (lf 16577781959)) (node (lf 3506485) (lf 7674755338759085572108) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 891794094777696276) (lf 1597573)) (node (lf 1053936882281627786) (lf 1026937269984591896) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249124504285802430476) (lf 8412697176895033917484) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 61030076801099) (lf 9371999957110039068772) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695883) (lf 3260783) (lf 7969903249436533407766) (lf 1695883)) (node (lf 106114751766673) (lf 9150404801462079504412) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237781) (lf 9150593966940080570422) (lf 121510599237781) (lf 121510599237781)) (node (lf 974931) (lf 1130525562596212762) (lf 974931) (lf 974931))) (node (node (lf 48929945346069) (lf 1053936880133685292) (lf 8191120070829955956772) (lf 48929945346069)) (node (lf 140200686117047) (lf 864785690750451752) (lf 140200686117047) (lf 140200686117047)) (node (lf 122610245001371) (lf 8043681241621995257920) (lf 122610245001371) (lf 122610245001371)) (node (lf 208915397443676) (lf 138001461477438) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 87046201075363972919787536) (lf 1026906483658555416) (lf 8781623050071129653290) (lf 87046201075363972919787536)) (node (lf 98530627489893313900199942) (lf 1026943867054456872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958095064) (lf 8412697198885266473044) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244315) (lf 8191048000041778364428) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1220741) (lf 3260753) (lf 7453250299084138692628) (lf 1220741)) (node (lf 130304007577771) (lf 1144034160575987736) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 9372062976718496792620) (lf 16040730831) (lf 16040730831)) (node (lf 893035) (lf 134702523580428) (lf 893035) (lf 893035))) (node (node (lf 1712273) (lf 3539321) (lf 7453250302382673575962) (lf 1712273)) (node (lf 20669825044) (lf 8486367050803601473564) (lf 20669825044) (lf 20669825044)) (node (lf 103367511432038939215052822) (lf 128655746220096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023603) (lf 134704133701664) (lf 2023603) (lf 2023603))) (node (node (lf 981870491076804746) (lf 15301640203) (lf 7674728330355460833316) (lf 981870491076804746)) (node (lf 106115691421881) (lf 1008906378532012072) (lf 106115691421881) (lf 106115691421881)) (node (lf 6241820701) (lf 8265123235300205346880) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902398014) (lf 891820486613844036) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013887651) (lf 900814488306286616) (lf 8191327243009885143088) (lf 12013887651)) (node (lf 1477229061658452038) (lf 7379517379178834346028) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 15772442787) (lf 9371981933915436531796) (lf 15772442787) (lf 15772442787)) (node (lf 3260711) (lf 7453232280287582666764) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1638544) (lf 3359067) (lf 7969930269934786052116) (lf 1638544)) (node (lf 3288719403) (lf 900805692213231644) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 900819986804178998) (lf 15101206735) (lf 15101206735)) (node (lf 69826438291535) (lf 1103489670777962516) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161240211) (lf 3539327) (lf 101166210138144) (lf 14161240211)) (node (lf 105015642841255) (lf 8634031075386093895708) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972287513) (lf 126458065109076) (lf 48933972287513) (lf 48933972287513)) (node (lf 8523800679) (lf 1130496976098770982) (lf 8523800679) (lf 8523800679))) (node (node (lf 846763051944411276) (lf 1008922871206674443) (lf 882806693175001126) (lf 846763051944411276)) (node (lf 13624713411) (lf 17046683688) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451407) (lf 8265096218100487585864) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293443) (lf 5682263784414951669772) (lf 3293443) (lf 3293443))) (node (node (lf 1026915284114751620) (lf 1053942375476805656) (lf 936859785516154954) (lf 1026915284114751620)) (node (lf 14564335817) (lf 136350985551916) (lf 14564335817) (lf 14564335817)) (node (lf 61029808365607) (lf 1117018059967332438) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440941) (lf 936849886958714892) (lf 3440941) (lf 3440941)))) (node (node (node (lf 702640716170477700) (lf 3375461) (lf 7969786155846221561878) (lf 702640716170477700)) (node (lf 16040452267) (lf 8043555121041219354652) (lf 16040452267) (lf 16040452267)) (node (lf 981901281160872082) (lf 981884780365398070) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140203773485263) (lf 1130514567211335702) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954848892909928580) (lf 954848892238331932) (lf 972881979022753824) (lf 954848892909928580)) (node (lf 136352328261814) (lf 8412724189696705167388) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454554312) (lf 125359358771296) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 206716307161176) (lf 1130511270018580522) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375858207) (lf 1144034160575987723) (lf 8781559997477323096102) (lf 6375858207)) (node (lf 6778691653) (lf 1035944469373550632) (lf 6778691653) (lf 6778691653)) (node (lf 1144036915530023070) (lf 8634103157169387765832) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293455) (lf 6272568601973985820684) (lf 3293455) (lf 3293455))) (node (node (lf 26940786663461) (lf 1008911876090232856) (lf 7969903274725300846660) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 9150485875051465343020) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407143297191) (lf 9150621008329054142554) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522871) (lf 7969930265536739541004) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 8191029990041315360788) (lf 548869)) (node (lf 1400875) (lf 109956934729752) (lf 8781623065464292442182) (lf 1400875)) (node (lf 6241738821) (lf 8486457131592242069548) (lf 6241738821) (lf 6241738821)) (node (lf 2040039) (lf 8634103170363527299168) (lf 2040039) (lf 2040039))) (node (node (lf 385041) (lf 3539301) (lf 909828289865531414) (lf 385041)) (node (lf 1450033) (lf 9150359765465805717532) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 1116992771199778870) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040960177) (lf 137999044313114) (lf 16040960177) (lf 16040960177))) (node (node (lf 47832447000599) (lf 94560953106443) (lf 972888576092618784) (lf 47832447000599)) (node (lf 105565801250972) (lf 8486529180390187106332) (lf 105565801250972) (lf 105565801250972)) (node (lf 52232909905947) (lf 126459138850916) (lf 52232909905947) (lf 52232909905947)) (node (lf 1121531563521802424) (lf 1130525563669954602) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14966579351) (lf 1117018061242564708) (lf 7969786166841337839658) (lf 14966579351)) (node (lf 125908377182341) (lf 123151745466408) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 9150639012831959007304) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277077) (lf 8191029985643268849676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3490121) (lf 7231862348601457147924) (lf 1597587)) (node (lf 24741897609229) (lf 119852807929880) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 8412724198492798189612) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962059) (lf 666609718919331852) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 3359091) (lf 882790193923620890) (lf 1187857)) (node (lf 1466419) (lf 119857237147676) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 8634112154473037873206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811091) (lf 137999849668640) (lf 811091) (lf 811091))) (node (node (lf 1261056276323049492) (lf 100061329932299) (lf 7969786163542802956324) (lf 1261056276323049492)) (node (lf 864796144030826654) (lf 1008900880973791272) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224362949183415074970) (lf 954868679890862144) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2007261) (lf 134704671424600) (lf 2007261) (lf 2007261))) (node (node (lf 3422871587) (lf 327704) (lf 972878686393663536) (lf 3422871587)) (node (lf 1035941177416278210) (lf 1035953265466703912) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 6913040483) (lf 8412724220483030745172) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 882782497342226444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 891813891221798932) (lf 13221601413)) (node (lf 103915728511141) (lf 1144037459110920216) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 125356540198966) (lf 16040714439) (lf 16040714439)) (node (lf 1941739) (lf 1130534357749841932) (lf 1941739) (lf 1941739))) (node (node (lf 5570207763) (lf 3416479) (lf 7453376403172240179226) (lf 5570207763)) (node (lf 65425170161703) (lf 900805693153017884) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106603545) (lf 119860189937736) (lf 48934106603545) (lf 48934106603545)) (node (lf 1859763) (lf 130850138996768) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 16643981323) (lf 7969903257133114802212) (lf 15944730714125)) (node (lf 106115624304816) (lf 1144014369366392872) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101305045) (lf 8412724209487914467392) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678942) (lf 1130534361642156102) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528357437477) (lf 1026915279751708696) (lf 972881985465417790) (lf 55528357437477)) (node (lf 13490512069) (lf 8633895976193365557292) (lf 13490512069) (lf 13490512069)) (node (lf 1603340847750594628) (lf 1026940568519524438) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3424553) (lf 7453250294686092181516) (lf 3424553) (lf 3424553)))) (node (node (node (lf 614411) (lf 3539291) (lf 747680004065984534) (lf 614411)) (node (lf 4228243499) (lf 1026906483658653724) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 8633977046484216512566) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13503584176538181550126) (lf 1130488178931875862) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1946361877) (lf 116553869885451) (lf 909823886718533664) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 1026906483659030556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 15033172054) (lf 66526426767385) (lf 66526426767385)) (node (lf 7986667575) (lf 1130507971215212582) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282651824268) (lf 123151745466379) (lf 999900283486847014) (lf 990895282651824268)) (node (lf 15235342531) (lf 1053947873035026472) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862875) (lf 9371900862525073948744) (lf 140202833862875) (lf 140202833862875)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567))) (node (node (lf 56628540153895) (lf 704536) (lf 1071975470918910040) (lf 56628540153895)) (node (lf 7181393995) (lf 8265006130714777223212) (lf 7181393995) (lf 7181393995)) (node (lf 13208400238163494748198) (lf 1117021358502264918) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211569) (lf 7305793435686459179020) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 7305604288900155785236) (lf 286739)) (node (lf 10994736874783047434250) (lf 1035937872303685656) (lf 8781623070961850581072) (lf 10994736874783047434250)) (node (lf 7315480589) (lf 981879282807259180) (lf 7315480589) (lf 7315480589)) (node (lf 1876169) (lf 9150621011627589025888) (lf 1876169) (lf 1876169))) (node (node (lf 81605370723245044590002182) (lf 3359083) (lf 1071957876451164182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 7822239228152575868956) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544182333624451366932) (lf 8486484158687564480566) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941713) (lf 1130500273828397082) (lf 1941713) (lf 1941713))) (node (node (lf 84023517546408279781031942) (lf 11543085067) (lf 1071975465952673824) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 8634112140179386712092) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357961242) (lf 128658296356966) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007707) (lf 1130512369932877872) (lf 1007707) (lf 1007707))) (node (node (lf 53328528777233) (lf 819740897712504856) (lf 7453367404769078444074) (lf 53328528777233)) (node (lf 8412670170696942895236) (lf 136347495612456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 1008922871206690900) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 828747003226963980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 7969732111551181389844) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 128649974693912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 8486529189186280128556) (lf 6375989319) (lf 6375989319)) (node (lf 9224444023324234498250) (lf 76974068596748) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 3288604689) (lf 3252619) (lf 972862187813208090) (lf 3288604689)) (node (lf 12282388643) (lf 128653330300956) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 109964048269376) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 12349038624) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033204142090) (lf 14227767307) (lf 909828290805055524) (lf 10404368998033204142090)) (node (lf 9371810785588483047582) (lf 1116987273641295912) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6241869909) (lf 9150539929242110165056) (lf 6241869909) (lf 6241869909)) (node (lf 1810621) (lf 138004682702958) (lf 1810621) (lf 1810621))) (node (node (lf 11208532131) (lf 119852807553048) (lf 7453367408067613327408) (lf 11208532131)) (node (lf 1646665) (lf 1053968763756265512) (lf 1646665) (lf 1646665)) (node (lf 15772459235) (lf 9371954912317672259668) (lf 15772459235) (lf 15772459235)) (node (lf 3211553) (lf 972854491231813644) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3359063) (lf 7453367392674450538516) (lf 188423)) (node (lf 6936768500368374268044) (lf 1053968763756265496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223439) (lf 139650191573046) (lf 6510223439) (lf 6510223439)) (node (lf 1941677) (lf 1103472078591655956) (lf 1941677) (lf 1941677))) (node (node (lf 10403094675) (lf 3539325) (lf 8191264180520473935898) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 9150485866255372320796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 128656283091016) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007269) (lf 138001058660388) (lf 2007269) (lf 2007269))) (node (node (lf 10478164980977407000588) (lf 109960491614280) (lf 8191327236412815376420) (lf 10478164980977407000588)) (node (lf 4765294659) (lf 704552) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 8634103152771341254720) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 1103500669920936016) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6778298373) (lf 1144008871808172056) (lf 972885284000301124) (lf 6778298373)) (node (lf 14564270279) (lf 116559775957036) (lf 14564270279) (lf 14564270279)) (node (lf 1603340847750348836) (lf 1144034160575987798) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3195179) (lf 828759097855049740) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1663115) (lf 3342687) (lf 828753600967917590) (lf 1663115)) (node (lf 7449600047) (lf 1144000075715117084) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 8043735279319965663286) (lf 6107619411) (lf 6107619411)) (node (lf 16040943823) (lf 1130494776001740822) (lf 16040943823) (lf 16040943823))) (node (node (lf 5704491029) (lf 125351036649479) (lf 107764488110112) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 1144000075715493916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762026697) (lf 16643981398) (lf 136903762026697) (lf 136903762026697)) (node (lf 17114783975) (lf 972868787232243750) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128799) (lf 139646433148939) (lf 7453367402570055188518) (lf 4228128799)) (node (lf 46734143692867) (lf 1026930672914726952) (lf 46734143692867) (lf 46734143692867)) (node (lf 140202699612367) (lf 1053952271081717832) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244301) (lf 7305577262904345001996) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952419553286) (lf 15435874328) (lf 8781541996272953114686) (lf 88859811120685952419553286)) (node (lf 120410416439491) (lf 9150449846254446313516) (lf 120410416439491) (lf 120410416439491)) (node (lf 16577847527) (lf 8634085152666482901082) (lf 16577847527) (lf 16577847527)) (node (lf 3391797) (lf 7969885229540465754124) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 738671705165398036) (lf 1138821)) (node (lf 783720904639398026) (lf 116554004594712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124504285802479684) (lf 1116987273641639980) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1925227) (lf 9372063005305799114848) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 3539307) (lf 7969885235038023893014) (lf 1695889)) (node (lf 106114751783085) (lf 8412535038512355262492) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785989) (lf 8412724203990356328502) (lf 121510330785989) (lf 121510330785989)) (node (lf 130857723101360) (lf 1130512368456482842) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12215107735) (lf 1026915279751708683) (lf 7453250307880231714852) (lf 12215107735)) (node (lf 11732696719070564040734) (lf 9372062967922403770396) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610379350219) (lf 139653681234026) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007725) (lf 1103500667773452336) (lf 1007725) (lf 1007725))) (node (node (lf 87045020344130017658339344) (lf 85767678558232) (lf 8191264189316566958122) (lf 87045020344130017658339344)) (node (lf 56629748359235) (lf 1035947767908483112) (lf 56629748359235) (lf 56629748359235)) (node (lf 123710025212113) (lf 1117009263874195540) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490073) (lf 7453178237092054122508) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 7674593213570546450452) (lf 4630683653)) (node (lf 97318390292645) (lf 1026940568519524376) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 9371981911925203976236) (lf 14027448523) (lf 14027448523)) (node (lf 9224444022773874507946) (lf 1130494775330652172) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 11879456909) (lf 3449251) (lf 828753601236353050) (lf 11879456909)) (node (lf 20669939748) (lf 7822284264148849655836) (lf 20669939748) (lf 20669939748)) (node (lf 103367511432038939215151174) (lf 123158187999296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 138001997414432) (lf 2056439) (lf 2056439))) (node (node (lf 711654513434574986) (lf 15033171975) (lf 1071957877390688292) (lf 711654513434574986)) (node (lf 175926223028272) (lf 954863182198259752) (lf 175926223028272) (lf 175926223028272)) (node (lf 794717) (lf 1035933474257289280) (lf 794717) (lf 794717)) (node (lf 69826438225983) (lf 1130517868430622782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11476983971) (lf 139646432772120) (lf 7674755358550294872112) (lf 11476983971)) (node (lf 48933703852101) (lf 1144042956669141032) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007363) (lf 9371972926716181774420) (lf 15504007363) (lf 15504007363)) (node (lf 3162407) (lf 7969732107153134878732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13422952580) (lf 3539287) (lf 7674755343157132083220) (lf 13422952580)) (node (lf 8707709974640019669132) (lf 774704900767809564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502259728) (lf 8633941017687197483062) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 61030076833871) (lf 134702523645972) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013723795) (lf 3441023) (lf 909817289648668704) (lf 12013723795)) (node (lf 135802505339063) (lf 8265096193911231774748) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769429) (lf 119860995244116) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 1103500666968145956) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186381) (lf 1117002668079775816) (lf 828759099599880230) (lf 103914386186381)) (node (lf 5570617411) (lf 15435874344) (lf 5570617411) (lf 5570617411)) (node (lf 53332690001951) (lf 9371999937318829768768) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227907) (lf 1103503968992739416) (lf 3227907) (lf 3227907))) (node (node (lf 125355869642914) (lf 100061329932312) (lf 972886383511928902) (lf 125355869642914)) (node (lf 14564270277) (lf 125355869110316) (lf 14564270277) (lf 14564270277)) (node (lf 15369543845) (lf 1144037459110920278) (lf 15369543845) (lf 15369543845)) (node (lf 3326251) (lf 882806691430170636) (lf 3326251) (lf 3326251)))) (node (node (node (lf 95118293082253) (lf 3490145) (lf 7231916392896497319958) (lf 95118293082253)) (node (lf 16040468655) (lf 7379472334386467536924) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 8634031089679745056822) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 138001058545686) (lf 17114718383) (lf 17114718383))) (node (node (lf 85771907383428) (lf 85764591550471) (lf 118759604551712) (lf 85771907383428)) (node (lf 136352328261814) (lf 8634058096983858167836) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007636) (lf 128657491050586) (lf 136354476007636) (lf 136354476007636)) (node (lf 2039929) (lf 1130500274902138922) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 1026940571136852058) (lf 8781541983078813581350) (lf 6375596059)) (node (lf 6778593349) (lf 981901273039798312) (lf 6778593349) (lf 6778593349)) (node (lf 1144037465621479582) (lf 8412724213885960978504) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211535) (lf 8191020978444014092300) (lf 3211535) (lf 3211535))) (node (node (lf 126456052375714) (lf 954868679756480536) (lf 7674737355146901635140) (lf 126456052375714)) (node (lf 981897982089117834) (lf 8265042159511796252716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15503777959) (lf 9150612001129799385178) (lf 15503777959) (lf 15503777959)) (node (lf 3522869) (lf 7969903243938975268876) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 909808493555613716) (lf 1204363)) (node (lf 1053937981793255562) (lf 1035944469373550616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 8486484153190006341676) (lf 1695823) (lf 1695823)) (node (lf 61030076801067) (lf 9371999958209550696550) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433759) (lf 3285391) (lf 7969930271034297679894) (lf 1433759)) (node (lf 12953460909) (lf 105563585773596) (lf 12953460909) (lf 12953460909)) (node (lf 119311307415701) (lf 8486529194683838267446) (lf 119311307415701) (lf 119311307415701)) (node (lf 974899) (lf 1130534358689366042) (lf 974899) (lf 974899))) (node (node (lf 48930482233367) (lf 1116987274916986924) (lf 828759099465662500) (lf 48930482233367)) (node (lf 140200686117039) (lf 900814488306286632) (lf 140200686117039) (lf 140200686117039)) (node (lf 120410684874907) (lf 8265042170506912530496) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056429) (lf 134703329247300) (lf 2056429) (lf 2056429))) (node (node (lf 1335331) (lf 1035913683047514136) (lf 855785096081817648) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1035951066443415592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958095056) (lf 8486484175180238897236) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277083) (lf 8781343810401557757964) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3293521) (lf 7969759133148945661972) (lf 1351813)) (node (lf 103915460059301) (lf 1026943867054456856) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 105565330604086) (lf 13893198023) (lf 13893198023)) (node (lf 7315742765) (lf 1130507969470382092) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027202705) (lf 3187075) (lf 7453277323980437848090) (lf 14027202705)) (node (lf 1499191) (lf 8633941003393546321948) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 136352327729216) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 138002668584992) (lf 2056419) (lf 2056419))) (node (node (lf 981871590588432522) (lf 15435874315) (lf 7969876235535350530084) (lf 981871590588432522)) (node (lf 106115691421873) (lf 1026920777309929512) (lf 106115691421873) (lf 106115691421873)) (node (lf 761885) (lf 8412697187890150195264) (lf 761885) (lf 761885)) (node (lf 140204310388959) (lf 1103500669115629636) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15235113123) (lf 954857684640038936) (lf 8781623053369664536624) (lf 15235113123)) (node (lf 1477229061658452036) (lf 7822239236948668891180) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 8634112179769926238370) (lf 9150639019429028773972) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309863) (lf 8191102043237306908684) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3391835) (lf 8191327227616722354196) (lf 1138699)) (node (lf 3288719399) (lf 954848888546983964) (lf 3288719399) (lf 3288719399)) (node (lf 15101206729) (lf 8043681236124437119030) (lf 15101206729) (lf 15101206729)) (node (lf 69826438291503) (lf 1103500665894404116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 196615) (lf 909818389160312864) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 9150539909450900865052) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 128657088397396) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800663) (lf 1130500274633703462) (lf 8523800663) (lf 8523800663))) (node (node (lf 990878240020267148) (lf 1053958868151468043) (lf 891813892429758502) (lf 990878240020267148)) (node (lf 14161584323) (lf 954868679756480552) (lf 14161584323) (lf 14161584323)) (node (lf 105784551419033653416149022) (lf 8412670170690432434248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3318163) (lf 666609712812425228) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642884) (lf 1116992771199516696) (lf 972888582535184458) (lf 125355869642884)) (node (lf 14564335817) (lf 139649520484396) (lf 14564335817) (lf 14564335817)) (node (lf 56631493189671) (lf 1144039658134208598) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457325) (lf 972878683977744396) (lf 3457325) (lf 3457325)))) (node (node (node (lf 774698310208405636) (lf 3391845) (lf 8781442895090918227990) (lf 774698310208405636)) (node (lf 12819226791) (lf 8264916049926136627228) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1008906378532274230) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 1130517865746268182) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 116558702747780) (lf 85767678558219) (lf 909834881834975264) (lf 116558702747780)) (node (lf 16644571321) (lf 8486511165991677591580) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 126458870415456) (lf 1794139) (lf 1794139)) (node (lf 25233924184) (lf 1130512369530224682) (lf 25233924184) (lf 25233924184))) (node (node (lf 10671579287) (lf 1026943867054456843) (lf 7969930279830390702118) (lf 10671579287)) (node (lf 117111478853827) (lf 1053958868151468072) (lf 117111478853827) (lf 117111478853827)) (node (lf 1843297) (lf 9150611991234194735176) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 6493929530858903093260) (lf 3326223) (lf 3326223))) (node (node (lf 1333091880732508196) (lf 1026926274868150296) (lf 7969930296323065118788) (lf 1333091880732508196)) (node (lf 8634058124478159274122) (lf 9371846803936382615596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076870067985174806694) (lf 9371981937213971415130) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211583) (lf 8781623033578455236620) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p39297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10cc047533d85a607ca99cc89f0f3d4ba6391871101264ba2998c65516ad4c9638981b7043d4c6e19981968eab1d5499c9312a60f097c0288711011e4c043bc83330eb20ca43dd82bf03d501f6034807c9ccb05cc08449138c0a076a3aac75501324c6a3aace4712264cec76480a904ea0184391871f267a3c2412b9331263606240c281811eb23a1474f81450eaa046c73247558192013c97b9307264a023c1328ef503e60afc084878b0eaa1e6c095531b92264cec13a871126353996732804924e54cc6489933b04ea1c44998931ba6360cb2998ce4712263b24012931f1d3e051499e8f090e461c7c12b81af1dea0994028802901524c1c03087150e2602840c4818507fe3d647428f4d25ee03242849330a67f23043cd533d9c8e244c99d8ec901524c1c13a806104421c543898711046e087c76d8025005200c498f8e9f028a01d43b587510f324cf419680a1031206141ff8f591d0a3d34064850902594cf6489931b26771c8c38f871304aa0964036827b26694ce648987230e3e1c4c388809101260254196829d016a095499bc259266b06c410f5333888215f240ac8bf10294cc6096808f0f363cbe46087769227244c797532f8f5a0662992c0c9009e4c92996c333083e065c97ec08f25fa1eb2995c71525f701ac09d52f9a5f205140348e4692271c4497d89131e360d04196932981260a92489d3191e12244c1118edb044a4c8c72353278192023c992c7750eee1de43a887550eb21eb43cd878d033204b42a8810aa6470114990c0b500a94c7e0c092d2a61f033408852fb812a4c64784891304ea3c6c1118edb044a391c3dec04500a91e3e3c7889f0f794bae3d7878391821e0a489d30f1e5e0d0478d891316364bac38881d71db607f477a92fb05a60cc2987c9130e224bec1964913a61e244a97dcb1b25d609fc13a8ef51e3607f40eb8eda92271c544898713012606240c281811eb23a1497d8f4d24da3d1c2598c0ea63b234c453531b86823cba98cc71303bf01b40ef531781623d52926c06f24994c563af87bea61f1c543898099014206240c08f591d3e1424987531380760152988c8d51123231c448530f87f63d32986c2d502214c2e3df808f0ebe1df209fc715027d077e13d821a83af075c00d81dea6130f6402d530782d21c540b5816d1d3e3a14982c06b027d4c0e0d281ea827f035409f5301851e4bfe04787e525fb22fc3ba52fb9d3e3b2497c87230e421c542848a7d02c60584021807ea5f305040a181451cca391c021807aa5ef1c54389842f08564bd67a3926d1e994bce38892f18126025419852ef8c22016a975c60f25d54bb62a7859ea5d74b9c02d52e986960cb2973c71f0d7e1ac401f80410bb14b9605d92e380820162970c6d50e76489e91386f8a5bf0d6c1d452dd803a4b6e01481d4a5b3010491e52d78dba1cec3b4c8d10ed2230e461871ca5ab270426789bca5a71c54968c06b027d4b3e222857ca4531b54914432b888a166a194c32b013e0ca2966c7130e220a0c34180a106591ff633987488ecf1d9c3fe41b9837206ec3654765891a212c37e876511754a7e29b929ea59714e40c68590a5931b5c37c52c78daa4a92962c2b9258722cc3f7c8c70fdd4b0645986fca57f21d43b1c763116a1be295ec8b50ec6203419b52bb850e0cda95cc6e3073212da95bc44d0d2d4ad637686cd05e61c1a959d25100554ac6370873ca55f065419c47f991a61fe2956c6470e614aae2c792a9908a231c43952a783220ce2952c70b0e794a8e3b1880ca543234446987eca4a70ae43f8c71d24a61fc294fc4530b1d22ae08382cc90bb22ac3564847916e211a3d2c85d11a61e9294ec7110dd21d2294dc7f5024e1e5e3b28796a5330d0434b872b0e0a168a94bc843252b234c42e5293896e210c427c8d3109d16fe2df86caa5231ea4947c8b70fe14a36151829b01494a2e34287308b7f009401385bea5131b9c2669287820e12e2942c3030e614a0e13d8216a50309e410c527f8df2163c93ec8b5116e21d293dc6e1061e0b2a93cc4c324ef11ac24552758032009c1c5527381760152938c3e300b549be06880f6a47f0d8c91f526d80de10fc1b183fea4d7033407b526981ee00940ed5267852249963db9263917e1f92930c093012e15d292fc711000f0c043984001800e000c0008423076a12bc1ce810b24bb206c92dc89f0f1d17ae1d385eb0bea1b2a92cc09d0055495e2e792558e3a2204929c8b7119149460d981b50d95493e21f83a4a49b11041ff524b8dd215ca82ac4490149401e82f9007095e4152924c3e100b1491e36686e90e0d491638887131a2d490e05d8058a48322fc41c523f80de10fc1fb523b8b2e1cc22bbc06f06ba48ea2b9c577014215ca91ec0bd07aa015a91dc43707ed48e621c83cb074948de298870f07ce18f491ac50d0e3a2174919c8d3118548c613e821aa45f06dc10b522d8df61724915c8b310ff231c43f42318e1e14c432282310e3a1f7c45288ca88b3116423080a4a4531bec39d92279162489646988d0a4471b6426986fca443037409c521f8db61bf290ec47508ee00aa90dc69f056d48660db827903f5485e296870f0aa211bc2864d1f8992114c9084d1b9a36132c2678d1e9a37346c2708d32a42b485462e84e118fd485626584cf18c1484e69c8d4b0992348a908c3990771) (ReplayFast.packedGroup 6 0x4b9e391872102ca4dac990413b9d22038409d93a10e464ebc07393951d1207249738e8f03fa3a2c1698346a5cf1c8c39087130176058402a92e716114e5674880e1272a4e929d7c71313e14eb60db8279043d4e9639193a524e60d1a9d5c8b327514e9607087230e421ac438986c1009a0114253816527474e8c07380ed15b94e8e51080ef13414c962bf8572a63f21b43ae530784e607ca97ec6fb25e71c7445988c711891f2645287c8a48b006401d816702793a7697e819a9ccf227c3bd4e4981264d424a2c0cd022904ee4a2813b1cce392474e8e77830e045a724c7150e2633dc9d59244827704fc4a287150e2633dc922813b24c64e6418487230e42392406792d3068e060c74187370aa63a14680868d0b3d39264a2813f0e421ac43608e4909464bcc17d8e76a5e71c543898cf7248a1c442768ced0ae64c1a724c71319be04fc4a28e490e2603b44f8527d88da137c29787649cb749f42c849458e26312c4f8810719d904ee389813b27463a4c4a28e5b274a27c24a2c7150e2633dc92280cf25a6060c9d58f3882771c4c9d0894502764c7c38987230e42392c0b08aaf01ce27c209dc7230e3e393474893ad1d1e4bcc74481c503fa04ec745825104fe4c92979d2f3009201529d6c71106820ca29d5c55b19d94ea636a86fa90bf231c42f531fa63e4bcc9d3c01900a94e567258e870236399c01f9394a74b046c75952bfa57e164245ac8b711691df63be808ea7473a4c09f8e78a7431c4c5ac539f88be168a9cec57d0876168a73bce77027e3a42422c8c710894e6e08d82b8a72f087c77d52638e264e5c92247cd8f9a498c14753998e2632f29cbc30f18951cf636f85550e794e4679a842d1e754d7e035871326bd4df60c08330a6bf087410d8025013e4b4a09fc17f027d234646988d1258d395674686211d31394e01f935e8ea310f4052413b850e04ec3a882831caa394c736c03d26bd394e1418e6d0e461c8438a871102c2394c16992f3066207cc04c8189003601ec481898d151229f45388a7b020e4c1e2ad8e829ca71c8c39081611cde3a9c7458e530236050c4c64e6d8e22061416a83309cab0a1c3a88283263e00649af4e51816a4db2726c0cf263d240e4818e4d1c52050c7164e4d8292051472549039c9a3a1c0a38e30827704ec9c8828326320a1c39187210d621b049af8019007600f401f804112064c7c9868163094e02bc4dc8e51268607f472a4e519ca2046c7364e55a6324c1c52b8b2101d239529afc7110e26015402d80970c121a0a986c18526194d5e388871326ae1a0a983c28304be01443888713034a4c1c20f86830bb6499c9af413ba7220a0c39187210e2a1c440b4833105aa4df403592d302760064067932102cd4e5616a92f300a94df69be8e6702d639aa9c8c28727214e4e0478f2f0f9d3b2e45f87cc9c6b3b2c71a8e38a7231c7c9c7d3870d2d4e2e01f9270a70f02f477cc3e100b93bc638a87131e0249b477f4ee9834a17840f847bb915e1eea765c22b044a3b2a481c7230e42006401d803f007a4c7c99d8e3102c63a8c7268e87028e08ac0fe8a568f7b06143acc2d5022d1d463aa82630f7a1c447748ef10eb2061416a832906620ccc04d80a304f63b74088813f1d163a9c0b5938b0e461c8438a87130e22009c06683ff1ca6058477581430c42240c57b808f0a121dd477987510af21eb42bf819a8eb31ef47788ee91cde1d640b68ea69de31c4c02f806300ca3a2c76e81811df13ba605393868eb31ef4737804f0eaa4e2c131808f0eea1de43a887590f5a1e349c78edd1d4e3ba408d811f1ca63bc49c2c03d24e13ba69c2804f0e2a1c4c388810902160afc1948333033a15fc2b98ef3096615442aa8ee91c0649b43108eeaa71f1c4c036827b0436087c99d938d80364c829c5c7150e2610b42188eeb24da3ba29c4c04f011e4d24087538781564c4c71b53858182032498f8e8aa707028419843fb80de0fea9c0c2b725874b0c37d537f80d201fa9bec16d02e63a1a71ac2231c694dee77585e11e811db6460876ca5ff4bfc14852338d5a1c7491988a6a6f31da439e53779e864dc47a9531d8d5a4c7443e537591821f3a9a3d3470f754dce028935ea6e31114785536f815608ac148536d80d200ec03d405780ae4dae391872126d300ec01e8164a68310dc9a05367885a10c47a053658ef2023a9b1c8af10314d8602880531dd14d7e0d281eca68301a438a871307f53cb61aa84b307453c2e38a87110af93be6969827b004a087a758c7150e2610b42188f1324da3c3a09fc06b027d39669368f448f7b1ef499d931926823be43aa934104fe1c8c38880651e160d2c194832d057e0b8404981690312060473b8eb11e5a046c02a803d1cb14d760649344a6b700fc92453598166109c3f55357883e1faa9aac075051e1db49a9c8c10fcd3c2e9a08f0aa6a300f402a534f80de10dc052534184fe0b4c979933d83e64ba600d80548f7b09fc9a081af267a4d0413f92e90f794d369a4808ea68b4d14047534b915e1e32796c2631cee3ac4748804f019202bc0848f2d26931e349a3c8af0ef14d163bd925b02111fae047877d05261d7e3af87eaa687018c0328e8ca68309fc391871126820cb419882d306951e2645f8788a68309fc034932501261c8c38f8251007601fa993c04f264d3cb673b8f2d009e)) (q (ReplayFast.packedGroup 6 0x23043bb808f01623a9c2f08eb6a7ff107c77a8ec9034a02c4047877711821f3c1f3820e8897112c1ca843927fe3cd4a118f4aa7ff1c842cf841f28ae50dc79c8ef31eb23b147a993ff00a2519e05893c3a78606aaa1bc7150e261424a1b94451d66187c2c486211bdd511638a9449288950fe7a480b11d75500e78486bf0d6e3bfc2ff946b28050f26780947b1e1210b476e805101763a34a2b93431d5250fc1e4808f28bb02a49898e389bff00ec92143c98e2a1c442be877b113e21ac7548f09085a02ec76e8efb1e0e1cdc28485610b1237fc1e4543f9d523c04784842d1dba0144a2b86bf0d6e50fc04780b11e06519c21d843928d63c1c2ff9402a87f3c242168edd00a202ec3bc88af103250fc783945d08760d54a358f03073e3bf61d783b125c63bf2a1fc77711821e6ca1f8efaa8fb029400f8112a8f71a347818f010802101477e8e3900824c82a2bd45704ce09947735457a8ae3beaa3cc3af00b950fe284943e8f0f227c3c3547788924d1aa3ac57d1e9551ce19a8196a8db51b474254719e263bdc3108f1aa81717cc0fa53eba7d6502c77b546f80ca4e22225c695089551b63108e70a8d73c242f08edca8af09ac76e53f59dce187c38a86bf0d6e1c4c2ff8f330bc237ea6ffc7150d7e1adc38883950bc217fc6ff873728ad4f8e9f193f4a8d30cd49fa4e598e2a1c4c72c4eb19d623c6aa32c21b1df550dea1b946528d251aca2493fea8d73cdc21c8f32a8d351947aa84391e8d519e78184391dfd519621e84471e854ffe38a87131e8a3c1c7ac926d27fe3d2a9fbd3f71c7d51662a79458a8c74ec40ce546186aa4feaa2fce031bde15546e5545d9e0e111477f54498e2a1c44a24545b82ea05dc79c5459889a1c842c4859f0e2a33c20f7c1ef011d4c0e1329302a8af3d4c7839455817e513a3bfc77f025d514e40b9451918220a2a27c06d04e20292a26c2a10149512e2028e3ea8931cdc67d54479dba3cec71b54459d92510e2c48cf0a88338fc79d8efaa87f044c0ba8063018204c29a4c08f2692042aa1ec7150e260ffe03783fea8770b14a1cc621189550de21d84451e8550d613980a4a86718849e554019e923d54310940083571f3c0d55401872a1afc35b871328023bb21f5c28107d5186e30d857ca68f1c4438993468c3711142248f4686af1f3c3cd80630022004c1ab812b041e14cc30d92348357099c03187090e221c4c28585050c4206aa9a3c281268d50c6051857ca85f10ec2be542d84c209ac76f542b889215f2a14c2c52711509e7798f590d7e1adc3898f45280317fc9e5c5e11a1d3cee13893ca8eab0afc198461f8eaa3cea283c71f0d2d140e2848eeb0e221c4c39b8d170c3e186c281850702ee1c243bd889f1002500418b54259e9a1afc35b87110bfe4dec68954239e9a1cdca10cf490e421c442cf8ebb0b123412a0fce4304aa5032a0ec4051c894be605c82589e0b01b4389827d043e00a438a844307fd0f263bd889f10d63bec77f8ea91e0e3c2439b85610afe16242c38f031e0a0f24233477f9d924be41108131001e082239ac77f011d06ae68b820d041e1cd40d54e839d06142473e52f59eb2142497a5419a64a506297ac7150e264bd2a0dc7150e263ccc79c926d0a123cd2778cef10a123c1aa0ccefb04d23ceaa0bc737062d505630382fea82707e415282bf06660c4272ace551d3d4fee31083eca7d31c5438887370a122bea992c26727d149062c492408bfb4fec76241ada64a115a0d5c1ad0356191491943eb8e221c4c2fe42c984ce0044009813107d6083a161c2c9058648ca9b3d3671e8e10a47a6540d844a5032a08cf39030e39e2a07c775011d503619a8bcaa8174fac1308efaa813162465b54078d163a3aa02d40504da09bc77354059dea09ac79d4e599cb23d2aa01c7150e223bec78087370a1237faa00c2c7058248ca985d30b03d94ffe3108cf6a7fb3a1438a86bf0d6e1c4c1078d0f0f9e17fc460926d0eee39f4216808ea7f7062475953f98e0a0be2454c8c711521ab29fbc4051e694f8e38a871127c60c3c67d53f58e2a32d29f9c55b19654fc614f8346a7df099c1885397813e0264389819f034a4e5a9f6c72100ca01840338ea91c723c0477893410966167c781858912cd4fae133825d1e1917f62fe8682a7d309bc78453e7866a0a529f2c58908ad4d1e2f98682a5ef10cc97b41efa68e07ba9f1c71518854f8644f8800a7bf088415253dd8856023a739cf0d058a39ca9edd34b0f394f669318cbca7af0d3c2118f2f802a023c7978752a7ab21b43ea533580da4cd29e9c08f0ef6227c4008310a77f06c49df53d1830e044a9e3c17500c64f1a9e7c1b104a94f36066930c903f201c40f53cb80d21c4c11d821aa7930f5c27c53c7862204ac401886d0f414f160d881d4a78723049e0c777011d4906047845724821dd29d6c06d27594efe389806d046e08729dec18502214eee0648108a77314b423785510a1d4ede2a88e0aa76b060413a832ca767019410452a385160cea3e3d2a30f8d4eb638993aca7634d2c3d84e6d913e1f4a725c60103b504ee9d8813b1c961c7c01e8055012a02f47368696a76304ec72593af807a49ca9d2c70505fd4b9e1ad83a49d231f5443687728d6322d4406413b82763a4417f80e10e421ac438986c125ce4e8c25184a7274313bc9cac04100b5) (q (ReplayFast.packedGroup 6 0x1c8c1a383c90e421c7c12a81631d7e38dc72a87150e2250bc02b83570e460d1c1e4872102c63afc38f82551c62395438a87110afa0694028942d02ea018c2228eed11821ddc70894011e853bb603187cf035608241128e469d7f3aa471c8335153f051454f43c9a85a1c54388871328e23b7c77b8f1b1282345c67b8cbd0e6e0c3c0d58f1911821ee49b88ee91e1d0d5e02b83570e3e1c8c389806d04fa086c10f81b1271a09621abc05707920d5c38987110142027c34180930e460d1c75d8e951cf50d5e38987110792028404f868301263a541ab4e9b858a30fa74ac03b1d090d5e36186b7079239540c382f10d120d5a71bcea7281a38da742c60900b10f2602b83c91e261c8c38a8711068e3aec19a942b1d071c5465a871119824fcc7a54e7b9e023c4c391871f283d0f261e4843d0e2a1c442be8e5480ff094403f4e798ef6023a72ac72300ae0d1c6ff8e3b8e461c8438f825502c6395471d8e310a123b14a068e449c631c5465a8bd3066a08947184e3b8e2a3aac71d8f19028a14245534e558e2a3bdc71c8ea91e0e051419a850915710f261e480571dbe1c8c38a8711068e3a9c19a8cb50a1250ac7794dff80764c821e4c057285a1c8c38a8711068e0f24a1580b500a205d40318503034a38ac3bb88c10f361f3c104822126da37fc0a0812f025603247414e2b9c223c5475f8f53015e4f72708c421011e02cc0588eaa9bff02d4391872126da0584687c0cd0225140e390859f0e2a3bdc7548f071e060cd428485891a790f263918057068e1c8438a871102c650ac391871f04aa1c8438a859f0a0614245538cf1196a2f4c03981911c61015e38980570132027c1e48e991a1e1dfc79d821f1c5a006c20584051d2a48f474d4d0f850e501a653d3f71e6d323e01f92728bfb00ec93943c980ae17f41e4461b8a12512472a45fd81260f4402e444b8b4615ca1abc35708960b1465343578e2a0d5a1e4c06300ae05a49b0868b26ce50141e48f351dce187c799939706aa178430d8e790192323c3108efb28824efc7688031002a1d4c4608777102e023c79680a90bf9323e35b8ee70d16187c79985e10d7e17fc3898d0e8c373b9c345861f1e66178435b86bf0bfe1c8c390871502025044759850927ea188477d94411e7605140b18af487931a5435b80570d161afc2ff86c307923bac7a6937b0c360bc473d8e7c8c373d243908711030e3aec2cf8f4b0b121cdc70843c980ae1a2ca0286b70d7e17fc9b3936100c605a438a86c30e26186c1788c8f00e23cec71583c91bfe511c7768ea70c4202c49e18cf687931c4ca1c83c89c571c543898ef51d0a0b1462583e71885323e35b86bf0bfe3bc46478ca79dda101471b4c8f994e38ac6474ef19eaa1014723461b80ae1a2c04f80990e26061ca11861b28063c1a73fc0bb003639661e880589c8311bc91b4ca7858a112a647c7150e26329c6474e2b8bc23d0c2028e40994f0f9c653405780ae1c4c03682710c37186c10f4c95817e313e21d80a48c3702ec9744503a83a3d4a225ce7f080a38aa02bc6bf0d6e1c4c02b868b0efe05d4a2d8f351dce3bec30f93710c4217fc9e58f3280af4d0c38a871100ae1a2c3bf8503192a186c79a861f01761884225857d072b0e5438a8713283639641e58059007a00ec9b5890315ed186e36186b705e21c54388861b1dd639f47a682c5189e1cdc9678f4a8c370e5436186b705e21c54389861b08963bc467b946d0c420b1477a4ef1872a186c38a87110afa3bc2225c44508953bc62848e83058a3bca30dc7150e221c4c6218c4b0a12188430d8f58992b140c34586b70d7e1c4c2ff93ff0d6e1a2c35f85ff0d86015c1788c951dd639f47a6937b1cf70b146244c958a061a2c3bf86c30d6e015c17894572686508c785843b19290d5e1ab8c429bff1c4c1628e7b1d0a51b49e54c958e2a1c4c6ff8cf71886188464a8ef49bff4d9c9b08357192a3bd477694671d4d32569b081a5058a39ec7358e7f1d0a51b42f080b127f90d5e38983568a071a2c3bf86c30d6e015c17887150e223bec76e8e711e120b141e48395259e1c543888f071de21cdc64a43c98d7e1adc77f85ff28d631221abc3e71895015e1e4868b0efe0d5ca129371072a02eca2b87150e26140c79a8eb32836187c3108e590796015c6ff8af7028a38fa72ccf391d661c8438a87130b3e3cdc2c48dee8a074dc41ca877f26864bd49bb8eeb1d76396402892f70e6e5124a1085030796023c6ff80a91c854dde9b883950e2a1c4c2168621128233dc28481ab1d8a23043bb808f015202c47229377079637fa97ad371072a02ec38a8ec925ea39541e580571bfe2a9c0a28e469cab3d643908e54a84b1adc35f85ff0e2650949ffd3ff1e69509638a8711284e3d34a12873728e9509e38a87110afa508e38887132846188468b8737284d508e3908f590a121a5472ac59f288a3d523bfce5502750d5e1e4868b083e025ca2b93430e2a1afc35b87090896153c9b8843b26c217fc3bf8eeb1e8250fc7a685e1011e33d43bb8779118222bc1ab881928f20e7a3bfc6b70d161afc9a183c908964dc42ff843b0a9e515c389877f27ff3b9c79994330c3d1dfe9b0841f012e1c54389942327fe33dc3108ec90162023c3bb88c10f361f3c3bf5423a8024dda9ffc6b70d7e17fc9b0841f0e264ffc31081ab1a1e) (ReplayFast.packedGroup 6 0x724916405780ae4eb403f877f02764eb47498e8702de3a341338e8f015e0cd41408e531d1e090474b805305024eb474693431d12088c2f99356827701fc02b93ad0d161dfa04cc281281501fe02b93ad0e461c7c389813b00fe3cd47868efb0132187c31081ab017a0f8402c803d007e00ec9b582511c6a240c54241ab80fe3cd402b813b0a0e02663448eb30e421c5479b93470892167c04c8f3880ff1c8c09d834700ae4eb4388871300fe3c4c75d8e7b066a00ec05a8cc1197a3a0ca3b8f4d0caa3a1465d407f80fe06ac1abc0bd24910b260d781da80ff04ec03f85068413024c04b857c80ff1a2403f41ab8e2a1c4c01e803b26d6240c55383e7155d01fe02b8241050204ec391834702ea4eb49f593430e3e4d1c04e8097089238ec28183e9007638ac3bb8779118222bc3cd87cf10320b240d581f5035e01fa0d5c24107d2176c0d581ad875e01620d5c395073e3d147a18eb70a12516209dc69502763cd405d8f37194e00ec02c83db08023cc209dc695027606ac1ab80bb00ae1a2c7a693ad1e0205d4a0c827326863d24a1f8427011e06b41044357809e014c73e83571e81082605d82730eee1dec460889f0f9e2004104861b27bd06b69d68f01033e068c0fa8ed3007e3a120d5c68b0276015c0d6861d0d2a022405d93ad283209cc39087150e221c4c32d862119ee06ac460889b0cc6176c0fa801b00b20f8c225465ba62e3b2230ec0bb275a517475441ad8d2a015c9d6934302761a2c05d8175283206b430e865b088a39641e885f7003a0e9a32dc71326ce023c02989410c423d1a30ec0bb04e61ddc3bd88c1113e1f3c400861b054a08841068209033e068c0fa8e85007e188476d461b817605d41398333053e0c44a0982bf1d0a186600d9306835b4eb4a0c82731e123c0c21681ad1dfe39fc2fb81f4835b02ec38a871100a6023c3ba88bf107206b49d68efc872b10a42108f428277015c9d693430e2a1c4ca2d813b1e6a3bec7598f39017610ac28486190c3e50643108979072a3ccca30882911821ddc04780a9262638fa30cc0bb0d1a3cdc2008f310a0b010402a413b82763d2c2828f4d0e6e1a54a1045059e963aec39087150d1a167c7a494210b1233c42ad8ce68277015c345945b275a4d0c64786950a0a186c76280b1084204ea282c61b1ea504ee390859f264a1c4c09d861b1eb23c1c31081a312820fae9c9820e87d31c842cf80531e8a3d0c75b8589126d090622383ea82771c5476c8ea301331424a21405781323a2c0288e9900ce015c749942d1d1e1c8c1a38e8702de02bc09d8e9f085a023c3ba88bf0fca09042834357830e4dc209dce931d1604ec1ab83e928d10d5e03380af02de0144047877b113e20043ba88bf0fca0cd438993e70fd608841ab8e8d079301b49184357844a0c4471681e7016a3a5465d4241a7ce02f40fe935b1d11026612080571e6a018c759816b01324e447868eb3015e3b9c028825f011e1ddc46087cf0c3e141c05e83e10792016477d801706ad0f2612f81a50c42082c11182251da24c8c71f4357817a1c8c38f871307c24d6c02c801b0076096410e40999e1a3acc0578ee704be0144388871306ae11241e480bd0c3214142bc8ed103423c2c04c809f0d06176c0f687b7117e1f9414882210446519230cc7150e22117c2b94579807e0162282c1fd00b200fc76843c988921c443898f371e16027c04986831d2a512a1abc6891d663ce428487210e2a3cdc2cf94428587142c282923284830d5c02b87230d861adc1a383c904823bac7898ebb066a38447a5818705e23a6c73e42418792027c04c872300ae0d1c1ab86c30d6e1c4c2bc854f030e0bc432d821b1cce09041618ea71d5639ac75182c503fa2cca161c2210d861adc17893e30a0a142ca16817500c61c244a58335015e4e641f48a9f0c3a186455c8e6f058630fa55cc0510fd52a7e77a8edb00a207f4980494b8d861adc17893e30a163b7c7398c3f246e498a32dc6c30d6e0bc43918347285a1c4c32d894b1d4e3aa4764943b1cd5252e9f1817500c60cd4057939907d251b4027808f0ef6227c400894b0c423a6c76e494b82ea3bd416283108cb71c4ca3893d88af31c8c02b834706ae39544a58edf1d563ac478d8f1900a235121e4c72300ae0d1c1ab942d02ea018c38a871107923bac7898f4d1d76014419a80af157238447a585790afa107c54f45799e263aec05780630e461c8438a87110e26390c0b18e67028a028c5618abf0af2196c2bf8e9c9c233d34388873719812ae67898ebb066a1c8c1a3871f050a39ec03480b51c6e3a0a1e4c05706ae0f24708894b0e2a1c442be871f1c612a7e028806d0e26028c21d821b044209049ac930103fa3b524a5c05706ae37fc39183470e421c440b18e67012a391419a8a9f157201444a587371de53916391872102c63b2476293e926a2240a54fc335157210b46a28a9f1c892ae638a8f591c8e14240a28ab89c231c8c1a3942d02ea018c38a87111dbe3aac7588f1b00a2351478c8ebf007602d42be80510876111478a8f0f1c220d542f08779115e206402c83af073d3afe38a87112862399e03687230e3e1c4c99b821a9a8b50b40ba80630e2a1c4428487371a8a28f40ca81930ac2023c733886a8793015c1ab871f050a39541e48069016a38de0528e3188761a5a1e4c05706ae)))) (q (q (ReplayFast.packedGroup 6 0xcc1ed91ea9a3702ac11289790f3e0ccc19a81410ffe435c01e88ad25de0bfa653cfab1fc62b0e19a8978957320cc46242ef818a196a173c2e70d7a0bba106c08f057e42e48b5915522b2099c6ff8fbd044a08343e993e112f20cd486f455982f6156254fc177264d1efe12e87be8f3f099c3cf48d380c24d52467c051261507be02881ee919b1c2c9bc465b84ce196a465c42527c923262a793ec918f09849f348c180ce4fea45fc06728c122de0298ee8885710ac79648af8e1648a2456c04924d1229668d9212889705b422548a380920752450c70b25c1227e38592b08c4b1c3431246238e1a188a28ac70f0a29144638785108a1b1c3c286412b80c604aa0f5c05103d5082e032820a825b018c096413180c604c21cfc053073d01d60308074873b014c1ce43a380a60e8a1d0c053074104be031812e83e301440f841ed80a207b2087c04f021d042e027810a821b013c0864109809e0422107c065041d0fb603383ec8e731c2c39c45138e1e144a287c70f0a1d1cee385873a841b0194106461f8e22187a42ec8b710b9214e45b8852904722dc41147fb916e1fea440c8b71101226646388ac905f231c41747db918e1f6a3d3c8c70f4d1d5e457875690b722bc42d4785915e1e1243cc8bf281d204e45f88989023204c40847f790261fda3f1c8130fc51f2e40987ca8f57204c3d5487790f221da432c87910c9215643c8854909721e4425483390f220ca413c879104d10d64528434912b229444a488d914a2232418c8a510612096452882491072294441476191a61d82447c8d3111d22264698888900f201c451486f900e21ba420c807108121b643688a090d7227c43547b3913e1eca3a9c8c10ea51c76467871c918b233438e48ad918a1c72453c8cb0e3920de464871c8d5b22b43564761914e1ab221ac837086900563b080148ebb1d7400a475b8eb600523abc75700291d4e3a9801492f305d49f7494b80a24c0a4a0c0c9009e39923c6c16b0f19240e38793b88e7b1c2c39e489ba4c64e623fec7110ff920b60369280905301b49414819809249ba1fbc06f07ed0206034808087f301bc1fc43fd80de0ff2318c7130c61087e036821e842f01b410b421980da086210dc06d04351f7e036922e843b01b410e474f8e221d3a3a6c7110e991d2638887488e8f1c443a3474b8e221d2a251c6d10945148e38a85228c6b1c4c31a45258e2a1492293c7150a4d148638a852080f701a403d45d98d9e1762254c6d10951129636884a489431b4425044a78da2129a319c7130c6518de38986368c5f1c4c31747078d9a1c1a3eac06b244104e60358138826f01ac09b413d80d604f2294c7150a511f3e1b1924e8f9b00fc92146c3817a4d6a047c08f22d646ac862918d00a2097c03181a521f605ac36147bf8f9a082a3cdc0651f7a40d411280c5028e083430e812a8f1b018c062814302551dde2dd802a862322943ef411186020942047c311011e42fc8ac918500c605d413581a5041e1f5443687a11bfe3f443bb90e7028a196c062811120811dde03180c1019a04ac0a39040811f0c44130878d011e42f403190e1015e0cd46ff8fc7028a057e3cd877682bb057c397815c8f3700b401f911703fa08ac9aa41119c9204423bbcfc700aa016c05e83db0f7d0a3e212842f23260f2c8c8408f80a2098403281a51bfe1e6c7cb90ab015608940b7820b0f9e23043bb87e7011e0a3c0fe90b3007e200e02a805b017a0f448668423218d1e6e13081a510061e6c0fe81110126392402a87ff007e196c062902a90070304066865b0fff1ffc0a281431ee11ffe7d58147203d1e6e1308065034a083c3e788c10fce1e6c1128fab015e4f9a3cdc26100ca083c3e788c10fce0a3c7d580ab0f3e051c3cd803d203d1e7e032820f0faa21b43b9865b000601d2147c261051d1e6e0a08fab028e49ac80f428f815e0cd41474799844a088c7da465b80ca05d432d812a8f1b09848aa90b900ca05d486f80af1bfe3ef41128145041a1f5443687730f421e623bfd3530f9d0c46188916b235643148c6909100a2097c0318173034a43ec361c0af1bfe3f8c112814504161f3c3ea88c110da1ddc3b9808f00ea00b401991eb00b648f41e391f1084647b2148c1fd05210c4636190bf22b2461483c806302ea032413581a5058a083c3e887cf0faa22bc460886d0f1a1ffc3d08779062204ac0c590e68d8709846ff86c30efe42f483a8fc7058a02ac3cd9117007e438419a81450f3e047c400d1950fd7015402d80bd07b21efe8c987b78826463a3cfc1750ef24ec40cb479b815601440d081fd0456499c0f5477f84c201940d2877f20c63e140ba80ab044a083c3ea886d0ee61e8483481450f3301d4001812a8eff0b140bc81a500ca098410787cf11821ffc1888333066a1dee17a90f28d8709848aa90b920e23ef403281750192089410687d510da1e84361812a8ef305d402882c527751dd619a82928ab31f443e788af11821e343bb855902151b0e0a290de8ab31564047465b8c3a083a30fc66d0e991876736879e8c3721b440145078aaa303a281c807105906ae45f87988277005498f87be80af015c28181ab0e461c8402a9321012604ea281c0cf1c924b4a225c0c3023604221f4c02525a60e5600d8241812601520d5c03d00d61c8c3908715248904ee0b3932a80ff) (q (ReplayFast.packedGroup 6 0x3242ac812c9a3705ac0b990688493000405d87bf04ca000412490ab0bfa3e5c68d814926a2404268dc435191e42ca124c7bf0002092468d8265086a38dc64791389d2714b441b4e3784ca10d40d282ef26a2323c8154d1b80e2346a716c2770549092671687bf034a09247f1865b018a4d447b84e2d9a36050471f4d1ba6a21ffa4dac2a51007028c233480183120c9a3f5c04300f91efe85c80010492437c7de81450f7e3ef40549155086a09a4345917c8f7f323c88947bd860a193c12b42498bfa00020dac2490c6a06d42d781da8f6f09d40c48c948f5f06242ae479f832e346c4a047998cde0292002c055131600f40ae4001800200148d146618eda1eba002c001000a462a30ec44507591576141905485af11141d5408f8b5e18d2002c001218200140d2825f011e089410593d501560194028800105ae05ac74d877d005a00cc8e592d923ba108c8e983c700b5023e0008dff1fb5000e1ad8445074900060478dff000646147e8915904ca42fc8738145015210d4891803f0aba4f3483c805500b602f48db8001023e46e41ec861c800300fc02a80bd236e025402d8e49015205140b58d450cc200cc8d783d9078e46e400091b08cc301d4110841303aa075c8d78025070603ea2aecfd1217e439c0a2855d2081187620991ae8abb4564132816b034a031430e4435844e1572001cdff011e0014028825f1d2602bc00190bd1f2e01940d2822504164dd41b09011279a418c0b693c104be42f47cb81a506c2404401e880286c302bc0a4802f06c1000e0018fc7086a198483a93cd261a40f400c81211001198608d811f207a465401e87ea886b000c7e3843503fa445c01f86c32326016c1ed87b6886b000c7e381451f8e262c0ae803d0f3e26d4110822b1c6e445a001c003086a00b43cc8661005e00cc02d87bd279a0f6c84947bd87b6413a330c6611f0a04849e68f708f3310d408f802d015e097c3308225028a1574019805b0f324e2c1ed91fc8f330f8c8a34661a4e23fda21ac1a504be3a6c21a87bd1f0910d612f81a51d36046c08f8f71270a3fda001c1a502d6018c057825f00a21e640fe87bf005a000c21a8225028a00bc019820b0fa64dd43d993c10332113c33093cd21264b6484d466186ae415a21ac02d1f0a4f34716400380a2097c0d281fd0f7e000c0b58063015e3a54112814504161f443e987d726ea4d2c99c87b3100e4f044a0810b025a06640cb82bf03ce156423785310a1a0ccc2278863252a0ca443887330b1e198425784349d2b00b40b58fb50d863fd402d938b07a23fdc0008fec9c5b3dc401b8fe907b6016a3dfc16b00c602bc74d8fb5007e1b0c7fa8e2d1f0a4c3402d80c10f7d38b63618ff5007e05ac03180c900b61efe1ed83d11fd24f5c7f647998f323a549e68f85044a05143cf47999d3a00b471682bf034a018c05787bf049e1e644d24e9d9c5a0afc0d28063015e097c74d8e95034a00f474e8fb50f7f0bd44da83330f7e088471b4e9d8382088c12789a49d3702bc0a283609d2b1ffc0ae898a86c308941b04e93a1560b5c8704005a17200148aa4e9188720e92747c58d0331093634787308497093412587309d1318340eb4e3783ae192471b4e8780520e32741c6cd0e6139fe2c384ad03324ec40854e7d8966043a73dc879265d39ce24480f09cdf050407e4e2b883e415c212842720b2416c0c48e2a9c8f391c19347878f0e1d6a3bdc74506510b5e00281a504ba023c3bd81fd1bfe3aec75c8fab21ae43cc11280ab007e082c9ea877304a60b5c02d814107b601d401990fe9cdb0d6c1d64e6b8e8a0cc230ec12b0c3a083a733c04500f9399692881dc9cab1d843f6477b800a069412e80651bfe3eac11280ab0ef5394e01f80549c8f0a0c3a34e45869e0e7a71fc03b00f938ee32582508ef7082c3df87d106661eec0f582bf0ef5094e7d587ff203e00bc03a424f84a61cb41274e3783aa06d431a4e35a4aa1732716c94b0f1e2502715c28301490016047800521bd384642a86ac90334a54286479b830a045a1afc0b900f90b5e456881901ee174c06986cb05ae1c0c17d4005a2c202bc12e8dff1f7a08940a2855d222600fc002805b00aa024c05e917906be40d49e69071023e45ec1ec841322dd0d7e08d835e800b09740578dff1f7a08940a2855d222600fc0b580650f364f3402d8e4900aa41c404a80bd009e45e46a28075000a00cc105916f26ea0f1c9e0842322e53516064816b0ede1dc49a587b30212065c68dc2bf06660c9a3cdc25d02d61e6a3f3c0b926fd1e7e4c589b5134a0c143acc64b04a9157601881a306c301d4748820a86bf1d6483842298e3a0836408833882bf0d841af86ca825f05dc43c408f811e0afc10680511bfe057c8d590bf230a3c447e8826702ea018c0d2820f0fa21f4c9ba87bb26724f840f883170dba439c0a280a9025e1e7c9e0855d0452197439c88d50a622262177c14705dd057e6ff820d0fce057c8c64ca7918a21dc2c7415f9f8e438419a90bd028a02ac031825f02bd234e12f81fd11a52b0e0668e490225234e05580310456234a3f3c20d04be37fc0d2820f26ea1f9c56190c521563e5c19a80a9044a0a4a561c20d011e0afc0d2825f1bfe083c3e887bb03d607f49ea87730fa64f8465390f315864712653cca70156089468d90fb2272051401f807500b6) (ReplayFast.packedGroup 6 0x35408c4f43887e3d0a80fc16d269a0432808c18104f60c9a7f4d28f10193eae13a83309eab3d541a54f59a44a1ce27aac7b70b453d4e2d385c89e9b11ac260848c91b721dc46d4f4b8a8e1cc27a4c547094103fe067813681f303fc00c80f89e8f11cc2504f4589da3c627a1c363074d3d063d5814e9e7722044494f3985761aa42e64f378c9a1cc279ac6cd07270c14327873087130e2400e83929e670aa43fb82b69e63212c4624f2d8aa63c6e29685909e33150c23984a29e2b18ec7554f13908a21fc2e386a7091514562ad85149e2311cc2534f0f83820ada786c38309513c2e154830f05993c2645388950c493c0e45a86fa9dff1aac15c4efd898a1d9277dc5af0c5d3be642285551def21cc2c74ef586da1282779c5530a213bc64308eed908e1232775c6d50df93ba613d832c9dcf06542c94edf8b6616c40154ea78a723a9a76ec4730a413b6e35d85209db30a64a264ed59cfe1a5a715c52f1c553b4e33b8675014a11942cf4ed18cee0292764c6b106713b16077814e9d7f1f8c1194ebb898a3aa275cc71d0d321bf275bc29f0d2d3ace1848eb18cda1d22755c06700ca38da754d2f30df93a9e03180611d4706440a6476392061d8c4304e7f887611940524e378b521892715c46d0a25351613d937c9a37014440e9363262a4d9400581ec953f019c2168878929700640ea43c386b60f0c1d247ff808e01f2215c04f096610ac92e810e8faf052403a47bf8d9e076a3cfc5b50c5d1dde130833527a51dce2a481668edf3fec2f08fec8cc3006403e45fb80ea19840cc402d81761412002c13725f6037429040018002001401685fa8bfb011c9bf45fba1c202ec9d785fd207a015402e8fc7024201048ca918f07be104c8c9402d805a17ec0538ef88bf700b42fd80008d0f0f7c02e465b8d0e1cc22fdc5fd0edd17e62de8776886b13fc2ba43eb887615ea129c5f90bf61b2a124c7330af9020e2a58730805b020c1328005000200b412993af0491094e05d935104ca323c05d85fd00ba1ffc0ae83df04a61a34349845f0c662c042668aea84a73fdc21a9146805b00040028083275e09940168249991e42ac80890b30bfa3e5c0a48434805b323c13281a500a200b46ff87ff0cb500b664780bb00ca17f402a87ff002e00b412483eb04ea0d043cf82a51a360884105937527aa4f043b98e2b04a601d408d8f848ef31bc43a3465b9fb610d489743eb9fc610d489c42498cb6092406284351ee10d9e1b383650d95020e00093af01050dc6032826707d5020e0008005191e444c0d180bb217240d406290df0236050c8b090710cb61e7c8b540058106001400090e1015217f47e3428f82be0e2a041c0050002020c05385fd1f2e02b477c90cc810700143df8001051e4ebc6ff808306e11dbe3b780a901623fd23b7cfab015a44121b8cfdb015243ca041c275034a022404380a700a20d043cf82a50ffe1dbc0ae82210c9e031410587d10fae4f543c2934b0f76201c3bc8083015202c47c28ff512821a340f386631ff5020e0418fab015a00bc88280f10eba0dc496c90fe8ef329ac4a58633057e19b4194477190ba2184286428f80024ebc3df81a5000a000414785fd0ede031432d8fe3015243ea3b7d01f01523dc2147c5fd0ffd06ae33a8746806711b42864005806642f40008005231609d405d83410f3e4ebc2fe82a520ea40f47e3822102e60324017814721c201d43b7876b0ee235149a581ab0f660624085812d033215448cb4005800200cc3df918d000a42f40ba80bb275e17f481e8fc7018a051c54f828f267e04aa147c17504d6018c028878b27821de420f907500aa017400b828f014a061c8cb4a9fa17a17f47e393af207a051c0ba826b00c609dc8cc8a9f1f8e4ebc81e80511c6e4f042138695232538de017876d038a01d2002c033000a000254fcc8f222d001685e93af207a17f47e38147017600122acc02501ed112e15f811685df183417f42499f6a0bbc815419780864dfa019c7bf0002092401980bb032e418c3cf90c0836b19f43a34197836a02ec13a8265034a01940288197054a088410587d126ea4d2c9e08559219e06249d790ab20220c9c15f844a8ab310cc21290d10d1a43320dac16d2155065e1a090c0806702ec13a855900e200cc0c2879f153e4d440ae819702d643ca0cbc265086a06940328051225e00fc8798e370f5a065c19982a5044206d4105890526ea029420f93c09c6f019476588790416107c11080a5004224140ec808f8c8e023a54fcea30f3f4e9c986403384ca06940288d1b00663a8c21a879f0312421c064912f0f9a43cc54f91df1cfe478254fc26500ca0f3c8f091d3085e2a7a3cfc051034a099468d80331d4610d471b9087002e008413a8265034a44bc87981d50442082c3e887d326961ecc3cf4e379a3609d413281a500ca0144052841f10f24f043d693750416088471b82a5263641a2751c14521e500ce038827500ca0d049a882a50ffe088410587d326ea4f543d993c10ee6094c03a8199005e00cc227904f25b2415a2acc5590bfa3f6c74ec18504ea0d0416a83269d37191c74ac66d0c65156613281a500a2346c6ff8f851fb609d40328341054a088410587d12696250415f93510ffe15644008ff89c6f09940328051014a107c9b2934b12820afc87980a5265a0c9a2acc7d32672))) (q (ReplayFast.packedGroup 6 0x1f743ec87e1251e4a54419841b06da0df44ae8971094e3afe07082bc92e3018c033846908e6144c4b84eab89d6166a44bceab039a3afc44b518581da4612a34c4ed0e0d519e18e9346a8cb071c3218f52a8c309cc0fc545d804a00640ed545b835e07da996c0b926d942be0d2932c8977131423584ba9f5f26544c984db13453e6e7cd8faf215d23d62a384a291d323d447484c511d5516637186d90dbe388228dc0dd0a35157605a855ca65700ec1f0932aa8af068413581ea9c7f02d471f54538a8251362398522a89716e401552278daa489a9a9c5f126a520b60db882ca893037428f92d08ef30cb43bc8326950351240e281c91501512652b81cd14cd0e4e2a48392a88f0c0c1a254458d721acc35f86c50372510e13981f4a883131c26684d31b5950fe05d9376a877017402d8097287300741d254378c82171aa19c6d70b4e1e9437d54318c8248b2a16c5a70df622cc43f88a90e2e171a9adc5e126b501d60a48074a84f14bc236848aa44f489c39c537183424dc2a12d2bd0dfd39ce7398592a847166421a54218a3a04e2a0fc1d50bb1507636886cd09e5504e33383412825497692e83a2a83701840338fbc9f3705240a18f9aa83312cc0855417a82215da03ac22b00e9504e399832ea8233c641c5540f8d8a129aa06c06104be02ac39a540791721bfaa02c7f70579500e36c86fca80306442c952c5a58a1bea9ffc54f0b394ff634a85a2a7f7069446753f78c86073415e93f5a36e173a9b9c26526e54fce46893a8a6e307f49b853efa58646ba8c6c52f23194fb6315821ea7d71a7c15c53e991661fbc8d753e78352069c3b053e58df21d8445853e390364d8c92d93650012042a9efc7f30f9208029eec5a90c761722854c5a70b8d3ea63f782bc9f2b3e5485481471f513e560a481431f294f6e355869f096d3cde3678f36a7b31b5439c53d791664f4e3f782b6a79b211443993cb8a6a16429e1d2a909254efe23592b8a7770c0414f834aa773194492f53b18ca21cc29d7c0ed09254e9e1a0868b25394e6672a82b6a72f46dc15b539383e21e3c0874f599eb221c29c8c30f113e0cdc9c6c81111b94e163f782b8a6fb15d43a5537b8a8a1cc29bcc60d03b54dde1f1805ca6e3097c467536b82fe044a9b3c34f07660e729b0c1a126b709b40f653598a9612829abc03b26554c260209308a6ab00740118029243a12929a9c447074d4d3604b80950e8a1a0a9a4c35d07ed4d1e37887488a37146c96853438a1204c20bec17d04de505a99bc1730192043a997c36b0d954cb613281f0a65702d402c5327870e01242ec5325832a4c8e76486fea643055407f531f860a058c3b9931b819e4b4298bc4430c4e0dac1fc4863912a218a814d029133a03b456c502981ce03bc50e5003a05240bc25790028f4b22cc43f85c6829b1e940a653138d0a4a72988c673261b1bbc3a3530b8c8a105a96bc64125ad4c1e01e805a9e730de479c848f0d4e1aac2e691b705713ce6424884d11061fdc79c53038d520aea97bc37925eb16a42e3517d8d3a1a7c8be52ef8a92167a970c6f1063a1d2a96bc3770b8d4b3e34f86faa5631cb41a352838c464c4439c4197832e0582940c5a70c82171c20b8833110949be322807324d7229c418841ca4d314b42a9850ca4cf0c3c19c5263808e0202927d28f056d492627085391d514916200915ca487213c25c52338dca16ac919523d86121ff637787fca46308ac7e0522f80de01ac2a28524a3fb01a400f801700d645cc2a291fca4530acc36552219ce61642909c61309e93aee36c8ebaa41722cc37d4e958c8e3a52356c6ad1096122a8fec0fb02c947c629d8ea8a3db15d43a6500ba032402c0a28f68a34715048d1491980de01b448c491d85721fdc45e86fc9233190431e8919011e24728f5c069002e01b401081db04ad478627584a0a38b17248dbc8830fe545ae180806900da0a7c8b551b18552039c15c51af85520ae28ccc30300d201ac8cc51aba02e05147b04f419e821c728d1c06f00d6159c29251998a92058a8cac3e70c4546461f3850ca31f13648c6c46d0919462e00b809100a945ce037806b0a8645ca455c6e71155461623584c7091945f6246917b857245e63fb884ca2e711cc29345e98bd21b2a8b7c30100d2005c036802124be1efc12b516b8c9e09528acc8a71106171a8aac0170042076a74ac06f00da3a5289cc6db2271448e89182cca2730b3437e91238ece22f2287c5530a1d3e660a481431f313bb67768836a22f3cc424551138e5e0d2a884c66d0d2d441e43f88990d4217227d7c1471f5d441613c81b703e943fe13990e696db2dec1bb8b6ca1f71c2c31f865525ad06f60de81bf0d9543ce032825d0ef9439e0d781f4a1bf10a41aa83a328a60fb2868c42d06aa17841d150cf8086431a866d0cd2416162488350cd8b0a163488450c7816e08ec9bf50c58dba1cea860c447075542fe1388237217306c410b48d191a222c2859d22b0df542ae2d485cca1371014849c4011ed94246979921e8c6f0fdc31b508785ea1c1a83cc04901f541d613a8326a0e309d41524e7390ee231201bc0371ce541a6036827b0149418e06180c91eb9416e06d92d0a0b3013c9a4412b82e604ac9ed810aa0ab01342eb81daa08316dc37986ca8eff1dfc9d9503d84ba068c111820aa06b006c02c502b82fe) (q (ReplayFast.packedGroup 6 0xaa4a91d5230fe60adaa91c5a911061722a89d41f2a2554863a386530c45547e2d4918eaa3b11343298696aa370114040551981760a92a8bc1cd2a2b0aa415b532f86d24cbaa02d4050e39225645388952a21544ea8483f8a32f1c3431e9196a83f00a400e941eaa13028c04b9508aa2316ac32a8622aa1f16a43869158883701cc20d52b7850e4ada799cf330e3930c6320864518615436070917caa171aec2915509854a5032a0fc36b06ba507aa83c5d90c1e0e2aa82c4d72a0703bc8be55018a7614fc29b8ad6a9ff14fc56f54fd85523c3aa7dc191045153e62d494f786fa50daa7ac4d722f9524e21b859aa2fb45f4a4954f38c7a3bcaa78c84b092553be36b86faa9db0fe4a06c437281953ae0e48f52a9d31c2c36a94e78c824bf2a72c45313094fbe07793eea9c710dc1fc54e18fea1fdc425871d0d461242a6fc64128655376378874a9dff3bfc24853cd8aaa4f3447954db88d63bb2a54d4a91c11536631e8ea8a9af190475454d58aaa488246ec70d0c7a2262106c20d11b9534e31d8898a9a30724a67c70d0b5218eca66d2550b914f5e15493d6a9971a243a354c98fde0ae41548c46a98f06440c58a3ea98b08e434b54c3a9021bf288ed11d15755306a608d7709ce28faa60c4e109ca28324d0c191134152fe2aa8dc6a97b062ca5b54bb90e64b2aa5cc3011d053bd625f8ef4a96f0c3c97b4e978db23a5aa5ac025004e087c05183fea937027c050949aa96709eca58c181065952be01292d082cb41e49688164a95b038415c54ab81da0ae293ec0ed24f938de31d8e36a95313046ee54a78dc20c3c39d54a59db21a5a905c70d0b561b5c454920aa9471244a50c84b1109527e221827d2935527637785fea937087c01483fea4df49bc46b5499898a136c6b75497898a374aa4ac4d71d51524e37e88b30fde21147845491a2f21232a47c70b232d523636a8f031125522e44c883711664a3c9f5d3eb0df552262ad8dd2a90f06440a84f319e621242a42d28f057946a63f682b6a1c7469487185892351520e2a985551b193ec626c8fb0a9033ea4459526988da49a2a3dc48b096e0ec42c754758dd206aa94bc46d1c564a5c245547181de2bdaa35c1c917691ac619d86b10df53bf62358efca88b00740ed541b8d5e1cc2a06c4430d2d4fa614e825891a3234437e53ad8732178a9d5c5550b214dae1bc92789dfb03bc77e53438732414a77ec6d91df94cf63fb82b8a64b4fa490f484d909a4c7e3fb91aea5ef3b2490f528183a61762937c8b52751478641b928f235d465e44c93aaa03f013c80f519389aa135c6c3518f8daa48b288ec18d13fd438624990d3a2f20af2855c1b704f2087a7e8c6e90e953ed626a84d7098235c27d8c4d50982281a7a6c4cb142d3b0e67f86551a093a7e74f85850b1a3b0a782c70d0c763c12784ceff09193c162d48f089df71c2c36a8ea89de74bcc37f4eab8db23aa274fcec10b123d5a74cc2f71e4d3a5e2658ea89d1b06447394e8b8a924c7a72cc53f24dd262627293248bf702a42fd437182ea0dc203ac0af00e926161bb9280852b02cc14a442b82f610aa18bc267062d0d8612e836089771b6425d455d80d215724bfc051281925ee139933c92e314bc8c7496b82ee4d0a4afc63b25ed04ae064812a8faf00bc3eb451588de14524aec52d1de5254e13393b2919702c446548c7815e231a460c42d118122fe21488be916f09a445b491b8a8e478248bc1832841245631d90aa921b03549b54907861e227a479c5351e99225e05d8e58906b018c389871500ce3a649368e9700ca3a349d68e8b1e0a3a7c35f86b728e120b638a813d004e1c4c97d80a107fe060402b47e38c923bea28dc1830a351f7e2f694448fb309e43ef41538c8e054c3ec806100ce193c32687e303ae3ed23f1c64d0c9e1f8a3f0c3fb07f211cc1ae84a68fb3193c0a9806100ca19343ec809728360fe4014801d10591f663ec815300c20194327864d03ae1f82416c1dd0fc31f8c7d847d98c9e1f6400d801d0432028c1fc47d9905a1f6431c870d00ce01947429475127d054e41681530fc202e4395859f0fb2193c31c806700c201943268fd1232e464c8708589122a225c4bf47e18c9e24320a9c82d0e5620d404b80b907f60fe4014801d06ba0da4291864f283602040a984a70c9a07743f048358e56193c2fe937f00360074022947b07f2028c21b82190fc31cac31c80650c9a1f843f1911d2232167c869858912fe0df44ae47e3920e07240e289168fc3019c030841b106a1f8ca3547d98e5618e4033806100ca246c3268985039a08cc3ee87d90fc222d494a8833083610641b6837d06ee11344af89531d5625c447984a108e625ea479c4ef131225ac91188f2a8f700740218f1107f93aae3958eaaa837025404b821900520fe2416d47b105a019403380611f8e193c05a806100ca019c4868fc6905b193c4168fd1812a086a416c64f105a51ec326890d0d22075c03080671f6a506c3268fd103fa241aa3fc44904fa0292486c03b26fd241e48681cd120d51ee327806300c2019422083f907f600a400e851d043a3e34a3bc0b526fd51d62d58f08a8e317842ff893e9237193c48d546d8e161c3c4be497b80ce25ac90b897aa8d70184032893d121e26060e6823292e31cac31c806700c201944c0864b0c9224544bf81cd0466) (ReplayFast.packedGroup 6 0x134c6e8565589961394515565381c2128ab28c07102cd593e0838e74a78f03149e3564da51a0d2ab25c4cb18f9548e1849138a897073431d9522a72f4e5c2e445b78b6e512a608c55b182156f61b695bcac93134c523555190821ed2a03c5a90c765542468c6d511a14e66a0385c8a48715549f94ef5a48622c22e6c1cd0c864e6423481cd0db60aa415b87f30fee220c45e85cd1dea1bf23b1c4cb0ec5591e3ed880aac8b190c31d8c389d7714ec75d54079106501ab21c0b304c64bfa9f2c6db27c9590626f84c51451552642788b09033206443e48518572214425c539985524e626d7d5491b5d58fe2988b92ac7b3f44b158574a9570aa4a555539839a54e2ac2c1c92b09217615486e710b958ee29a852d1b493d6641388848463071414582308e7b3d642c8420d841a1cf2283c5530a0d4a8648392a12a2958e62a98555144d570e2a995c2ab6f0734adb8232aa4b0724a92524f8d56493ab1bd4ad115158d6387870d1be958ce13e929cac630af4b17c7ef0f2958b60f385e4ac574a742248fd0ac5311042ba486390c6188ab13c453194d58961f38416877f221441383beac47271c0838c12986318f461855b188de1544ad88902ac2b0d9c1d65613ac26356c2668a04941758546b484c714151d8e36c8762ac430284233561f8a9e549ab0ec0a304fa47b2b0dc0d9022958663778748ab77202c95155abab56485aa97c1952a5e1c72a46c44107f5205eadd948c8f071e0c40b5617832a4882b0ac4c309ba28a2b09c4c909c6285a77cc4d51df249e2b08c37508a61354955d2ab284d4b6e35595bea24b07141459124a51311bc2a89288809b013496d838aac1f0094014847caa5303b4a94560d812e15eab05c89911aa1ce2b04c70b0e1a388ab03c44107f154861ba9278a767153ca90497181da25c23e8c1a30eae1f449d95605ab8a3beab01c4df2a89580642f850eabff153c3a555fd85520b32af8c53b2be157ee23683e709aa0dd4229848b082e20c442455f98db64bf2afbc6450c7a2f1aafac6450c7a3022af9c01b00520e2aaf8c5370a62366aaf7c69d222d574629b8d5cab6b1c34ada4eb99d721fdcae882b6ab8b18f4ae2450f88da143a614c63d0c8a30a2af6c6a5056d4b3e96782b6abd71c3c3868da0abd31b6c36b8c74abcf36bc2708d66abcb36bc2728a24abc70aa436d82caaa5b0a2c19b52978a5e4a5a7dad52d1f6a47d451194411b2d54b6af2952d2bc557966c78dad099e3572af1cd7909863752af0c6d50db61b5c65555df82260b9aaeec3fb2bb711042219526abb313ec25051f589ca132c2708a06a3e747cc26984e71ad147ce50584cf145143f687e91f30b1247d2aebc6db0db2314aaeac53702a5574e387870d1c013246387870d19213ae645e8eb8aba31a9434f8ea8ab9f1b6436d8c7eab9b028c2ba40f181e24bac0cc530b86ba0fe255ccab92615572e31e86451875572626584e11ae54d76027935cab8f18f43228c38ab8b191461054ad88d21aaca5655c38aaa34c2ae0c64d1d0556fe0e282b6ab7b11a425055bba752523c45892250a031404aab54ada95a129aadcc1c1270156dea4287dcab6b1c2c3878e02ab670714a8a55558e1e55529e6c4c127994b2e2aa92ca90a31fbc42855b190c2214c94455af86ba0ff2ad6c4b72b57214c43055a9a7524f4e91688b30d524f4a9cbc69f272d219643286411189569e38792fcab4b038425f95a3a9021bfa0a5c18d0295568638586d50c8214dc754559fa36e3d4a799c6431e6556760e68c1ea97f154ca5f559b861e1cf2accc1cd03922c9aacbc5310a6e37c2acac60f09f5564e30484faab23154caab4f33839a3ccaac7c2a50d2d563605b8696ab1707340e48b2eab13156c2a98dd4ab0f561c6f885331605561e296853915f137ce29b85311be5373e36a8dceab0b07345924dcf8db2373aac1c6d70db23792358c1910d6148ae91586f8ab03012c1c6548da91a5442abfc0e1235d544e3269512aafb30b40e28ba4aa6b16aca9a5541838a2e722c5c63b2a81160e29f85371605160618785830b16160419c938d113d160e187921f296e22c42c19225113d55de29b9576aaf7038478c55798a7e2992abbc53f15f955d629b853f160955ce29b8e0aaae3150c239804d0092129aa0fc4cb1b294506326941e9d6f19341fd83fd086e110c75b941e9f73452c8a084131f7155be3278eb6a57b4af437d556d8a62523a859c63b21664bd2ab5c46f1b2d55a629b948eaacf190c44c55638a5e558aab2c46b1b992c760e681c91639558e1be9296aac3073492b555f83e617faaaec0ed0919486e3fb921aaab713541bc848aaab31b5c75455578caa1b7439c555588da445a9f2c2a927c93c4e1be8f12aaa7156c6e85551838e48b2aa7d40d07f5553631d8efaaa9718f477d55498a5e14d46f95547898a375aaa2c0ed22f9550e3208898939f2f2460c8107139d550631f8be8aa7f4e5c7a9553d9166039c7d4497b817625ea8bdd17b092554ee1548a81056d53c6a788884aa73072459855358732133ca9a86fcaa6f22244585535917222342f15533839a169c36b922caa630aa43728760a75b16ac32a93aca8f721dc42a884b0dbe11ac2aa947aaa5f2044951484d909a23caa48d491235d54b626284db1ad154ae0e693d7a7ae487aa94d17b2309549e3748746aa4b))))) (q (q (q (ReplayFast.packedGroup 6 0x37366e683e71bcd143e18193570c9a1b3c28787310d7e1764b53c16302ce01ac1f480cf1c9a012c02b963b86ba00aab08c35d281a0fdaae2cc29291d543691385532b8a523a8cdd19b1992136c66c519b89ae58ea8a8ccf70caa33d287dc3fd0b623ade1ae85d88a1f1514295864d26ae0c0cb8886010a1e0d141848eb72c0a4544af3950d23365b54b5390fb1b4545468a890fdae0e43f4b8d5605ae3a1f8a287cfb50a1d5436614948f1a05466e26b95f5291d143e326935706065c442a28eb70a56143c8cd971d22a1466e32683032e22151475b852b0fc64546ada95cb1de6370cb878e168a1f19349ab83032e22151475b86010a1e5c74b68805c8a1f5434326935706065c442a28eb70a5618040a087e32e0e13f428796112dde0714b5d91508a1f0afc87e8309068e15cc28750fda7e6154cb02450f86660a6c1a08695043643f4287919aaa1b19349ab83032e22151475b86012a1a5c7434583472d7e0a0c9c1571d8c9a16bcb6e9601803600a4a83550d8c9a4d5c18197110a8a3adc29587e32e0e14ac2a2971b2c023bec09495f52a1a0572b83d7071a055806b8d93a91df622ccafa96012b895c6eb538cf89d6f193475b91410b5e5c54a8383f700362016051821686270c4c332880710095c66085800910f15c5e061810aae2b16bc32686310c6a19bcb89d14107ed5c4614f8258ae1f388c6c58d2f1c095c3617d93baae171a242d156a78aa65a9ab84c29f04a20d1c9e3c27b043d143eada9707275222cc42f86d504ce3aa4afa95c522fa4f1c28756119846302cb679610addf2e04b778bb4ada75b4c5e9855324dd5c1e6148efaae0b1884105570386d20fdaaecc54b2bb15c063608730adff11ccaec4df1ab1237342aa8df0ac2358445fe56fd8a921672b62d6bb2d895bee27c859cace75164b395117ad6e445ab7cc27f03e95afe1418682a33b2f542aa8bd0a337467439b919a915f5afc4574f0b8dc23c2a6d7d5e71b5e56d4ae58ef31a315bde45e8811066e2d741458bdeadeb16bc32687e30c6a06c4b6e52598a8a4962b79d1c723ca1cdc8f3525988f604d492c956bac0e149a92cc5452d3e148c1fc813524b15596ab595651b455bc60998522addf2e6c6978b70addb316c63084d718d1448e36a91231dd55bae5b8845317455ba637996c1ad961b2ab54d6a9197d5566681855519dd35ee6b38d891b0a35ec29a870d0c7e55646c54c4b98965b02118cd59177208c470251f5a3ea47ca8c9c4732d3d2ece5d28b9116e6347c5d941ff838a07fa87dc4d5232643ec6c1563b89c2330a6d7d63b1b5d5b9e17696e581b21b2ab71c09501260cb2b70d6d10d2d5b7e0e28b5aaafb088437f88bb10ee4a7cabe56dd8c6a19c410b56db979a2f645ea8d1f17a15b66b699226ad970abcb6552cda59a1cc2b6bc0470fcd5b565fe8c2b09aa302ab69cbd90caa2f6ab68c095012e1a0ab67cc2b0aa6308ab66d26f17b930966168c250aa23062b65c2b100555b2621d8466ad8f0a040fa52cda59a015ab62c7390dba3442a41c1950b2714dc22985929b37520c6cd56bd8a9e5a7a761d3a9244e22ec43b8ec30a6e5af42c756c38c7a345a6a8c4670d2d1da638596c11aaa352c6a895570a6e18f43b456c1a44e5afe65e86551975312e9d493f311620c3c9128c4b2aae3122761cec31a015af638586d51d52114c31e8ccead77345432a8d10ad731bfc45d88770a6e163cafdc45319a534be31e95fa93ef27dc69756b188de156c95c56af8a96487401580f30945579eb5896af2bcd5a76b4e8d04ad6f33841ba8cd0ad6b362c1ba8dc2ad671b2417456b19b16370c26a8e16ad5f136c26b8d7aad5b136c6625639a38e469c19a90f69b37363c2ad8d9a945358e451a855b1451584e7d89612947b28f42a88a32ad5715542a98b8482bf0acc0af56a9861e3132b53cce119f2340cb088cd091af14c465a47fb8ff6235ab52c5491d055a8e06880d30d954f3607693ccad430ac4174569f8a8a1482b4eccd323fe338ab4dc1a506e147fe22991fe9c1f2e8c0f38e0ead3301dc0b15697814a01dc74556958db22e42b49c47b0a45577e17f95deab071bec9d49582ad231b5c6f251f1898a47c28ffc37509aa47fab47c64b060a1c4cb46c5490e6149be93793d8ad173b2c3d6568980ee0952b43c30f11415a0e1828077053a09525facc0f17ea13444e14d2fad0634ba4fbc9f7098a27dc26f89f8acf759ec26284df144d5a1623c83f8acff59fc26284df145d27de69384d313ed59ee50c84d31b1959e6b3d967909ba131c6b856839a72131c501568189b6139c50b49bd937a2fcc27389c0937b133c26989bc8b9b1b6c2e64c019802131426f89c09803300426989beacff36542698a2097e32fc426d84c517e52fc660084cf17e15266a4c8d63099e365268ecd2909b63472b3ec3792a1d59ee6cb8a2309a23592b3cca13098628c24e6cc0b182e131c4e656778a6220dab3ac5a925ad56a60e695a8ace71b746f15147a236451c3109150ace3445489b8621225d59be2d48622a50f156c943566d88d62e12b35c107211559a62988ea8accf1c2c3868dc0accb14c46d05663861e0cdab30c46d08d634c2943c46f250d59460709650acbf0a2c893565d8a6214ec6d150838e0a420ab2dc56b0e993b4e2a48ed30e8d55ae236956aacb3152c2515657947e) (q (ReplayFast.packedGroup 6 0x134b7a8f431832356461e8bb91b1638841458df3235939b62ec8e6d1832356461e8bb91b16388414581c5224237ce1cc8dea98333064118cce316ba191429d82309833303461b8bff0a764b24459884524f23062206c40d040e19342d7955502ca4d5c6bd8df306da445e2ec957100b537ce206935702ca55541038d7b0c9a37cc88b8bdd2ae216bc32693c50c625bd47a18cbf1a2233445ad828b19de0e642eb868b2359445e2d785d907022f741d48d1119a22d6c0e2911719dd37ce206935702ca55541038d7b0c9a16bc92785d91be655c4b83524fa41e10326f9c6891be546761cc83baa22f0e6417f912c9af719342d791830bb239347e4971f0fc61a242cf85a3093e15f40c1815c881b16bc3268d7b0bb207040b2840d2d6e445c5e78375179910362068d179a2e2f72206c40d222f30b499d8ef7a75222e43e489b51d870a2c1024df38ca64bb49134d7b8b5e01346bd96049a2f1c2c6708b5b0c8a14ec0e28837249e445a616d33b0a7632c2206ceeb116621145e7853b091611ac5e842078c0210341038d192b960fac77985371a090fae3868d168463071475c420787d619342d78207233a1762103c40d07d60db41038d190462341461683e52326153cb5c4c2d8dfe22cc41786450a6e57ec20b4231987a30b461b8bff0dfe22e44128ec2840f0594206836d2e2a37cc10392311dee08c461e4ef78dfe22d48dc8ef6a4631c3c67d4ef7917220946168c3717fe3b0e68f8c18881b18042064daf8a6e14c46784d018cd618c2206d2310e1605942068bdd2b8e32fc6818b5b13e614dca974ab98e16345467c83e71b5d103655c923107d65554b7f840c957348c438583eb06da34045ee95c71d8633446818453157214dc1f288991dee464a761c70b1a2a340c67c83e7157134061f59231295e10348c9854f1d851036680840ca41b2d645ab8b510c7e205a680d20d18523404678881719fd41c683880570e6152be0b292310c9a5424985547b997e340ca3d96cf2d992ae666884530c8a14dc55c547b99a22d6c892c453224948c6918947a900b06c4402547b8c9a16bc2ec83eb233b55548ce523187d6483e1c3805aa41b1914ab451b98c8a20da8ced6ff23075c5485f97209f93193472696109def153c77b4daf9a2a18fc461888f2a2234421f5c3eb1a32460c1f58fc92c12571c8ce86011b5e46e4234911719c146e6b0495c7233a226446a969f0a9e5b128cec53b0a6e36b28c3c64d2c01460e7e481652a25446e2878696a22b460c91891149fa752bc10b4eb78b5e3adcb024fc9ac4216bc0b293570c9a3f24026971f28f61a2427982ff2e353f262d7864d2c0a17646bdc0411af53ade32685d9009635ea716c06f2c7535ee3268eb72a0d2ece8a083fc915f22bc8c38fd3044e449a457c8af044608ac7e448af9f6e089488d4769861e2eea206d6d317a90fae0b286ff11722094300920f115e19346d7972707d63304ae58bdf1af655f42a7969f09e61b1423c840d0d121da4026969c8ed317641b6965f1765103630081650dfe0fac9078cc117be35ecb4997271b5e22e441287c92d3e13cc362840d03825bdc19a820516b9103632685d92a0e483400d821c87d75c9c9078601115e4d5c1f58ec309e646743b489b505163f4c20691b8936b14ec5a647699df626d4afa43eb82ca0fac3298e2d244d0faeb93920f1b5e22bcaaa864d0d2e43f43b483eb0a491da6457864d0d2e059490786010ed25bccb71880329615bce2a784f305fe5bcab93d20f115e5c96326940d2e255a4e45e8811117621dc95185931749483e9078029003a45040ea9604a41f483ca86c03f00b551eea8681b10c61483e2d7864d0bb20104a834fff8092059a716ccb70aaa32ca04dc09101360a924daceeb11761b543858ea90c7e3404667947b19d922be45781652c42143cb8986011c5a26d4887828726ae1bfc45c88bd104a204419b8fff241d55f6abe8eb90a76338a907cbdf09e65a74906c36d009a2ecc0e291471a2d3ffe761873709e63ffc90784052419502609a9692a21f09c410d48afac4205943008e2d198226d43b484f3115e1cdc8879409241d5c4e8a083f88a1f028c2874dafabe236bab83d3c50c615a9e13882770c6158862d7864d2e0e58148a0868b2a0e18c400d95c584e2085aaaac54b0a923ed42a495550a9615142958daf8c0236baaaac54b0a8a0594ae2919fae42467aa86c6970c62119c04a8216a1fb024cb104daf9b5e43f4aaa8ec30e6e5432aaad5c719c25adcaaa8cf8a33f5c7cb8996049fab467c7ea822b2251597e0e2965ea653027c99455c5ae0e3932838d6e320e126d605f89b49c5b5b44716533b8c8a3bea726c5af0c9a176434587e30c620d7413883f70a1f025c1524165a6ae1934367830302ca1524b46816302ce143c72693f082cb0c0c9ab864d02ca4cecb8e9710a67719342a5850ea0f345041ff450f8d9e0c0c39886bf2d4e57142ec416586064d5c32686cf0a1e41e439887130e2a571414f933b04aa015ca4d94b502c95c8e0d8821cab8b0c0c0b1816707d2228aa86d50d2b895c86b7a97132e3f1934337940d0fc541e628790792e3b074c02d571b9fbe478c20991ceae1f02540518d50ae0f42fcb77c64d0b5e1a2c31856d583024b4283cc50f129641e4287894b0a8a4d5c0ae92d1012615e24a5c0251295) (ReplayFast.packedGroup 6 0x36eab59c6bb2d655ce613e821ea71b10e41d550a7a0e21d2a80ed38d24cd3e9e29e88989f273e4c0a381431f4d3e4e7c98149214d403e8078f6ea037007402c50159eea40540a29022a01b40340a2901aa01f40740a2900eae6f3e940a18f8ea14b051c8524987839207145e2491f930e073448f42db83f207d416d81b8ad475a8c07b57358606058ab99c1bd042d5cc62209348836f06dca05572f89fe04e2b96c1bd10515cae1c6802701ed5ca675497278db61b6462e530b886e4c2ab90c3e50a415c7e09b94638032518ab8ec6391d515c6e03280631f19518e013838c82bf00a4013815e821305b4b8b946302115c5e08d8f68a603019412e822326015c5696c85a2ae0f457c16291c28d0f02f434356a5860a192cb524abd95fe267c0ca8abc9d1f02c474756ff952a29940f38afeadef06dc13c81f2ade700f407d56d9887e0d8c1d648cf801a004c46756d38fbe43fc2ec56cf86ba581ab66c433084e163ab02c6492c095b162198668ad73013c02882ce8223193c08856b7a6961d5c2389716ad6b15042b38522a9270a040fc538581da4e129e9c565292614829cbd3d30d364e5a9e9d3d30df55a76077853d22f93c6e2a88f1aad271394a61520d8a8e4832b48c0e111e91ce636b86550e710dae36285230a4e0dacb0355fb8e2a57ea600c44107ed273660089ccad1b4874250466fa81a19bc31748d9911a2362b39c3f50a4159c629f948ea7e30c049f8566f8a7e3bcab34c42f26cd599621184af26cd597e05e8c4f8312313ab1dc06d04f202921e0c3c100055886062816b025906fe10d8217037e18ba73ec17b1cf958162d78630ac0319b4318544d8a865132410c845104157fe18e82faabf7151474155d1a2f223caae4c64f24bd55f618495fea9eb14d4a7a556d8c560fe2ab4c58f089a55baaaac537113154be07791aeaa4313948c94ef59dea500aa84c54b250952be1818136a93f14f4249547b87ae129aa2bc66d0fc5503ea0785d88277068409d945680eb00bc03a429584c60a5218bc175062d4bb608d92ec9a03191c68054598c7659baa29c7111e6d5026315949ea5eb18ec97a455d831215723ebc0a90fad4fa62a29408a7c71c2c91843eb8e160faa7a3c5431e8d48ce386923285871c3c1615345809e4d123bbc16f0eed4cc602793e2a5db05b4b8b52cd807e4aca46dc58f11b64a92964c29d052e02927e4c5411f91493e374874705063f42913c03d00b14836275859c8d031bbc3408748a3e314eca9051ada51a59343968696a33f15b42cf4ec99d921bea8c9c0e712393b4633a8ed0a2a319d405251178ad606aa838c321063e02927e4c5670b3d3be60c885390b213bde2a9889e9d6f01dc9f44e6d8c621f642ff4e038a6a3be26f4cde91c2a15447014e4d9bd6362c2618dc2929f134c273894e9af71b54b39477386061dca68ec46d0921345e29d95d0994f14dc74b4c4b88e611dc968404d809a0c149ab8c4b2e3a07fa625c04d060a4d5c32685d711af00b412c423187f6015a10ac5b3230d07fe326825704b2176414c85b30b5e087a0b2d4592d21055612b82590532087a09ac555194d013630086cf0c9a4d5c0b29555026a12fc1188c4b11ae013410a95131a322f740aa81fe98970134b3c813482ab11cc78c81550a4d013609a804d185b334c27389f4842b19342d78d7b22e63c647a3804b02aa0e04a2985a30ad2085240bc6712d4e1a5a026c135097e013440b93071e310856b578e7f042a19c43184817a6ae0594aaa8135097e08c40268d7b102e16742a7926f0c8a523c298915097674ffc9f948d7ad1a4e543608f48809b08c409a84bf2aaa4d5c02688d717e22ecc68e967e976719342d785d92dea16742a7926f0ca618c49e280491859235e0268231026a555446b84bf17e24ffc322948f1a2e14ecb32404d846204d425f955526ae01345d98c4b2cfe2fc468ec63f27fe345ea47926f0caa14ec66e4c4b897e3adcb028c2d8b3a14740ae4bb3809a04d40b28c2d18962fc4a4c82ff0ba22ecc8c3821d241a0a2c0e2911f0d1659c2625cd1d1a2e1914ab64c2dac42467a118c1350462346455cd5c91a09103636b92c2846304d425f9555046210347a38fb4881b483c7da8134846304d4206823111af19342d791830bb110360b28135081a235c8fa8134881b460c7268fc90fc6194c34491f528f508c68fa88d6826b180409a8d1917be08c40b28135081a572c1f58d191572544c7369555241e081a55ccd1319f61b5cb3448d783fe2f72103c4730a4e0554253413582ca1034a898e6d185a555409a8bdd03fe11cc29381551e324c2425341ff99f214c455c413582ca081c20695131cda30b432695550daa3bac45c88b10f92489477b88d708e6464c293854f0ad2055409a9227254a3c6432983090b321a5c1438c4b2bbe07840ff933116b1235e46b8eeb11721f249068f438516071410248d78c8a235c77d4ef7adb2153c8c9881797b62f4c40b8bd89a2f2fac5f28bed102f18f440b4c2d985a345a736c6cf0c9a081caaa81652d1a39b402b96e30af130b620681651e8630b499d89b5038a3bda7a1c6d50e162f6c5e78bd10c7a47c2736c64d0d9e5a3435f85d9259a41c460cd2d90d2d1036206935702ca55541038d7b0c9a16bc9079116881b10340b2962118325ad41188bde98335c7c2d7864d1cda))) (q (ReplayFast.packedGroup 6 0x176c9328f7304f23d9403282731ece0a047bc804f04b643cc43c886d0f5a199c051809f0e661cdc7bb857b0afe16647af8f75066a047c0ce526584f23d9403282731ece0a047bc804f04b6028c04f80b3084e1cd49e08807267e198c33386210e661cdc7b88f770afa13fc28e8f5d20c604c2005c179009e0b14004936527121eec00781f0801300240059392852302cc12d827f04f63d8c7b2883f2f8a3d849b9926505215f9612d827304ea3d8c7b581a5058a4cde0f8878f266d0b860b6816f1eb60b847b556e581ae5b92bf1cf712db23dba920c42524815e460c487450c565e442be57e18c2e087ab8cc83b10724d2cb8c57df802e01bc0488f7100b20f847b983d12f9e3dbabeec0bb01495f6e0b7826110f15f66032826726c9515612f82651ece51547b257d7887a1d142cc857aafab10842138f6f1ee23de42f896d8afa70d8c91c57cfafa65f3c7b357d3805a426abe7d7cf2fa305b40b58f5b121a3d72be7c1b700a6019c21080b110f220e4be780b12f6a3dd2be7d309213506de12d825d04be098c7b28f63036e3de2be6c3b11eda01041d7805aaf970e9404b8058af8710bcbe18f768523088c14842d985b23da230cc61900b15f261698f68af8f0d541a88f6f1eda0f1c97153fb80ca4feabe2c1fd2f773d8441f86c31ee520fe13685e1086202cc9c58f751ebe5ed41da883b107e4d8c436839f0742198c1a6835509565eeabe1c42908463dc47b9806f2cbd5f0630b8662af7f198c30b83f8af7b1f3c7b857bb8c2e3dc4b038f76af7305a408b45ef8bc20d3c21883a28bd317bc2f4552d860a01dc0b34fe9aa5a3fa4adf4e31814a3b4471881aa9caf1c3472b57b189ce138450d57718b1a161486d56f1932a266c26b89a2aa6f19144e350a589be13946d35057a9de54dc82b500ba14a402ab54ccb9061e311a624ccbb061e31223b4c76917bd5666b548d18a30f487c65250578b4e179a828d05101ce03b453c5051937e03bc4c64ecd8a8a5bc272bc70f19ed38f684d905087230e4482b840b1ee50e4620984011ee106ee01481bb230e0e42704ce09053e38f2704d59905420a7c36896f31c110b2636782c89c131c9c36682ff00ba323c72b8f27273e38247664e3daf721a1c6ff93092f625dc471e57b98d9a0bfabdbc16d095e0432bdac4230b1a0ed422b57b381864d12bd8c6cd05fe3c7a07ec04301f95ebe02580fc9d331b3474c4e578d9a0bfc72b5765935a03bc4c54e099c1239a2accc01905420152704c6cf0d9a5664bb284c51c1207245d155998d9e1b3436884c1099656621d6c44707595eb62628d6aaf571b3c3688388af534164998801107395e9e4cf80ed15b53bc62368ef10a195e9606d8136a44f02f491357a3af462b4c26e8ac6af4713442638ac4af430c3c620579f963a2d92119c64504655e7623784b6af371c2c669579981760172bcbc5172e614fae07793eaaebb11ac262848ca02b03bcbae4f9b9f36405247ec53f0a7623f2bcac4eb273d5e4e2a49782a9f7151c2758f0c926b1c3c49a49738a6214dc4b947bd80d201b43de51ab89d623d24adc53b0a62256a80ed01d120d218e1f3863d10c6143280bc53929f540268d590089f433e848518147202d403e0c580e7202d3e567ca900e9d1b14e474657918af65e3e2a08526af1b05140cc578ba6c60e7a9efd3df057553160e49481a9024ea242ec72d0cda5314b0042b38052009c15946238c7a1c3423783e710ba224c31157898a960c0ca2957878e1a18f429f8898aa4b18eca92533da5ea42cc443869f267948ae91592f4af0b1c6cba957838e221cc2bc0d78119e214e455357818a6614b4554577f8a6e14fc554577d80da01bc04752818ca20e1c940577b84ae5de605b807caeef0ab407282b88fbf44143ef8630aeeb14e444c577393aa03bc4c756ad8c824e5a0d3c1a1034e0adaacccdb503922e02aa0c6db2586545298ed5992a82309a756c6a9056d3a8640a88589cd312fc39387290d9a4c7408e81212d5a137c2728ead1cd20bfc17d82d5068e323c05d8ea100ba4e7cbb2577188263c92bb2c6cf0da2369c0e48b78ad5b0384b5687270e5237fc0b356ad81da5d9298ec6cd14621b4450b977109121204b568609263a28b2bb8c6cf14555dbe97994eea85b190cbaa531d8b4e1b5c37d942d11660ad443f85ca9ea34c742e34ebd897e3a7c75e85870b1a3d42bb6c5a72a615dae2d39158aa1f18eca8757698db63b22bb3cda909ca287abb2c6cd0da2288c0738adeaec7135c26f8a40948f03b456f4a3d89be28aa514ca29147a291abb0c64b0b6a18c2b16c6e52c595d7e03b8258aebb14f4929575b8da2020e1828082aeb3071c9ee575786d214641ff5755839a4e5a16ec6cb0bfe06e416e4e8780363a1a16ec27f05ba07caba9c1c9272d5d460e0922cae9f1124220879e85570aac15c419b8b12066aad4c6d50c8656a2ba6c6d10e2a150c398574baa4e1edc94e57498aa64f62ba3c6d90aa249fa078c0c302da03c209cc5410a9204e2b9dc72b0e5e0952b46c54b2d1951de01d9476a86f2f5c0e48b1a903314bc23685a906fa50dc1f38818ae6f012c2505293a4ee11ac949519188de4642680c5b51a014296b9d90a52e6d5d1602187e6ae87033c0698522ae83152c253573f8cd61e7ab9ec7290e4e0582b9dc1492e6d29466f18a51098e) (q (ReplayFast.packedGroup 6 0x3d8c060802705b215ec1608f710ac2493427f81308583009c0c7857b075a3dbc0ec80d51eba018c043817504ca3d8c02880d701b2007c04580a505b21cd4281877d27aa094c9f09339018200947148e2506aa112c10f86831eca1ccc39f81a5062e254c365837102620b1c16085a50c7e0b0a225c051011638a4712861707da13fc3a786cb0c52112a3a7c73f0af915ee0c781d901aa3d741328f63004e007c04580a505b2094c99c80c11eee15ec30ec96b1ee115ee7ae83f90ac3014430b862b08975a6c7b242d985b23ddc21783ad1edd0b6604583ad1ede108c7b982d908523dc216cc4652c0e19b42bd4253831e076406a8f5d02ea09947b1805100c6036406b80871c52389473c82d9084610847b78f7104a65b6216cc18f01aa3d740ba8063010e09947b1805103b239e400f808b083e083e05280bd1ee5076600f808b014e5edc052843d1ee5063e06a8f5d02ea09947b180870182007c012808b1ef2076405397b7014a3dcc21c843b086e3dbc7bb8f710bc21cdc284818f113a20acb6288bf0c2e087c7b2418faf6e3dcc21d8f77086e3dc42848089267221ac0968561031e3d7a0eccf7903b203547ae8063010e05d41328f6300a2083c3be886d262a009c16c8f77089617847b796d9075248e47b883c521263dca225c73704ca3d8c043802501165b1430b821f1eca112c85742d9841e009c30e8f6f1cee09947b185e100a203547ae8063010e05d43be9315057e42bc0f881ef1eca0684be28f61217e3d9a107c431085a5f8a0ecc08b03b21bcc08b41d98bb63de406a8f5d02ea0c241328f6300a2018c06c80d7010e03040138019004a38a471286cb0b6a16b410f8f65034a0b644a9820f044218847b887d31cf24fec99c813103b213fc7b0924d038e3ddc3a787371a191f4e013841f07f10b66031808701821f4c9ba9339278204c4218842d09fe3dbc9368f7084cb0b641325331afc20fb280fc02503e9099601281f2810f021c12d802503e6021c1328f7904de407a132c08704b60094a0541098e8a5e4423d857c810f3d8c12f8f670116007c12d97dd1ec64cc47b982651eca097c7b3826b1ed609b47bc808704b60304012808b1c5238942248f77266e0cc4196821f057e0ac47af8333068218a42c496e705ca04247ad533784da3de41328f6504b6009433e821ea66309b47bc808b087a5152980c7410c521b2a92ec7470d7218ba920c1712481441613684b30bc24cda87fcf630be6441241dc08b022504667b783af1076176c2f08f6307c643fc7ba8f610232232a41dcf6f069e108c1d7839f26c620ec465525b9eda3dbc1a7842300a601bc1d797b7011611043458f791ebe02ecbee9435289e09d47b18f651ed617840b7978b2fb1225e223808b04ee5f7400b8896a2a35edc0288f5f07c64c247b6816907623ddc4859240a0c70a0c7af808b01760d04bef9151065d1d4613b87508bef09a4b8241699ebe5f3c7b8844100de022c0b48f67017650d43458f630bc23de20b4c5db02d24e2c7b081fd1ec6017402d809524b905a67af97d102d206dc2ed8f5f2f9e3dc421197b700a638a471290630bee3d9492d8f790bc244147b1525b812a110431596d12eae1cfca1c5063888201bc21197b700a6022c05290631ec617847bc87af04fa3dac7b283352601418e045963b05023d947bc80650446590a2fbc06504464bfa1cad33107390b8605e805c82d34e2c7b0410da62a42ba045c08b075e0b847b780a101260e52045d7ed1ee6022c17097d481175fb47b9816928323d7c2fb8f6b030a06040c48f5b20c63ddc045925b1eea12b408597ef0f25022e04597ed1ee65edc1708f6f021a3d8c0b48093023e3dd41e785792f323d849b88f668bef5fb47b997b72832022c7af810d1ec601440b4826b0bee3d6c0c392411eed17de0868f6300a25fb47b997b7011605a413593650f760b847b782c503e2003c2fb9345023e3dd2045d7ed1ee65edc1708f6f021a3d8c050806700c6022c7b88f5d06c605fc0c081831eb63dac7bb800b095a0e941e78f74afdf210446557b781623d7aa0cc5db05c23dbc1e882e11ede02841d542e1afd65fb47b982e11eb605fc7ae806302d204347b180511ebe02c40c28f6b04d6061c7bb83af24810b861708f7524b7024c9bb42e19ebe5fb47b980b105c2047c0868f632f6e496ca0c57ed87c25fae049805ca87306f410f5419858a3daa974c0af1ebd496e0b48185030206247ad906328323dda80fd7c91ed517de0508093079e0e56a1c8058821b04347ad8093013e015400d82d903e50436086809f072a07ca086d2e90bb63d7c04985f30bee3de47b7810d023e01741f18f74821b10c404985051eda0afc7af925b1ee60f840868f6b203e5fa605786951ecd496e218834f01620ec480f839f1ed6206c0c0818924b6418c73e8f76a5d3024c04f92e903e95f9e2a384a6874312cc1d0501f82d209bc218901f09663ddc0c18f5d20c6018c9a2501fa662407c0329393801a3d941d185db22094d9e15f81f28eaf146431b975685c35ed44208792823300e41a780b10846014c41d884126c659949b3839f1eb612ac2ed8f77220a061c7b28065034609a43ab873501820b8408c525d803607d2086c27f017a3d7c0b697df25b20164b2f8f6d00363ddc1a781f50966176c92e810ca4cb108c3448f72a1e7) (ReplayFast.packedGroup 6 0x3d6c0bd82e51ede12cc04380c120b24e24b8b82bf058a418c7b5410982ea3d6c0bd82e51ede12cc04380c100324ba47af81691ef204240c7d059023e49c47ba4109804a04220b4d2e902ea3d6c0bd82e51ede12cc04385e12f8a037a084c06500ce3d947b8827d27d9037e68d88cf0745004e1728f6f02ea3d6c027808700c605cc0b48f6702124ba42ed80131eee12cc2178735103e0e841d183af069e4e547b6401380263de41728f6f24ca004c7bc818f1ed61d140b48f6701be022c3aa806303d63d8c0ba8f5b02e605a47b392e90212176c9b88f6105ca3dbc04380c1271212bc9c58f74831f05a47b381eb1ec605d47ad82c5031d05a60098f79003e022c13b81d92fba004c7bc81751eb605cc03182e51ede013c043841f0886112421e87351ee23ddc7b9881f034104260098f7902ea3d6c0b9806305ca3dbc02780871ece4ba40b48735103e04242218449087a3dc47bb8f7303430d5425997cd073904267b392e902ea3d6c0b9808700c6013c0b4873510de07ac7b18109058a3dac15f80df00263de40458e6b1eee0cc41728f6f02ea3d6c2598173004e1ccc2b184ff0a120fdc7b8416982ea3d6c0f58f6302120b147b582bf1ece037c0098f7905ca3dbc045842f1cd63dda084cf6701be0b947b7818f1ed65f0c7b3818f1ed64ba40098f7903d63d8c0ba8f5b02e6018c09482e51ede013c04380c1003e022c3be9389262a12cc2578f771eea11243d7934d2fae04247b98f6507c605a4857418f81be4ba41b882e51ede007c045841f0846083a06fd2e900263de40f58f6302ea3d6c0b982e51ede021c06080270116028c141827d1ed63d9416281ad06e204c4217842909fe3ddc7b883ff0cfe15f2009c1eb1ec605d47ad817300c60b947b78431031e037c05182e51ede07ac7b185e102ea3d6c0b980c1011609c413a8f651ed60694bf282c5220a12bc45b80131eee3dd43dc97b7267e3dcca11813081bf0b947b781eb1ec617840ba8f5b0116037c0d092e904923d9c1628f6b062e3da20d0c2e51ede10c40f58f6302ea3d6c0b980630342063e0c78f66834305d47ad81eb1ec6004c7b482c51ed60b947b7843102e6021c031804f0efa21b406f85e10116504a009c2e51ede10c40ba8f5b02e6021c031804f0e6a207c3be931503d63d8c2f081ef03e25f1400981a11ece0e7c7b083af0f99037e1728f6f086207ac7b185e102ea04a47ad817300c6013c04380c11c4e0afc15880df08d209243be938903de4c5425a97c503e206849f387c3040909261728f6f02ea3d6c060801f0116029cbdb80a51ee610ec21b8f7708563dc20f5c025049207ac97494431ecd07ae12483c5004a112c13f82731ed63d9c0f583708897092480f43ed887616642ba43c585ca3dbc00f808b083e10c42118f791ee60a0405e80a484930094124827f2f9207ca160c7450411092616085db0bda17cc12482e51ede3de421881751eb605cc031808701824e242578f75078a50fc7b343c58bb63dac2f98f790bda09241728f6f08620dc60ba8f5b00c6013c3bb8f5e84930b947b78f79086205d47ad817300c6013c04380c1004e009404582bf04ca3d9c97481f32dee4f043be80a31eca4cfc436813109fe18dc1ff8f710c4225ac33482491eed0c5e1a0832685cb0f4401380192f950b6604b83a485ab05d47ad801f01161edc05f8f6b286a0b147b142c782da3d7a161c78f215d0996139802526cd094e9c481eb857e07da0d6c7a10c364f543ce87bb034a0b144a981eb051625e20bac1750032025402a418fa5d217849b897ba82eb036406b80271c5238940c782c3035a3de4129801f0116063c05280a702ea3dac1328f6301aa3d7404385e108620b1c0b58f5e858f018c0f782bf0f35094e0c780d901ae009c7148e2504a60b0e7b783d10bd5094e0ba8f6b04ca3d8c0d682531ef106b601380d501ae03640c7801f011602947148e2504ca3d8c2f482d9014e05d47b580511eba018c04380c1035a1b2c16187451eee05dc73c933912d63dc431383f88587022c19882d51ed106b63a082e50661063e0ba8f6b04ca3d8c02880d51eba018c04380c1083e0b040d6818f1ede0b0c129d7c504a5063e1328f630582063c7b2841f012e014406a8f5d00c6021c222843f088e3ddc7b88f7902ee142439a85032f8e2302129cf691d3a3d9a0d6c2651ec60b040c78f6501aa3d7406c81ad1ede111421f84471eee14a47b88f7902ee14243108253173106b61328f630582063c7b2841f00a203547ae8063010e03040d682c39ef211242218f771ee205dc73c933912d506b60d2841f01aa3d74043801926b617843e093fb103e05dc0d68f7706aa11047b842c1af6e3dccbf48f5e831f05d47b5818f1ed20b54bdc418f883e09947b1805101aa3d7403180870efa1cd44368503031e3de4160843f1ede1784be08025043d06b620f8097035a0e7a160c0d51eba018c043841f04ca3d8c02887350a06063c012821f04a73dc47bc841f00c6021c02887350a061df443686170fc6094c2848f77088a3dbc2f0866284a7107c013801907da0d541a88f6f1eda0f141c6418f883e0094223844908863dbc7bb8f710a120d54998417581aa3d74060818f04a64ce40ba8449088618747bb4175831e036406b8e291c4a17a400f808b014a094c99c818f03b203547ae817504ca)))) (q (q (ReplayFast.packedGroup 6 0x1d2a1b8ccc9032a32ba1afc43707ed0d3e0908e8f25d600da197c8370d42171a18bc6410c7a387206fc30101bd0c56021835e8247039c091962f235d0ba62a9873c85cb19143208c1c85c7191461142d58c6a110c9a442d39be2385a163c5691d9909960e4826505790b0e2b9829583121ff2148c87f0fde4c0c2e442818e264ab213cc6710f3109c6350922c84931b646e2820f8db21b5c6e4820f0c02371a107c2710a8e1b446e782490db21b6c63e86d30e920c74698820f06460c243a3856d12ca1b5c6e4869f1fd25d4c60786390c765e0c6e585b51cfe2172138c6d91b1a373c12486d90db631f43698749063a34c4107832306121d1c2b6856b12ca1a7c7f48279181e03bc13842799b9e092436c86db18fa1b4c3a4831d1a62083c19183090e8e15b42b589650d3e1a647f482b9181e1fbcb4b880b15c60cdc29e828724a618e476a4271ad2e2b8a132d1b70b95094e37f81230f2e22ea124c2491b9d07ee29e81fa84931b6436b86731b91083e36c8b8483f703a477641f3804e007407b41f181da039c56a41eba88207ac26f84e51b1d07bebb1976683d751046ea944109b2365a0dbc1b7148a288c2608a3083b3060cb1441b7836e590450d41b789ae3d320d6c4730daa3c6425384bf06da48aa0d2c2a9232506860e48b52833b1fc4ad9418f815e4bfa0bac4c502190466325975a821f4dfc0ae410d88d60df429d848a82130aa49c288b32445037e327974c81b71b1c35c82e8817f27444fa830f13c1022e1818346810f0ebc3e7401f837207d2004c01f1ef200247b783d1010b4d4c006c01d00b5002600f8f7901163d9c0db93871ee65edc7af80091eb605b40278423001a3dd41f1939527163db47b083b1010e4d949b18085017e3d8c0fe9150810f01944858f6503fa43fa006c42302da047c1da84af01b60034bd4401f81163d9c0db93871ee65edc7af80091eb605b4027842701be3dbc00f8f75023e5ed42579718803f3dbc9c38f73010e3d8cbe2801e81b7047c1da80da81bf0f44bde93871ee64e5484d408b9ebe5f7c04581091ef1022e9c38f731ebe022c44b80df1ede5f3c7b84109af3200b47b693871ee63d7c1e88f6f02325f3c7bb925b1ee1037e22182772fb9036e0b684af072902fe21183b11c89021e1f18f5f2f9e3dc4211943f00ba016c0428f67012a025c00d801d103a098c0fa886d0bb65efa00fcf6f003e3d8c41f85e11ec24d843dd87e9052a0ccc9d28f68803f0f8c00f87e926c60216211805d2612016c04a8f6d00360ec41a781f50bb60e7a00fcf5f052a231c1998f6b1ed20b4c9fc40138b5e1762004c0091075002e05f87508013009c1728f6f00263d74004841f085e10a40058f76801300247af400b82123dc2004c00b003e3de40d080091eee036c0ce81751eb6021c060801902da063a00fc019003e49cc7b3401f85ca3dbc00f8f630bc200247bb800b01b606740ba8f5b010e5f1416380de8017067400f8f6305ca3dbc0ba8f5b010e069404281ad1ef217840058f6b04ea09ec7b38f652f8a0a449b98f730f82207c86885ef1ee215dc7b640858146067400f8f6300123ddc1728f6f02ea3d6c06080852f6e4ba47b98f6705aa09dc138810f1ef23d943c885e1021906b60ce801f1ec605d47ad808701820a0c13e8f6b1eca05e4162946e834b067400f8f6300123ddc0098f5d02ea3d6c04380c10a3a3dc403381a5035a3de41418f6b02f250a20d6c1a500263d740048f770a3a3dc427f819d003e3d8c1728f6f02ea3d6c04385e10016437c7b5862104f63d920d2c0a3033a00247bb81751eb6030404297b725d23dcc7b382d504ee09c40878f791eca1e2ca2881a4833b0b947b781751eb612bc7ba801924e1007e00f819d04e63d9c97481751eb609fc7b5817921e506760048f77003e09e47b282811ef2019404382731ece4ba40ba8f5b009e09fc7b581790e6a140c0d288790f5a1df430d80a3018200940458f5f066a094c0bc85750afa15fc399819d020e0c520d2c0131eba0b947b784ff0a3a22fc7b8401f80263d7406e80270032007c0128e291c4a07cc0fa85ed2dd105a622081098a3a0fda06dc01f0116029cbdb80a508763dca004c02500123d8c084827f26ce00247b1810904fe05d47ad817b05ca3dbc25980131eba037406d8087018200947148e251cfa1e4c40f816927120194033800d1eca3dc41d185db215607ec31682e30d9505a601281a4821300247b180251ed604240b492e91ece09cc0d2c2490bb607d20b4cf6b02d20b947b780c102ea3d6c0848e7d0f26207c9a580091ec605ec25980131eba036c0278087004a4e24bec800d1eca0e8c13c85db034207ec7bc82eb0de21cdc4b7416985ca3dbc06081751eb6042473e8793103e4d2c0048f6302f612cc027808702d24e24bec939282d3004c7ae80dd1c5238949748f6704e60b6c2ed8248821300247b182651ece4ba415f81751eb605ec01281f721e607ca004c1751eb6002416281ad1ed500260848f6705ca3dbc0b48f790bc206940ba8f5b02f612cc04380c1049200249c441ad82123d9c1728f6f02d23de42f081a50a9e022c15f8f6906820cbca9382fc834b0b947b781751eb6030413882751eca3dac16282c31cf905a60848f6704ee06840b48f5e8343009403280671eca4fb47b8416982123d9c13b81d902ea) (q (ReplayFast.packedGroup 6 0x4ef2a1ac303069550a62a796fca847113493f51958c7a4652a0cd0d5226a1624898541389be540aa05c0e72589500e36893fb8a8e5e0a9fcc4f12569214608382a910a14fb694a8ed49e23150c78853e788460e729f0c4ff07ed4f560c592f6a7a70aa4a9453cb8c7a4bf29dec70f2ced4ec62658896a46718fc91953a58c825daa8dfc4f9239d46d63758706a0ff41fc8da84af237d4e4e2a397948fab11cc3ea5127a23e1c148934f31a9c20ae435286ab1e61408638d90e0a013152c2544f3ba5ea3ceca2c4f8b9f1640227d6cfad028e05148104fad8012050c7d64fa195e22b942ad8b049f173e840a481431f154e262a0854708f946968d28fdd01663f3a8d2c0ab015a46929c2c09100b1088e1118fb286b71d1c19842d986b60f1c16c4913807e244c02c809521ce06bc7254f9780c2019c7cb535d80c64d729b9c6cb0a33146422097028ccf109c13186669e9b1b647a6536789d607ae2a384a8836f07ac0db4d2988de34a29b0c47b08f200aa489c03f00aa025487381af12254d6e08d811d22014d4e3a4857ca68b131426b8b86a403108c213842124014cde2138456a66300fc0ed53178a6e55e2982c4650d2d4c0e3858d18a5d7192c2de82130c614ba629e80ef28094b4e221956ca56701b4a3f412f80c604ba956c1812f494a1eaa98e0aa4e74f44178526d8d2e1d1c05e83e12d91499629f853b1589496e29d94fe93bf496c93289df098a275a932c4c709be321a92dc9d518da134c63c525982ba059c2a296d4a4ab47d46bc84cd1425494ea7082b89f8b01940308fc4a47314ec1be94f129ed35c68fa8a311ae2138c6ea522d830611049698027287948ae32086451865464eb228c330c7e386a8c8c1f30fc12086ba785748773130c93c8821077145e61828ab0a2a3169c96b510586461a0287fc3670bfd43ce3368746a1bf1fbc80f50d18cda549a85fc18325f542be2718126a13719042f75093af42334a831c74b10ee153c77c50598cf21e7a46dc64111b5407e439880b032a407c9575057a266469c0fe9164a03f55f42c84ff5aafa4c8a7bcc0e713d53dde55080e713c53dd622183f6887301a4127432b8e5e10e41954f738c8218727b8c24925890a16a2d82849edf2acc0778ce2948f07c40778a189447288c0738a469447288c07789a29edb1b5c82b41fb81ce14f40fd86ab24a53dae36382ec9ed35e942df81369ecf287431d8a2086d71cbc39685d900260daa7b2cf63154603b44c84f6381de039c4f24d498c5a1b2a133c26b04ce454a485c90b1a922c040c58a429ec3264c55a819515910b4616883289ebf4c5c2904f5da2f20aea7add6a91a193d662048411082a3fd206bc0d727793d5609e8526896f1b6423785510df2552425b4f4d8db61b546444f4b88de56b476a4f139be238124d0c16b1341041632081048f271b743c94ef181625ed2776c5352ab53b762978ef09dab14c48c84ec58a824f4a337c6470cdd363e0128d8e9d6f0c0c75b4d2f813e34ba756c53d1d893a8e29c8ea2907f151c41f461981761862750c7132d49044614f81109d3b12acb344e7d82865882735c6472c0135ee3998d7a82cb1bdc0b24d1b8c9e346a732c5431db9396e1ef92269c8f191cb9f4e4580c25c6a0bfc17f260938a605c87fe9c4f193cb844e258c8e5b726e7c64f02a9372632695069b1f006492c4d5d8dbe4a1a4c0c6431301356e32195b69a5f0c7cb0e42078a8a081a40bc647102d059636a81649a370c04b884b6f8e7a59e25b6c52f1a5d2ade29e9504941714dca72436586b60d942534a0783ae076c0d8973a83b314740ec4a0180924aca4d0c0a92f1925e607b80f900963d1a0bcc04f02f21df24b5c18120d1259619f873092a703d407985b684ff09fc0fc490b921606340ca8abe9217268450048db906e3aa4440869b25ad233e7ac8d1e9183155446d48bf8c9e5d6a129c10704a50efe22983be916f19cca33489daf12013244bce5b280521ae2b781aa90b7193c14f85032e210efe96b8377077d1e9675486f90d421e9242cc19509b24f2a41fc4ed094520ee2a483031eaa511a415c5490b45041629d8f12820704140818f2e903b1b3c9d847f189a659aa3f4c74d0d1a0d1a3e9c70527751f0e32780068f83169c320925525ad1eee3688f4a8f73169c2f147afaae239923d0c0ef293d1e6631d864317d91e4e2d586550bc91e4600285248f1f1ddc0528571214d1dde2b781b48b7316d42dc821e8eab5ce412747518c8a5dd23a7cd9909be28ca39ec73d099e5a0239ec73d09a6137c6ad473d940a13145034735ac26282c6ae8a1b09a2363a334c1e7020e0b3a091c10702450bb617582ed04fe007a31bc5a729ed004e32480128c531f14100461d839217be453871d11061fdc2f745f38c86073443f87ef0bdf3ab42e445ed8daa5a4a2f5c535292917a62708eea8af75d4c5a545638996500a2b0c4c1021914a6946808a8a07075c0ed864f279d13a61ec8388896b033cb79444b88d61b643b240fb89d603ea217c16d033110ae07380ed156d107e31d967c874b17cca49413d826e04f40c1852080e301c4112911486cf0d9c1d243c584fe20021d1cb6d07460dd45b743a386fa2db21d0d7a701de039c50f408d8cda519a044c4e910b2216c40a87b1073a02340448198873f10bc2c384ab073a3a8427443959c8e) (ReplayFast.packedGroup 6 0x333a5fcc64f0cda3a54758871904f652725fbc313198a331c6668b4b08de53925f0ccd10af7332c320857b19952626164861492af1b44a84482192ae262450942c3a6220b0c4104ac98996557a4d5c4692d2126264ab8a0d0c825d4c4d5495792ae14fc6688ccb12ae32bc3208988829b053428949898626062c44c822911660c2491194ef0ffa35b24abc95713123f744c4895729fe2b245f085371af12f8638888bf06e213ec5e68cc9198a073429686d9298655ec6634ac99312255c29b8d769313255c4c48acf2d0a2b2a2e6c5a90b9926266658cd129fe1b44388839313122f3255ac4d31989262638d975492af255c5f08acf15962ad48e58f611592262437882f909f643da4c4c3132c5e18ec5668eb313112f86a7f8711117e2f84665864317992f865f083710e2253fc45f831317ee1c7444c87f71166487ca8b8bfc97ef0c4c8488d7e97c31c44a7f88bf17f2332c321949f17c22ef45fe8bf70cda4d1c184898897f30dc475549578626255c15f8bf9159e2b2c56397272d352fe6a7f8bf91e6619047554f338da21c441c98f3309a63342799c3131e662fca4abc31312ae2b3c5658ac70db25a6e26994d692af2fe43208956ad2731a42698c5c92af255c6348c5d09a65a6a4abc6f12d261d2c3a4856d0cee255ab49c323064a255e75584bf2d26253c4ab5693aa0e39fc41552f9a5f21c625fcd4ff0da21c441c9963b17f21914b49569b86265ca46344eab862633447558cc4ad270c4c6bf8eab1ad5048e0c684cd02455a16bc28a5cad0311bcbb6567da43a128a8e5cacf13261394564509fae8625e284ecaa10a66331a7eec53f0a6e2b227edd09f212a100484e4fd79fba3f6c20284011fad3f6e8e584131fb53f767ee91dd08164732b3cc25d22a559de8c59070ace75b54968966b8ada1d2ab34c08b2bfe0d2ab2dd2d12e6959162b5856d2c870c7cb4b564186da4022b1dcd7f141a134c6b554ad86da52b49f2562f9132407a428c6e710a154ae620952b179958862969746ac3b40ac0b050ff8d8a1b2487f56138ada56b41a356018ade1d32ad6c2a32b5956de346874cab5b4a34768965aab1b2b3c2628ac6992b5bf4415856d192955e636c92fcaae302dc9b6556d8c7a08a29f5c899106e22cc94793eaa5d3190c97451858a76580a869d0d32309557e2a88896a5d30734974555b8ace5ad4b428524aaa709ec7585549a65a56349b655058f9e17fa958c3030a8a19b43238e9505021abc359886b1d621d1c31790710a3a0a8cb9e96992e6a5d1434b4693860615142b391a325de5414bc1869308ca117483892b0a02319b430f87470d761ae43788523202239aa76dcedb1ae1541e378874b064a3b4aa82d1a30ace1ad435782c71da5189e33685671ae2189c30f86bb0de239ac80896b4a9ff332c661853b0c820c4c30e8b4aa583041496054f18382346aa72c1c90b4e46a61549531235153863398614a94b087cb9c827b0e91527e321863b17f539b62da8e6ca93b445c73f94a4a5f309ec38881bf036a5cb238cce9b0e3239aa164d3110ffa062433986ef0e22191c2da8e471a025d3c91f81b507ee41a4a4e8e6d05ba007415082c90e524be434b54958c8e16d4723974f247e0fdc014955e9e770f9c79d547f868a0c84964834a9e5f02cc79741b58d765c0c28c81b4a8df0c041a5545b8cfa549aa11c387264e129a95fc08124c6010c2535255898a35ca777cd6506fa35fa771d3612ce600aa313c5410ace1b1435c85210c4e35c2763d2a71df20c242a7861e9d6b16bc7354ea58a8613b4a274d718ace1d1a086d4f729420432496c1d90c5d1c662dd8c0086e349546b84313af360dc4657870f198e0c4c66485671f921c643a68321063e15043a386bb0a4211949a74719af361c343368cce86275e6c496870f198e1c346678371195e3ad46688cc509963b1c3778ccd011a310475287190d4a1a64350870b0df222e445888bb111a1fe443b8b4b03ce58b4165826f2d9a05bc1894ec78c8e19b438c86990eee3ac43a383210a9e4a34a1186969d6b0dc4657870d199e5e6c0468c41198a19b4303929d1d6a2d2c666831f03ce07e477787051dc53ad626689e29d4b5e6c1b88caf0e1a333c75a8cd10dd202343038eb118822d2c666831f03ce07e47524eb5af360dc4657870d199e02343368647257e1ae43778e6b0c5e333490c87cf1d6a3b1c2f08ea4a57f1c34667979b198a19b43a3870f198e5e6c38c86990a9e159c66484cb257d514603f8b4aa89f159c2ce4371a89e0dc46618cc92f36514466886e90e321a944f180ed09b2437c15c54558c8e1a5a868c64b0e610dc64f1837119925e6ca288cd10dd21c6480f84cd19890dc63878cc70d4a1fbc4f182b901c23c6425f8cc928a23344199870d199e5e6c1b894550a9e4342a2ad79b28a23344374870d199e1c642c8887b10223acc95754518e1e331c35286990dee514466189e3289e3324272891d01c213ec78c54518e32580c4f1544fa89e33443878cc72f36159c38c86a50d321c5c4f19603198611cc7328cc507ca134c911891d116603847bb882f2e820db420b844d25dd513e3878cc70a825e6c2b387190d4a167427689e3198a54a4661530d8cf24c3291ac70f2469510eb728112a8831a3c2d1425389a6094a3b2c6990d461d928f3d1d722ca17848f3543d8c82))) (q (ReplayFast.packedGroup 6 0x162c6a7570b99ce134c4f557098a6e2a52b82c53716015bb638596ecade71c2c3868cacaddb1c3458a56e78a7614fc5474b5f8a762d7a929c2a901de0df492956e58db21b6c6414f5f8a823d7a733ce6704a15b7629e80ef22f53d7e35c8f5ead8b514c02656afa7da3c62b54c6450c7a2feab52c53f15a14ab62b392ad0e955a6e05c8254ad2714c457943958a6e33f2099d6730266159c1ca56918a6231bab42c6a3091559ae2a08f5486630cc41a35653838a4f5a0c7d21f117a2044b438433296e598c0b8818e923b1b6c15480ed09be2472b28d1af1e16046ca5b564989ce136c50e55cd813e5732b17c70d17b53d7e36285671ebe35c2b06c53b0a62300aaf3c305103956e6b02808f0cfa0fdaac6c6f124e64b82abdd2c906020d1a7ffc0451ffd0c8e1918677268d3aee9b085209b5314dc29d8da896c354442a7972096bf14fc52f42ed96ce2d7c75d8b60830b1ae436386bf0d8a1b3c17680cd0226027c0c2957aa68b02543ff5191a68a4642abec33d0e6115a62a085690b3d334e4868cd2aaf716cc0fa80daaabf33542658cd8957b2af40c58191148155360c885929ccf399c12a4ebb8e1a3aeaa95c6f1064a59aa6c0cce909a627b251ecd81147a3642a8bd5171b26134c50f551789be131451648958c7a0f9c44a550988d2594aa82cef92afa4a9a44bc555112d53fe51f84d7143952f61bf96aea93f1904aaa4d678c8214dc6b354898a821cc2a2fc3252395514600c937ea50f4a1c6f6544fa89a11049f65447860615140998196a85306fc31954079e225c7ca264197832e5cd29f6c4730a864f567aa80cf0a4d4da62988ad4a627024cb06485b8602216a97cc6f709f54a66192832323954956368871508e61b2a921d48928bd488e01e84a6a397116c23180a4a3232dd42658b78a1bf0c8c052509d89a6139c6624d7d8c7a19046be49538a961b144a984a2a127006403c9258a1175cdc251501d986222627d5c6d50a5a154c93f474f8e9e13142698a249ebb14f4b014a339eba375c2728a329ebb132cb2447af88e61eba794d10508b13bf6970844928cd2b262968ac89def098497f4ea58a82513a6c0c4d3098a2872415c53d1df9159629e852f15e511662a4882b0b3a15b422c43ef8aca148497783ef07e6538a3d7c6d10e2a1eba6b3cf291d51357e385870d1c3934963868d0899a703347cd4c63863602925b9c46b01de3d742464acb8aaa4ec2562c2a92b7103c608d80f0883b10746684a1585f62dca20ec41d142a31046318ac515962ad655a89e295973bac458922511660c4c6658acb19923f74ab38bcd01be331c77b8c6786124fc2565cacb01be54aa565c5471dd622cc3688313213a559c5e68301050255346674ac598c610745628bfd1996319c6614ac5883a31046318ac51dd622cc3f7952f19852b1636d8ac525822b2a631cc41083a318a5dec30105012ece73b908a942b10743428be1142a310463191cb18821a145f08bbd097e151c5d94c638d0a360456886db0626190429f92fc942b107450a8c6319a61904932948e99a75eb46af4c678a7a53a2631ca150d0a317e92a8d66942b1074620868517c228545deccaf154252f44f14a1595a234949ea8a1496e70c0c2a49435288e4eec7d5818903024bbcb9a93690fcd107686f841d0606334c2a586d10502332c66785a90c761b54a28441d883a466c86f841d177a2dcc6658cc918be0c248c84c5fa7e254aa5b9c6851b02579c9eb81c916e52ef620e90df0d0a0c4c6358c6318b65bb46308eeb0a6a22cc62f83092ace4fc45de4c5f8d0a4074635441da1be0c0c2a4841d0da20a0462f8cd31d4a319c25f82fb10753a9636d830927e2332c8498cce98cf3bac45887f913c6331415488aa98bf437c1818549083a1b44140868518d6318c4e98c670daa3a94184969318bd3a969f88bbd280e2cd262fc3030a921b44468854f25de31742ad8c5f0e2a093220ed0df19a61a14665841d06124fc4ad48bcc883b330c752854906063bac46888b30a9e20bc42292ef089a19041be853b083a594424950df9882437c66951cb999246469218cc4a1bf32bc4f18ab513c6487c45887f9198a041c7854cd38d0a334a849cbcd280e2d2a80ecc61248631727b0c55320393aae29b8cc89077466441d96fc9d4b12fc8cd8cd328524fca5fed58d15892f868498cae8f3f54143cf468597c22ff43428d7785e60c74a338d6d8d160d225fbd1912c0d1a16a7f8be10dd235dc342886b1afe150c2398d6d0da21c443038f690a4e4c1c3f046859aee53fc5f08bfd0d0a2fda6b6cd6d17c22ff475294fe8d0b1b442a384ed248e1a1419e970b25391a1692387111d060934342929926253a9637486d10e2219b43238eb12a4e3ccc2a18ea512ca49b26b6cbe129fe2ff406f8711060235dc32787bb17ef181c5fb8d6c9aef53fc368854b17fa0c0c1408eab199535b66318a0d159635dc0918d6a97fb332c5fe8d6c9e6719b432392f91d6135b66578b4b179a1f160e685f305161f141024bfd8e2253fc5f086e9117e332c5fe8d6c9d5731046679525169535fe2b88fd1030251326b6ccaf1fba33245a58f7713c633140e484cd21be0af25fbcbf718812ff638888bf0a8e13b47528bfc97f31ba43368eb12a4e06245fc4bfd8dd233146638b4b1eee16740e482bd0a9e15b45fc87ed27da) (q (ReplayFast.packedGroup 6 0x2d946a78e99295634b25b2c10916ce1b6c37c88b3166b1fbc166c1c92a29042608482cd13a12a2e0c582ed81ce049a166c2cd02120bb24d5c6ff11721f247a142ed987e2ccc37f88b90f920bb47618bba85db07145dd42cd82120b3438682ed2cde2a2a176c6ff11665e1ca7f42cd8c7a1bdc08482ed05fa3cac74c971705990bb608486f705fa0bb459a89ab230a31ca59ac6f705fa0424176864f0dfe22cc182870d032618f4ba99555192d0bb637f88b310fe1c3459f863b113259d429b8105166a2cf459b84eb05d926ae2d4863b03924e624d4c18d17cd262e36d9515257a07f4af1491b88d2246a334d357260e059a084c66902121b6c37c88b10ff222cc300898b0fde26a4bc3899093530aa436d91b11352041c55249a9859e079c556498b8fde26a4bc3898a935346c452d47f18036016a334c6db0df222cc3f794fd02121fc437b82fd1e561b6c37c88b9111a22cc3f786010c1e26ac3348beb09f22d9489989a905164594a3091a697d7269ca558b4c8cd31bdc08482fd0fe23cac300866893571bdc08482fd0fe23cac30786010db61be445c888d11661fbc4d595b316cb2f642d581e70bce2f341cc8bd093571fc408486010db61be445987ef11621c345ab85ab235e54c44d585ab0a921b6c37c88b30e1a4c245b24be3a8c2524c34b46698db61be445887f911661fbc5a482a92b662f8c4dd866917d53cae2a4830505da0f8cb6247f1936a0424795860f0dee0bf427e91330212180410a81f722ca26a45bc87f081e703d40798ede9e57042430786f70a96180432682fd1e5644cc7ad89a922ca4be6a3081f929265c3a7adc6db0df222cc3f788b10e1a2d5c2d595312a1246ba795c1090c1e4be274cc3051a9b152c21549b5838255024d4c1fd2f32469a3f8c6db0e1a53622c0c3050857183cb6241938a8e1eec6a693091e5504263f881090db61be445987ef155646c44f6410982121fc436d870d0c7a5ca475441098fe2042436d86f911621fe445987ef0552064c21595bf1826271cb1188ab1e160b3c1848c3503ce1ff4617442b8fe22d520c9c6db0df222cc3f79515235e00d423f814111621fe437b82fd266e064c215930905d9064e38694f32ae63c2c2c094b701e2064c51f47f18fe21b6c37c88b310fe4f7431d870d1d5207244da442b8a960c143278d4c82131b6c37c88b30fde0424215972d13fd10ae36d86f911661fbc084887f27ba1fc40e491af085626a25b2c7ef055258da3f8c7f10a5652b23f8c63b059b1c3477941098db61be4459887f0fde042416642ed9d323cac1c942cd859a5c645b242cd963a4f72084c6db0df222c43fc87f105da34d44ff8109020e0aa499b8f5b05990bb62a4864f060a1be4459887f0c764f7497a836d1a9a07241764d4d8f761b04253891b260d1fc618286db0df222c43fc86f705fa564c5b289ff055234d436d8109020e152c167961d03ce1fc46a655938db61c3431d92fd0a5652b4a9282ec8213042469a47f18dee564c3f857b78a6e36aabdac0e90a7a1d947d3572da3622aeab5bd3bd1b4134ae1bc848e821f045c81589450126043a084c1091a5558867a389d8a98f18fcbba465795ce46c4515439b8b56195c1cd85e2a66f1c4445f53198c8a2f6a88ed7b5298e44746a344b781664cda138c4cb096d06ee34c8270835f06bc0dd436988820da2956c4cb2c41066e058819a9f2f1af49564d8f804e363a16fc0631f2d035e16f80d68207013c08140cb81965ada16ac2d50c6104ee028813a85d314b417453018e224c02713c3011c4d09c638b8270834b1b6c0d24071850e01c23abc0af2fb506ee00d81ba86d30da43ab48638a62218a528d51714a132b698c972c833705c40cd489798ae27746428c9b195a065444b561d928a5872bdacabb133a065457e54ad8dfe22cc3f7887f0e1a16a4a5692f4ab9f18ec97a95cf06da14ac25457ad81ce2ababc8c4e72f215ea6bd484c509be279abd4c9e52f4f134c66a542786ea47c4a138dc6a1ff1aec87f57a189ce133c517579b8c9e1eeaa27cef30eca57aa9f6d3ed07f2028407f944eaf2b395caf88ef2a55b1b2495696b4a80f0284a035791899e27e262fcc5f099e136c6cc578d99fa14b46794d29897e168c0db4d279a52349aae7cef325fa1b6436d95cf09ca275ab82c53f2e095e2e41b92fd11021a6c36c86db0b8e3202b2bc5490ee6033cb9a518da31a371ab2ad6552cad5db629f8b0ca88f024ca234b798a7614dc5bc5767822a251423b88f49d8b13ac7a384731d8a5abc1bf83f8aec71b6c59c56938a7e5a4a9b4c53f26d15d5e29f853114c55c7e29d971eaeab14fc29d8adca6d314ec9b457479902134c4ed5745819e25e2ba1c43b087a0d6ab9fc6d90db63202a5fca4d13b60c3c4ff50ef81c212fca614fa5a1ea3e9420990ee870b0e1402484a8a50f52fc9434c9f8db61b5c64f573daa2a311aaf2ccf30aa233a2a0fc4d7283d551eaf284d72a8d5cee13692409a2718f47034c499892344ab9cc70d16b15cde29d85311b395ca629d8cdaae4314ecb9056138e8a584ab72c6d72dc95c9e6db84df14995c8629f8ad8ae3f14fc56d4c999932135c63a54ff8c7a2a6a852d0a529fd5c6e6848ce91daa33ca942c64d0d9e4a12b8cd5b317d15c5e29b853b18e15c4617d8342ae1314fcb8447998a7e14ec570458b8f32) (ReplayFast.packedGroup 6 0x34d62a0955a929f28c46ea818d15d923ae051938287730dd41dc481d8e2a151440e48e5929e23ac26788e49a670e1c07a8f109a4f14fc53c4c5d9bbe134c5264c5789ce133c5154a7d8a7e14c453e4c538a7e14c45534c158a7e2aaa606d52b0de215042b38d710f22110c1fc955b17f7009c09b4bf38de235c25f6c473018e0d7429345b7a08216dcb744beb8dae1b6469b4be78e365444aab83e52d792f8636c953482675c4caad969f0d7604ca5e3c53d152d2ede29d969096cb14ecb5b4ad7981230548f88bfa95772a140778c08943756cc5354a118a765eda504c6fb116622d443f832e93f31b1425244918d4e12424fbc4c5258116961b685a50bb1277e036806904ad277631f8ef2939b16ac32a962c933f193c8f547d18a6e4bf23dec7bd1db25d7c05242699e2a516471b82690fa1265e397872d281d25ce8b98972932714dc578498b981a56cc5c148d7a6ae235a48dc46f2a6122a629b8ce691373e5c3654897911a179a32bd6611a4d171e38685a90b8e56f43b04605af0e2aea2e6c70d298d120638694d2821314740c19332818f11ccab5944c817f042405f80c713ba134c64240c7817e031c0848a2f0996290cbd08a112cfe1b6c37d88b30fde22d425f91af01c23c64a7d8a3b287a292a063c10909be139c26980bf0db636546b786fb11661fbc06391b115d5031e25f91af01c20f6c80440bf82121bdc05f89df018e02fc240810913ae133c30789d2818f02fc24089db021212fc4eb86d9018e263c31d870d21664bf41b685332c41031e24080bf0212275c36c89db0c761c3425f90b3018e14c41b696208903042405f848109ce134c243c60f18b91206240810909a602fc62984d31522062c29f97470c761c3497e82292dca48f47a64481821202fc37b89df021212fc05f84d309ce12042a5870d18ba0e0c7868f4701c218f463e85312915120608480bf09a61c3425f97470c76031c2988c7d03273c647a380e106da4cf2063d78b29160db40709008817f1b6c37d88b30fde031c05f870d02121bdc4e6863f2bf2064c24391ae8327031c08480bf0dee27340c986db0df622cc3f795b31359064e063810909be5e9a063c0bf0212064c06386db0df622cc3f788b50c1e12fc96a863f235e038478c8481099e4ef45134481a77a2822063c193017e042436d86fb11661fbc45a84bf1862031c8d793bd01c23c6451b41938212427430784810a8e042427384d3017e1c340c98bf30b9a35aa0c9c1090902134c44b86db0df622c491288b3017e1c34618920d0a9e241c0c98ddf113214c42b38dc683271b6c15481928903226c084441d86fa3cea1a9c995098a265a05fc0bf0212195c1a9841d0db61bec45987ef055246bc06390292f0e1bdc7d789950c0a1204905899e818f1b6c37d88b30fde46bcaa088b10ff20aa4b5c9787018d107636d86fb116621fc2a384bf05524b1407084a906da4bd420e94fb2f0e1e1e4cb84cf13251076bc3899c86a7195c37b80bf0db6042437d88b30fde0d4c8cd96f12a5e1c3450d85392bf2183c7b343538e1a0d4c20e4657817e042432b84d309be1b6c3c38ad28caf22a408484e709a602fc36d84bf0df622cc3f786570c1e46c456346578a8e1b6c37d88b30fde195c859836d2afe12a2454c10909ca137c05f86db11521e1c56b48a982121b6c38686fb11661fbc44d891b06a714ac1a947878552502a05fc109017e262c4fb86db0df622c43fc88b30fde0c140a082a92a2a46bcb5c80c70f0e1b3c328979313ca27d424391968f0f1c3450e848706a718f4afc40c7806a1bec45988910e1a16a478a90b3038622a406383530f0e00da4fbc6db0df622cc3f7870d235e18f4afc84870a6e286a4c5c6db0df622cc3f784bf0a96107436891af01c223d43608392883b1b6c37d88b30fde21fc38684bf235e038425491f52b9e0e0cb2a40bf821202fc20e84df09a61b6c37d88bd102222c43fc88b30fde0aa4a8a91af023a0484167833b03fa2dd220ec10909ce1b6c05f86fb11661fbc18286d10a961074328891b2f26262c5f09769024246ba4c5d57f29f5246e27284e709a635a425f957f1e19107608484e70dee226c48d841c9137139426986db0df622cc3f7887f0e1a12fc6e891af01c2573a05fc6f70212226c4fb86f705f2262c368933707260ca405f8f1c931727f426589f89137042437b89f70212139426986f7112e34cc2a5830512365b1244bc2a90212139c26986db0dee107444b889a92371b4499b8393241a0ca438a948d00ad226e08484e509a634ca44bcd3503271bec459870d0b5242cc454836d1235042608481931686315c44b89ab178d225e084819313ba315c37f88bb0f2e225c5458a9a912f04240c989dd112e461463b48978dee3a64368810903262d0c37b82fd19425e1444d9337112d064e08489f10326042436d86f911661fbcbd691ae8327064c36d86f911661fbc0848b592b662f6a44dc64f060a0e4cbc9889b06523c720c9cb650db61be445d887711661fbc08486f72956064c17e8f2b0c1e3a646d594831ac5064e36d86f911661fbc5b294ab02121bdc17e81931b660b345bf41938c9e1b6c37c88b30fde0c1445887f9266e064c5db898b059a0c3c70e4bb7976e2e84ad08ba896cb1b6c37c88b30fde04245b38b652b662fb25b2c1090db61be445987ef0dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e863d088b30df21a7c36b96dd15311e863f788450f42122c52c92db14e15f1e22e87e886630c0414f8d1b022208443ff8e290126442419855c59c7e346a9f7c63d15092ff637b860f1f6929de75a97c7053e571252ed5b72f5a2ff430786db0df222cc3f7952f108a2974b298a7726ae346a52eca6123e229725fec6f709b64fbc3078bfca7df1b6c9f757d1906e5f3e3868cdeaf9b02ec12c57098df622cc3f795b32b7e5c2435292fc881b1034ad957cb86da347aadbc60f2b6d5f262d58e54ab6f5e64be455adab5a467c2b695b6af931bdc17d97c52f595f1e2d7866f0c925df43369109260a5e2c83885670c3d5f169ca9307132e0d2abe1c1f327d9264e45a93bd11661c34bc3899311315f0600997bf87064e52bded357005a093abd6c0bf2c0b004cb029394ad0b1cbc12c560587b6004a3bcc66d0ef20d743f147798cda1de43f14a7994f256cc54755f38c1e47d2aaac66d2f5949d63228b208deb1bd492a4f038d323c0a33fd6851131023e32480130b5e57cc93a96050cfe555410b808e883714fc20d47eb84a21fac04a821ea68b4d1410f57bb8c1e0132bdcc02d2dc24b8abdbd36d2da25522bd6c7e30c925e2c34b850f26915e9e577919d16215e2e34485770fc55dee36a870b182a5da497e4bc58c8a2f12bb4c64517ad5d8e36a870b2ebf4bf4ba3c6412e8d4c6631e93189cdb191c73652cb899a4b2ab77d5c52ddd5d1e3228b28ae5b009c0128e250c620d7c40b82169ef701cc7bd5605ac0a1f8c10b80a3269107be0f78ef29deb1b6477a41efaede07ba939c6f124e65372b8ccd0f05e1015602a9306a1bf0c9486f555b81420fe2a63c08126da0064aad4e9b8cda531c74d42559bfe0952b85c72d0d2e117c30a4255991e0952b78c5bb0cda1de474d56e9a65a168a9e4c6c50bb212549e45601887a10ec3a6465b8e224a3432d9600ad8b19b437786090f3f16d43cf56478cda1a5c8e5861494ef29e453d91f114ed4ab69568403242d08beb23822ead7b193c3a1874529395aee6818ce1098233bab1fc67f0cfa0292919c46b246541665ce8ca7171138463738e108f7b193c3de46798a6e58fa1e2c5b50c961bbc33c83c520b248fc2ff4c9999323bca884c64722115ade38881bd29491a0618f86809933326497e426986e609a2b1bd6372e155a4636c9762acdb16a42d58ba6acc311b4b36563b8f364fc2a54d4a91b694e961be93a49c233844944563789ca132c4f3562da7e219b46f1c31f064232a68e5956e8dcb1b9464386e319511b9637286e71bc5588e0398c16a92f525c6d547659bce384c2608dbe88c31c343b28cde80ab118402a56218cda191c74d862f0d72554ab0cc66d0b5e58143f1960b07e6025440b860f08cd582e85c8215042d573e3878bd2ab7b0c8409b55af814204daac9cdd309a6290a6d6cd2f217105861be8dac808f059c0238160aad719e4bb0930d2c320844ab547618b521d829b9c6ef0e22192c2da930d26e64162abfc70f13d1284e1cc8a129be737cc6c5555383be554ca7e4dbba7aa0fe4b0380a101fe148a6b2cd971b760e646b252c1a582518cb35517f8a8e168a777d17f1ddd4036350900caae71cb41b585d900d63b7aa7ec66d29fa3ac2175c6f105d64f443a5500d8e1e1a8c78992d519ad3e4e7c9900d00110c5618a85a2aad715b4193555f8e1a3452a65d4cb0b3d077e1e481df0e91556e0498136aaab007400d867f0cfa085c1fb86348c6718c431985bb07ed54d673b874aa5f74bec0c081830e9554262b88ecca9ff0fc433e862ea9fb20043a34c018e7e300431754f3aa563b42a6cc53f0f81534e13c8630a667190499954c78a2e1d1a84ec6470cda427479986970d725714735509d9e660d7c84e518daeba46323bccc0107ee1d340508778a95b1bdc62b963aa9470f6c25048899112230aa03c195280d522636c86d71bb10f1633c86ef261a0f143a4540faabe48f626284d719cd326636b86db1931011e023923c9e6719b47998746a81714ec66c5407831629fa9dbc19503162c0a9ccc54f1cc94e0e320871ca6ff19044f6504fa09e280c0ca8b02a6f75b4498253338c8a30d2560c70b0e1e3812501ca03209e2b0296ac37d294653da522c2c70149268e52289a2940b28141be8a0c88c311842d1432b86560eaa3d2c6990f494b06ad796cf280e1f8291ec16726fe024c968520d9b7e36ec32a8dc2a4175aec68c51ff8e2a4dea8f5c70b2c153696385870f1b4945c6320917084a35dec128517f86ee0dd46da51718c8a3012861d5f91949427635c8e249233191448c504f831a062c6a54a45948a064450150418e2a5222712c6471c4a18ba1fac0270a860fd47aa4faf8e1e33e2789c70f19e537e69db8df89be305ec86142d39be20b4c78985511bd53e5e32685d89ecf093c12c864b28713d6e2eb86149c7b00a4ae24391872238f48274f4d804e0e3a7a1d259068d3cee22387469e570feca4681aa9cdb19ac7364a318c9a16cc2ec47e9a0e21fa21b8c37123ea28c2003c547000d023e0098e2d011d3c768ba9171076245fa761c01d07513a6668096050c2917e6318863300de17e271bc31f1c613746a4c8de71b7e130c6c345f5adca3aa21b3c5f506cd35be60591ff185528c66b784e3099228c26b7ca4509a237526b5c4b323b535a616b90c12a4d34de59b810716e9) (ReplayFast.packedGroup 6 0x19fe000860f089602ac37b81650df222ec43b8aa10d7e55d433f836d155a20bc97e4aad94fa56d2417c63d0822355c58a94011c2919fe0b286f9117621dc33f9575117220944178e1f1b12347c70a46bf95420004307864d089602ac04786f7155a17640c286bf0f752ab6b61836d07d6059437c88b9104a59bcbd38ad0830b0bfc0c24aa1889605943078ad3291e059437c88b9111a14fc0b28aaf154a2ab49d68aa095a702ac31e86f911761e5c65e8aaf151627c253ec4fb1e8d272e48689bd85fe1e1a33fcdd71a7635ccaa68aee88c319144de444baf820002204c34511661be434c95ee868b211433f4001811e29f4b02800103df272ca80400188965814be78001177618f43079498800358140008bbb0e1a4e8c2304001ac0a29f4225808f0de202ac1a286ff117622f443b88110002303431e8dab2a0a2b72000d60508961bfc4598ad31172209404781ef14fa085419181f5043e1bc432890fb25f618f466a84090001335631e8db90002100c30792111ac5112e29d844a939730349b4444bac0a112c26289cb17761c3467649cb898a2b1a225d6050896272c36c86f911662114bae8ef30e1a4e8a225d60508952b4e56997871b2929f6bd48a7c958f18f46764a7d82ca1be445c888d2c0a183c53e8ac72eaa5c7c3cc9265275a335253ec53b14fa112e4e5844b192318f49d14ac794fa18f466f4abf99aa330c8ce8cdc9397540c55243458c7a2afca818d2c83df581437b83452a0213dc0db89cb03de295607c870d274639821a2c6f7068a193405586cf14aa4da4183904094ab58144e5808f291e3bcc56386ff0e1a30344598b151b825ed452a49cb8e3657d431e86452a8a272a5ddd2fd0db21b5c57493eb1b252b1ea278ef30e1e1c34a3895ea94fb3aa477d870d2cce540c58a48e5ad524bf20dac1b50c5d03ce36280f32e811e1e36286bf1ed502ae307878723ea02aa3c3c08f01561e1ca9592e1064612fc37b8b6f11ca151c53bce7f0b451e1e055878723e927e6b578f191e8e0d749f6478793f21e1c2a380ab097e4ff23c3c6f7009a581453b86010f0d29de05591f52fd602acb0289f9097e151cb9296af273a167252ecc2909c25aa24fcc6f716de02aa3d0c6f700991dfe2a580f502cd121ea288a5c832f15241818196815702ac151805c8157180405542dbaf863c42055c6f70156121cb02808f05b60c043bf87878ca20c0412c8e27003628c403e8e292dc10b6e05582db2f8906167cb8185132d0f264fc8f9685b7023c05596050dee5c9416d83c925c21e1c930805c8eff0c741a343c9ac0a193416d83c92e4a02ac37b97b70f0e1dfa1e4c21b07925c3a3c3c4fb2d5d1dfe27d8165115e1dfa16dc64d011e02ac36786f70a8e1e1c3888323063a1bc4a33952b0d12168c9e482db272a3e5c25386c72e311e1e32696050f0d1dfe1f58a7d26324bf23bcd319113102ae055808f0dee013418e808a815758143bc80aa89fb5a849e882e685274b64bdc40ab8dee1e8427e96050666085410e8e5101f222bc8288009205e40fc82181a304ba02ac3bf829294bb1524b2b965a8f4319343d0801900b51e869ca808f2c0a176436385b30f0e0c8c18e81f524e51e1e9bd805c8b4b14fc3c384e709a62b1a2c0c6f7068b183c5b74331863a0d1216ac60f2729023e04786f706620b5405f848786063532047c7a105aa004c1c183310a96169437b8601011e3534bdd83052aaa40442a796e5242a1be445d8877242a3114243864517750b563d0833105aa02fc18186cf0dee193410a91ff0b0229dc088458185aa16943678331017e0c0c32691ff192218043d097172bee326216ac0130b021bdc1988a5d0c9216bc16a458186621bdc2a2858114bb1bdc19887a114b91de610a8e2685ab0b541088013011e1de4bdd442b860a15142154d2f9cae31c633c92fc98331c549424bfd8dee5eea53cccd701da27a23d0c3310dee17d41818305017e004cbdd86272aa9169619886f70c9a1694307804d2f124cdc05f977d002616bc33696212aaa0fcc239950918325a9cbee45a586621bdc10a85a5060a17d43d080bf0222207453bd7bb1a5e087a3d0c3050c9a004c30788d68b4b08543d086cf06621bdc52e80bf0c9a0c0c8ff95f10b4a18f45fe8e572121169610a87a10d9e0cc437b8a5d017e193418191ff2be2395cafc95f10db657d461486450df6135c61088b308da21149f285a509152976009808f2f765864aaa47a18c9a0cc437b85f5060602fc00985af1c4a5bbcbdd86272c2117d632686cf2f265eea243d29f0a6e0c4c2fa408f8c921c4c4ab83030026192436797bb0c1e47fc336978b2ade023a198d5b70c02121caf487a12dce0cc463b882f8e1a4f2a198d5b7090e1e845478b372dce1804af482152f5a004c307833124c6316c5df8645038a01cca478e3318f6492453b8c708f43183c3d095b70e791e86bd695c50f421804adb84872bd21be445987ef14ba14fc4174a5d94f2297a417c6f92bea22d4be847a18c0256dc24395e90df222cc3f797ad00260cc43d0882f0a7e29e45af482f86da16bc41787ef0c9a523c4c5866d1d6a18bc1f28417089a205cb0547a18c0256dc24395e90df222cc3f797ad00260cc48d792752ca64142243c7a1098a136c52e84868f435eb4ae295b714ba5b9c30087a10c1e45f407783751519)) (q (ReplayFast.packedGroup 6 0x2dca522d199192923060c28ee28fd705cc9ae47bb8dbe230232dc141148d14a62a1909f1e310fc61bb9432868b2feca71433f82ce033cb6a42918d765a7a0adc291067e056c0dfd467063a1a2c045415b80020a4419f86f702b6193c14f916b1d6e0d14190831f1da238c46f186ef0c29056e294800105220cfc0ad866d07e206fc32d43f18522056c33680010a5230c43398d25193e1faa0dfd18b0cea0c0c37b94471629056e294800102b606fc1f8865b98622b1cb488d2e87e3056c0008529037e395c618973f0fd506fe1488001067e14a40ad81bf0642462c18186f707e21bbc4358b1487e30004294815b18625b941f897530cb64e5c29b931c8cb75ce497e43f1adca0004294815b186234943f542c9aa161d1a0dfd18b18621bdc1a287fd0e921abc36981bf1cae0b24ba98c70859330c4bc687ba837f0c0ca2385450cb5056e294800105220cfc37b87111d2a4ac432389572be22914190831f059209fcb23861506821a5494683af2dca06fc3a383f10d5e03849878965201a056c58f975f03922b5a58fd13721aa3ecc8359111226244d40588061009e5cea56bd6e5214a1be4459884515ad06fe3238719088206fa1f8c3211d2a4a3432392b1060649743a383f10d5e1ae484e8e6b2e5a006c863925895af42948c68cda948b191c95883450e92187c35c8c011c7a1c62294c291067e4664522831d1dfa54ac2944a4580020a4419f86f7148a4664181961315ad29168cc8a4506420c0c56b856b162b0becb264ad7a3320c0c97784652f8d29163fe8a4495a3136ca81433f867e0a445688ad3863a4fc2568c6f72e1a0cfa563cc312ea50cfe19f8abf88962ab6a168b1a95430aa45994a7785f60d22522c74d0ad615b4946970b2e210cfe1488001067e291404688b71862349482c95771862349497e871d0d3e1b5c3fb95bf185d2916000833f16aa0004b9f80012ed25c245eb47bb993e58d497e433f80020cfc14887bb28ce4b8460688b70ca6153c6848d0719d233cc508c5ab12db11bc43147bb80022d545eb8c471b02594a19fc2910e22000437b8e950cda191c4fc896d0a8e1eecb85833f2b5925b6000896c93f3191cb6287d91a01272e25f9640937b5a5497e43efa33215241f78a44915314ecaa1429191520a424c9c54708e63b14be192c105b525b6b90895593da2aaca098cda915337fc68d40078da2001a35fd59309961394517467f93e2134c67645f585f650d22d2d7492a3a3eaa003c7130c96001a148c00111520a44999942d2ea62cc2148c8a90d7e000414895a90b4a17d459345a580021694ad493a9116621fc0e493dd0a960c0c368828117b51696148844b0cfd0a46368854712aa0c0c2d283030a8e56a436893a9116621fc1489393163e59d41408b2c852356a49d488b310fe072414885cf01c20db41bb936717992556ad48641089659c452b46bf9152000422586be915300044548d0c920b2c346db97272a0522a6000870b0daa2f5cbbd976925fa0e549d488b30fde00045aa81c5057a0384a3b8772905f1bcc40ece470f9e39b23f5c39525f91e8637b86148d7f5d1c38593a911661afcad48b210a76226235fcb7b0a765d8a33fd3172ec517d629b97628b4b0a04618446189c24a7a225c6412ea50dae8d8953a868b0c0cb8842edaaa2232a10dd029039a414210ac2b3265d0616035806f0a4903ce320953681570c0c8ff408f860a2072000c6010001008e7168eba8003183c17681850e2200040118305117e08549ab8dce80471934176808f030a1bc401180010dee02ac6a6821b1cae0d142ec899701e603844b9891929150d1690780aa8437363c8b98d331dbe55cc92a83812d9502ae17680230dee3ed41a286f7030a193404786f1000202ac36791ff043617644e5836a868b1bfc22586f71f6a18f4bca421b80460bb400086f7030a023c378886b2e263ed437f836d1172209427982150646086c23085a50e8a0d145088b79228e0714b6d434586da0d122d2c5450a4248bc020936088c3061404793470ca6008c1768345142236a468b8be111510d1601186f71f6a1bfc45c882511660bb498c8345157d0bb604781850002004c2d786490de21c4436783231d6a19b431787472f2e1464af39732830b1e8400040238c1e000404786f70156008c0c285f48047023c176952b0de2000405586cf0dee0c8c88b84f908c2005c01180911b9251f44de44618a9229dc769444b9166211472b8ad70c8a22d44598b651131103e8d185671da50bb65fe80018002103caf9400185da112c00080ab0dee183c207867f09f627e2207c08f015600042d2860f0c9a1b3c37b93fb030b4e540c242ed85da183c8fa844b05da0004307840f0b4a023c19184bf0c7202ac36786f70a8e54ac9fd8185070e0e04b65859d08c25af435f82ff08ee0baa207c63d12da133c4aa42ed8dfe22f440888bb10ee1e5c225808f0b4a1bc4055860f05da169400086390896023c05586cf0dee4fec0c282ff0de2303497d8381070e18e487d863d081e125424f86bf00d2402c48246bf8de21c4436796cb0ba21b2a207d1df081e100c7ef8e2923c5010e02187ea8cff1bfc4c986f72e0a242c77982ff1d5d0bb631e890b05da164c690950515990bb64858b0105da290a2d2c67f0c1e30b4225860f0cfe1afc2d2948e8d7f18f456384cf199d) (q (ReplayFast.packedGroup 6 0xc041984c1583922cb247ac6c9055e0ac484584a311ea03da5fdc62122312fde3858b5c965b073459649a5839a07244d2436583e60d92175c025055e0baa1fed32f07f92f7e396834a96e735ec9524b4781ea30ba59bc4ed25691ee61bc87b895af14ec9d248cf86ee233c8a84acb86ee543a356c4c30d592b163858ce2826b1c2c09a47b987321b8c93b92931092153c44687b90e8d1ab623586e30d592ace2298e0295170df464a4a739be63882522c6f11e6527debb8914a9207050c48141b9855e009437881b915ad26f632195608f73194c3dc4955842605da482c71321a11dfe03c877e84f309e4654467baec218d433d97028d07027c0508682887301b421c48f5a97a5a323adc6bb0d8a1d6a460d41f292d05de2a293e9118105ce0b98df120c105ce0b981772119121e35b941a852f121c14b8a4491b700a4a224487a3325bf40458ea52c89065e0cb848725a1226e6f186148beb1bdc415829f0bea070a415c5c1103d2086a168bce903f075c0ad475baaa639aa384c70f2d011ac60e695ce8d3728ec9658dca8c370724535430d8c765dd2185c55515c507be36d8ac50029070e00a81a583825ab200ac1a5002a00040e1957710421b6497e86a50e1a07bc7038b092a42292a0f7c001002a056c0e181a52aee32e441086d90df622ec43b92fd0e1e07bc1858aab061a1a746f6430d8002056c00a81c32aee069465c948f03de208436c86fb117621dc1858aab1056226c5f680e11e3212fc7638001002a070c67e430b800200540e181a52aee208436c92fd002a00042e141c3802a000460a861b03860c340d2957906150c3600a80010e12357c186963486170694a4780150002377c6ed870d11864bf4447869b0615186e00a8001182a000400a871303860694555861b0db24bf43878bed01ce1ac451b830d8de20054000830d12a91ac6a478a4c8c372fb40738a2a8387186c0ad8001002a070c358853f034a1d6c5fd800102b6005405f95f90e1e29343138a368eb75cfc05f8ca50c4e569c64646b18a7e000400a973f02b602fc0d28ddf19020aa431386470cda371c0da870f1d52478480a84bf01c223d46c841c38c3614fc0d2948e836b1b140da41a58002056c00a871b034a1d6c31e8cb9103e070c3588ddb062e344c378819109963fd49d846b18002005431e81a50eb6056c38d8cb9103e070c41086d90df622ec45e887710221ac4686489b920a42947638da6904300540008ce883872bf45738b09161a1bc43368eb10e8e0c242a781c2903f447467e8acb19d11d6e00080150c7a06943ad8d092ed204c4686475b8eb6000400a8aab103e000400a8d80903f1b5437d88bb0f2e0004545937e8eb700540ad800119711ac667e8ce90d3b132c76341a58002005430d8c47000200546c081a526fd186e000801515551716a4790c28b871c2c6864043808605521e2c55b12d90dce36c89f683df202c4068f031131070e38d86390db2132c95e92b724fd04c6378952b0cda3a540e140e581de0af42e28efe802b005409887110de207bc1b981ef01ca1904ba98bed141203841b68f111cae4bf436c8b4e83df04c4072801503de005432093972ea604c40728a0906fa170cbe792fd11863bcc4478b7f23220c2e34e86f10afe303412483e7276648da098c0e5078a0c2c29f8ab318a604c455743c5861614fc29d8aa282635f0c0d640e58c820054ba980e5026214fc2988b5f262e1bc43898a63061b1b4418643738da2314cbbf830d88e63d7c44d413181ca1904ba9813114120df45a68a0906da2fb40708f112ea60c343878b50861b1b445f680e114120db497e8ef32ede1b6425f84a50d924dcc67540e58c825d4c072830b8c825d4ca478a0917da0db4070830b1e224f8c4de430b8c8228241be948f170504c6320975302b60c1c00a830b0de204c4a16864117ee28241be8b2086171904a168a732ce22f7a0e1c32316e61d1a098c6d10c8e5d34799401588960054072c53f14b500563208131272e070c0e7948f14122fb41b6837d06ee0dcc2e180e1056a0c2c00a86db2bf21bec387831311621fe4b5c80e5169a3c449b38b92802b03840e7942d02b602fc00086f7168e2cdc4108b191e224d9c1e2801516810c2e52f8a591e2257e43878a6282fb5bc4735413182b62d22072c6db0df622f440888b30fde1e9cbbb86b11d4e4a9c3ae875b061a0c2c3af933902624dbc751401581c2070c36b94ef2ede22cc45c88bd0e1e1e9c446881111b6345c0c880e51d4e4a9c09d8f6d0bca014c218875d002a186c40f817d27620e7268bca8f1e222a4a46dc70f11b520864108c6a9413282434d869922b1335629f864124a532f605780f08f831c3c3e047a589c21e92613c645184d236e6788f1119b11e9632088db06ee1e9264ac3771ac131c629d853f1329283650e8375141928161bb8a04985f01047884bfb89a606925fbc53b1a4d2fb6a4586990d4a4b125edc4a321165cac2504bbb81da434a1fac47307e92dee2a18bec818f150c063439b8dc60e6a5bcc71112ad16ee2dd94fe86d31b141b44b738c9e5272416c82d1ed12256386889496cb11045fb4b318cd652523b8c70f0ee1032e180947e809f013c0654b1f812255ea0a6c533029906b62a181ac962b02c49204abd86662af256bc31d2b190b0e32382c2958f0c148494a478a7a) (ReplayFast.packedGroup 6 0x5160189167012e12cc25683c322bd01d60189167017a458c03a819b066a12da03ac03122ce02f48b1807505d900c6018838d22b904be1ec9306806300c49849164806302d47dd90dd017a458c0498031025e3e9a018c0b51f7602f48b1814505b200c20a2c0bd22c6089486e80c104ba163405a8fbb0176455c0a285fa85b310141ae916084bb05bc0b6915b01ae41ba018c0b51f76030435e86c901223b847728031005e444481880d12599089686e80c10d8e1af40498ee11dca047ca21906e825f0524097414581820254110822b044a44448a981b3042d04be7d69030818302f48b180b51f760304096c41322b9030606082d922bd030605a8fbb21ba09748b2812f017a458c1c6915d080a45841ae973102d213fc85b814502d60d9c09680c101924f4483743678f462104778425d816a3eec12e915d017a104c8b1425da1ba02ec8ab80b51f76018405e916304ba457c2118053025e029c04b804107b210148b0835d2e6205a41c584ff216e127c0b590311cfa10c499c91691cf22434b3c425d825e025c7708ee5079a0d9c16b412f825e02f48b191670b124372097d1671d96457c05a8fbb21ba018402980bd22c601d458a812f017a458c05d915704ba454c7d380bd22c6243620992d306ba4572097d169025e12de05d9156825f018402980bd22c6109403a80a704c612dc41c8879025e05ec4864ecb9d963f7e05a8fba87870f0c8b24fa7880a4582765c0bd22c6104c202915d22c21dae1e387ce80eb02f48b18097075e01d48b283b7076a4574973915e80eb01d404b838d078645721c6c0bd22c602d42098fba80eb0ebc05e9163014e457c05d80b500a6108c1d891571f7643748ae806100ea1db41c6916904c63e9c9e0438d8176455c05e916321ba02d47dd80750ed63b2c02080bd22c6025c202916106ba4b4c1fc838d22a6185c2eb903d222101d6020840522c20d7403a838b093e40c203ac38d00ea175c8884fad8282051485b80cf28413eae28e817e9f4f05ac0b6890da16e243483748018dd2549c40087489f474b744a5847c936b26d40004f99aea62d4a7c0c53728152556325830504b238ec03c895496c314ac38d8b610e713dfe52f80e713593db626193be9ed741a495993528e630c141404231850208c439841518a72039c8d8818d02a1124642584909ed314eca944d6ba3d235ac8474f3981da408479c4f5fad524bca7a6ca9d01de31e21c8ca2307213c0e26892b88863051c062806300a610c41318e7926724f840964ee3857e041c77f81171dc53bfe1d78a129dc71c1484b486388de218a2acc01b0ab130ce27f85729757562c5d581c51865227e0e080008ff71c7490d92fc8dc311bc2ad877085971b8416587fb113d3b7e0ca93cc9d8b14d407684d9203e3ad63f788451d690cc617983309d7721143f78fa701cb14f40724eb585721aacaae4eaf802e4e12751d7310aee166a743c63d2a21345e1fb80a3012e028468b4e2d9f020b147dd4d83ac36148a5f4c5af0cda2cb6307864d0f3e176496c802d0d2d1e7e36187cd0d2d19e66c18d8b0caa361a25ac167096a058a207cb1d2f3e07145f442c78c264c1a0d6c3db2729020e3cf882f0de6020a023c54b1e3259648048477008d020e0d68e2d01060c1436883930d821dfc8d5805a81070b1c1b6840f0e2a020a207c6790c822822041c6d1035a193c04142c7835a0c143278e2d0a961b44b8084a6835b1e7c2e08c311c5a3a1c2e08b2d0e1a272c29b8531263a561423981ad058e103ca9c49cb9412272c7794b2daea62cb2743c79f0b8230c49cb4e2d8c124c1a417c5f5017d19e6bc286788f3f1e7c3048713117e20ba3cfc6090f3e03d402d479f8c121704723866b1a025bdc323879f0a96129ca318e87008238b23cfc6bb0f3d37f66fe8c9303ce2e6a120c241250e377a613c641184d225629888949cdb0714a024e619d0e4152726c09501260c9a71ecc5f1c9938ce30686849bf3583c9284241a50e37e208bc115022e00641204e259c4a41ec7bf841320ed389e8a791bd03fa4602712c11f21d23e8c20990e49c43062cbd14e158d1a5d2a703d2612d91380e16b938d0b4137ce3278dce9be300647a64de3a65e0fda6edc09501260c9cb1e4dd7967a041c5c34dcf9bfe5f3402e4dc980ba370605e85a2900702544014db99fde451411591b2957b09d494e4a1387560ea404b901a86cb0d941d44a0385ae43043a345bf86e213ec2df81f3129f0ea48eb45bf86e213ec87b8a03129e4edc5098abc85630ac42df4dab8de20c7427e92e09b530f8ca514da7a8f6128a6cad049208a0ec48234bb180b2141491143c597622ed42d583c49b1347ac68c4d73a71a0eac860911a9ac713bc95a4d61af96004a6abcf931f2a0ec46a6cfad215a3eb47cc90129a775be4b63929c9a673e4c7cd83b31f290c2e2a9830a8b6719442d981d10bb134be0f993548ba3209c46244958de21c4436785d1092934b62aa88d890c71544431457da652143c2be43c5971e2ee45cd83c5176906be32696d3035e07d2693c6ed28d134862d5886291b31b7caab88d92759345e85c94d286630c0c19843f588e6150c32485af24aa0fd4a1196ca803f07d4b07801e892b0e1c24a83812d810546948815099532c4c0778dbe992b302c0778a868ac353dca50856098a723cc95492ca985f)))) (q (q (ReplayFast.packedGroup 6 0xc2483188ba8183079c001406f804201b400b806f03ba192c31a40a991821d92044d50d1b9d021e44493ac80fb40ac73b8d8280f7343c08980d9094901d64e381c5136500ee2a48014806f159c6b882830e9500ae1d682b32c290046acc90ec801f11243a296be80074374001800f0111000e0079163005645849228003078e457a001c3af001e021c7dd800322c605c40159161025e01d41aa801122ba0f5c8b284ab27ce206c3d980371d1d004601591610182003e00883df25b2003c8ae4011a2ca4b648ae800f0056458496c915d00060344818848906a204bc1d783cb073e457a001c02b22c2000c214915f0842458c216916907960212007c02b22c24d5c0a2400380fa459c008800f0006458a007c10b001e45a403e916500220ebc1d9808522bd0046007916901e2456c03d80a9007609848ab869501a240c48b3800f22d201d4078915b00f602a401d82672566060c85b8143018a061c837816f00fa459409791630b1a0d3c008915d028e457a054c07d22ce00ac8b0805322be02a48b18147248902a6029915f22ca034481883c107963a448ae93550912253203dc0b1015e03da01dd167001e45a422480f122b605bc03e91650056458403380d1206201d43be88790ebe1eb40548fbb00d200ec07e8141028601ec85b82210306029413b877522ad03f60b7802b22c2019c43c87ad025e097474780f7a2ae1a348b140a982de0344818812f0292021c12e80f6801f03f47dd808701a240c40a480a9001e4574078915b04de05bc8b3802b22c2019c1e0915f00a64f043b686c304561f5a07ec00f22ba03c48ad826f00fa45948b380751dc23b940a3915f00a603f48b1843b2dae38a41ea83050c9e48ec23340fd82de00ac8b08067025e01d4058858d1cf600de0a087fe801f01f48b2802b22c20344818836d0912003c029915f08163eec01b84011c7e458c80483cb129900de1d79356801f01f48b280f122b6003c05880a922c64cac7dd400f80564584033816f04de0344818812f26ca4f0454f878526ea1eb42058fbb007638fca3b81410442097401b9157001e431c2fb915281e303f48ae91670056458407891690aba0512078c0fd22ba459c0c4807501e210ec834802b22c204b43db8069028904b6015916122a61884068903100ea3b84772915707c21b0c88881a306c23eec017846681fb4b64078d1630056458492283db0111000e8b283af076e0ed48ae800322bd0226043808881af231c3ab87e480fb459c1e1807c810f03448188149025901f603a807d0876021c233915d005645842cc80c081134d5c7dd408787ae0f7403ec0fd22b900ae06b802a805f38fc1c99476805703440178fbb007600ac03e915d078e0f3203ec0f1005e3eec01d807500f900ae0178fbb007601d403e808922ce45948af84ab01a240c401590b7018a04bc0a0822522ba0bb48b18087033502260178fbb007602248ae802f1f7601d403e80f182824374068903122ca00ac85b80c5025e00dc3c2838c811300bc7dd80751dc217f4bcb96cf0e621ffa015c02f1f7601d40449167005605043308916805700ac8b191650112459c220851d269245740689031025e03c483780c3006e1e0440a9665071503c60448fab22cd0226015916322ca04bc2c2808921ba05c405881990f6a210404388ca811300bc0448fba805700bc7dd802b0113050471f402b82d2147c0178fbb01e200ac7668e3e805701d40178fbb269e00ac03e8019026d00ae0b4802f1f7603c48b3843722ca01bc9f490dd02e202241fc861704b600eca3b802b044208440cf92eb22a6082cb4583668113161c0689031025e0d341ae836322ba457c24483b3095602220b4c0f122ce10dc8b280d1206204bc9a4923f07ee45748af834d21ba12241d9839e81e314740c18169004e4b42017d16501a240c401790dd0152052416c812d22ce0e7485b851d0aee45742448fab20de03c42bf81d8873b43740689031029204b41c6878507390b66068903122ca04bc05481710292161c096819905da1ec48ae93631d3a0b62115d1110456455c34a812c879b0d74a08923e810f0ed4043915e825b458c09691631f4e1dac1e6916522c6457c202916106ba43742029161015a04bc2c68ef1107a1ecc0cc89a102e242dc0b49166879b458c09683c380ea0f64971439d81a240c40a180c5025e459401b82ed22b90e3606890310f3a1e321c5d23f22bd0d9e09782770506455c12e915a85db0d7402083d5282d0b66be9915e84bb02bca3942259d3a1e0c01b419b87b63312008c16d085e12bc00887ac828f0f1c001410ba5b24572008c8150f120e74008810a828b102c7dd412f825e437207bc68d22ad034e07c80f701a61282093c795024d04be06890310242459406bd30922ba035c1ef80fda2c6104c6ff8fba81af01d402e40d180ea4d42060c40122c501d67ef80bd22c6104c8ae8075017a458c04b84052692458203ac0bd22c613fc03a80d7216e03f47dd814720620304025812c8183030427f807501ae42dc07e8fbb028e40c40688031289a39ba07ec031018213fc06b944d216e01d40a090dd028640c406880fc81af01d40a080c101265e9203ad0dd016a3eec05e91630062459c21280c1014e16240b8807522b6035c837841322ba05142af886910de4d2c3da92ed033240c408f812f22c9) (q (ReplayFast.packedGroup 6 0x1430f8992800b00dcb3b85670a821a4c7e4861f000900de01b856725c21504051809701423f2421b9601087a03643c840378ace15040dd86930412148401b84371f9100de2a0856703761a4c104852123460c0412d89050d5e00dc6b8878f0c560a747e480b90eb1096e2a0856703760824290830107f2009c09b80930fd215a2104c6bb08f656f43a541bb8ace1504b5a852505921ad423c8443177a0fe20d1d5ab2511059627789f300ff01fc30789ec80ff068c25f86ff116601fc00a81c10376527a03fc2090b8201fc99b80f3134a4e5a03fc08314a605942d3864100fe26da104c1a3097e56820eec70b035f527c45941a389d6183c51f86412ea626c20cdc4451e75057e0af9580808f0c0c02341978a764daca509150828f0e0c2a394fb09d6012406941338f360d1a043c01b0ea9001622e845f0ace34d400281811fa213e47524005868a0012007c00f0266183430780871d4a077427c40878c1a06bc3008d110c1e096c0a3860d0c0206bc688819b050604cc92d8197001e183c1048d150c7a068c0cd96091b86365c0438dbe83470dd40d142838c1a04cc0d7925b032e58243008d110c1e361c33c85ab0c7a22242f1425b8c02183c00781330c9a065c14982da8413066c5898acf162e2bb49d6888b108a22448f88e8715be0f949cc88d8826704cc0e9c60d2f7504ce326800f032e363c36790410606023c2a08fc90ace468c22e9507026506be367864d001e41040cb81af060602fc0e98fc923462fcc23294f283a72ff40d7c001032e1b3c326800f208206bc10486010c1e096c0e881d3060202fc606863d02ca1c3414193a9291e22cc45888fd2e3e2244912936116c10a0e3cc8c5f1d51096e3078601041206bc000800f12964b7412d966b08d20a142a7856702ca1cf437c828311621e64b8f92250e710a1600785410412183c37b96fa8507552c37c88b3108a338c7b7848c84b7003c2a081972c0e538c2cf4209801e11cc0cb81e52f865f9a0f2c5d700010776007819703c906be0078197035e07740f2cfc90ace399498582da83bb003c0d784730002070430085d702ca3d2487797e6835f1bdc007854103ba117c69481ae83bb065ca4c81af832e00040e093a32b45068e0778f30828f051c668419f96260f9c57c403185521ab2007c60f001e065c32693570c1a4e1cbcc950d272a4c1c2cf92ef2a9e00042a38390801f065c2a7864d04b6003c306860f0c020b5c01881890ada1a0c9f881a30b321a5c16c8d1119a20acc0cf41a38c1a00c42b681970312003c9f886010d06061c049860f05ae096c2a781a3035e15e400041af9a220a140cf907f035e077453941afa2060cd48f741a38c1a00c42b697bb001e06249f88601032e1a0c0c38183013e183c16b825b291a153c34a82d91a22168c1e28285033e151c0d7956505de0e64881920522ee481c86590991c42480405881e503ce1faa018c0310c02193410482d90c1a344430781a280631804307860d001e0bb412d81970c9a1b3c2b58ed905061a5c768873f0e8a2c7c01882ff05d65b1c27e42ef9a22361c6908d7480631d142a780bf05ee524c6888031050a37f4177978328061654ab296391a423742177cd110dca1cbc62685a303ce12fc5da8b8f028a3d2a141c2ed001e183438886010c1e0b5c12d81970d9e11942cb822b0d121f0c05f8c4d05ee0a0c68891db0006079c0a242b387320bfc8ed42859aaa350c5088d38841350aca178696801f183400786011a22096c0cb854f1a2a16ac677896d19f1003e17682850c020bbc10482b3001d0bbe30082850a56065c12d854f017e49bc17795b502ca572c97e42ef80020a1439082ed0d9e1bc44a592dd27124b32142c209032e0a1405f860100021bdc176864d0ad615b41158323014a439c177934d05b21a5a177c94b2bbd0a16300800105da065cb9182090ad615b4159828508ca4e2c2d142859da259dc0529467050908263078001041215e2007c1970c9a1cbc2cb8347001e1a5a12dc25b05db183c7574273802e016212dc2ef04b60b64306864d069e1804688860f032e523416b82ed0ad615b476c834d0b460d442f080032da62f8c1398495035d0d460cb91d3221e0d6c8c4434d8c02183c16b8d110a92151cab88351000617848ea91d3080a3f62176c6010c1e0b5c177825b05b20d34176860d1a22065ca46854f0cf2067c1cc857d06ba151c2ca920d0986475a1aecf37047246248e9835b8c423452177c2ed05dd0d4613981ae869f1a5412d42ed8c1a065c12d82d905660bb21a6c1970e221834176c60124150b6630787cd00010ace2b5856d25190a0e3008267a06a07da12dc6530c9a4e3a0cfc19f1bcd08ae2b683231cfd08968a0924c841731d45be95b3180d077668a88d919a1076617f8fd68347153c0cb8cd11a2a067c46c8e411c09067e2d5819b1bd6373431e86552505066e36e86e31bd506662d885d8832f065c01f9604832f183c02d41698a7e46e20a3c39919dd05166888b8f07322dc20a1c9871632073459f412faa722eb40e28c34825b2c4c5858a9d2a4a29b203ac9a500e9042e540931d0322103a07ecd591c2e064458b40f78f3654d2078c6df0aaa11ac260870b29aa536c09a88c523d623340b780b110aa109c13797b3097103661ad81970d760fba068d357096903160c893230dfe) (ReplayFast.packedGroup 6 0xa0c03f82f913ea10863858430850705d430989e302ea1b34141800f13da0ddc210852b0a7614fc29889e5132227a43988f45137203849fb442193c6003c4f6837705f227d43858175137a0f0a141c9f10506003c4f6428385f227d40ba83772a1e4bd429d853f0a6221f44f2899113d24894447847317ce0a0a17cc2f900fe05d43098421096e279227cc5471b91108617c807f02ea1ba430989e3001e27b400289e90a5e181c4f7842113cd11d64818f1a85f311d417c89ee88eb181c0ba42f982ea279c17c89ed119e184c4f142f98c1a05d2155d5db07f10a0e30389ee84e3151c36886f3050505d64f380c913ea27cc13888bb10ee0aac007807f2c6e155494f8174855727b415582f913e10d56bac89a685f327cc31d8474855727b415587130c8e0be430486f306aa207217cc6470e2627b413888b310fe27bc17c89b906ab279c4f981c306e65d6c4f242f9a8ca269a155c271116248944f380c913ea27cc41789d1038617d438989e106e61904acd89e500fe1b44041839313de54cc4dc4271819227d49d489f282cb03845f640c9819227b400789f300fe03244f689e70ac622cc422816513ca279c8f881758c1e278a0b2c9e7019227b40b289f30002070403f85631166217c3f782bd056e03843528f1913d24ab465340c993e6279c36c817509f201fcb1b8165019217d417c8d668193279c2b188b302ea238446f80c913d23c64070845d1f5105960b284fa81930afc2b188b310be1fbc90b85510ec62b2423782711dea0d544a080c90f164cfc3c682bd0556073c3a944f98db20014abf89e90df650b445989b9266e2644299954282eb279c36c89e52f521bf4459884502e913062d382cd0392471224fc63d0daa1c343e840d381a612a21e1c9e3093e0f0c30389c9134a27042e081d70c0e13049c682d785ae167a260c3991b9212ee382912c878715242a3854106ee41444df89c30786212444191510c0e272224fc49f096f151c255c4ed1b91127e24f8549060a19a224fc9a713c627944c883790a7a1246077847983920af413284910fe911d6ba989a688bb07244d344318c8214dc30e442f81da3dfa1b2c37720510ad62178a630e1e2d2c2768547134e003c3038bdb14ce29a41b28a6108d211d41bb86410dc60e642d384d11ea247e4ac08e6120a60ad48a2442f89da151c239800f17b510b61919086885310a42988b50885313b42a380551e89108626187b88837184c5a5440b8e2622fa200c61116950fbe07784d50a7255341ba93c286f71ad41bd43df8db657f212ec16f04b90f761ba8ab287b30c143bf41858d7206121b1c53106c50f561829698879b191420d436181420d821e5c4e329050f1e0029672878b00145fc40338a5e00ca1e1c52f1a390f060c0905a877725cc7c043ad8c76171a1cfc70f1c21015601e8054873b15b4b5e439187b6235a1c6c6b918010e2e1818f4286f71b0487f41858d661e1a011c18500450dbe1ed97bc86cf0c143de43638c7a58921b0c0a32e850d7629d92d48297039c29c814a86b71a24703874686a35e64045434f8c1a332a1a6c1c10ff50d1666589d318d6003c630860d2f7631a454680e7113e17b2198c80d25750bbe7078c9c85db3e045688cd885b316ac8ca42b3aa1a37ca14ec2f3185d0a161928ed8850723d4365425b8b5e1924b7a91411a2d08263208f3083431b3c9dc40d99e8e5694788407f80fe03646818b5319ce18344f58209039233f206cc0c30c1233fc36b86fb116621fc03f8cd90342070400080d883431bec45987ef01860adc354943104b501fe06186131a0601fc1418cfd0342030ca77860919fd0a0e30780c280ff030c03f825b8c1e33f203fc0c30c26340c03f978516a501fe06186131a0650b45ea80e104b601fc0738aa9266e53a4682425b9e3233c4320870f272e272c0f1c1c10029030e5a9829d1a060a148cd8cc9056633fc36b86f91162213c45c88250f9222cc422825b1f02336449b893919ce5d741cc8f6d24f212ec1b7837b018605ec10083bd040a097c0f184251e5d096e0e0825b00020a0a164d0490e0a4172142c25b053a340c44f82c9053a340c14282b319fe1b5c37c88b30fde0b6415b86a515520a746818cc9050a0acc67f86d70df222e44128ce72cde0e641de841107750b6699b829d009a096a164c29d1a062d4c14282b319fe1b5c37c88b30fde096c5ea82bd05920a2c65b89eb01ce227455442c98dae1be445c87c904090ace300825a853b183412d428584b647cc141c60d1a05068645981a11f51096e5a9825b188a33241498cfc84b70a141418d03199233f41bb864116a607242e78885104e181c67f825b256a12fc1dd839919cd096e32083771a0a07242e788830e1632dc453977f1b5e1c5412d42858506340c6648cfd06ee19043888285053a0cc465b8b5304b707242e788870f961fdc15e89eb01da081466c828b0a96096a14eccc919fa31145a9829386ee19040e493f505990a165548cc919fa0ddc3208b530392173c44387f71ef20af2141ccfd0c823e6212dcf3517a9082666c8f811775036631b8cfc806f3d142769744800b00143448fc8800b15042b38d710d761484a938fc901b200dc752800507ba13e431387e08377588c57640d98ace150421b843d1db500de7528e5b1f9100167e48465001e159c01b96770d26))) (q (ReplayFast.packedGroup 6 0x36303800c8b2f451489f83b1229109a613481d6801b184c0064133822a04cc00c97788b0300242cb81d7150216022cbcf93082635322c0d02d0826409a2bed77301ce03b4547455d8baa1572267c3a925be4d52006c4ff198a133c00692b50afa16040f3939500ba284c08b82e1012a07e478e8121023a419a2c0c0e7152115f626792b50b023314bcc939526ae0174983950d022e0b8404a81f90afa165c0f381fd18fe138c8174597a06e40e41db90328b03133c00692b50b022a440f382a927be07240e28ae714f61636328830101111606662939526ae0174983805b14260b8404980191aae04e46e44561831a42ba267ccc5256a133c64144dfa72a4c1c254400da56a00343038c830c263314267c60d052637620b2c1c902c90036309800c84ff37fc7298258801b003413f43518c1a0e2213fc5db198a0ea4267854b0a921cd418192b52f324e549ab82b306a2017402d950d017a09fc00d8f1d03ce20a44578bc0899f0c0c33444a386060e16390866886ab096401f8a068507041c1cc84d11dfe425c4a29052805b00b438386bb0c260a0c1aa83850e690a0e3098283260e412a016d2b5248e00b42828459a5e20d22203d31f110d0e16bcc911309410dfe309838886ab184cbcc91131b910d4e6f28cab1b7a2c446c2846b0a7a130ca48434d87f23d521a1cb1101de36f2141c34d050646d41d0883b0686491c309860d0e6a0e241a980ed1b622a2c8e74353943e294c52083dd141d0d3638380e10d76128c252872f06a50d0e141870701c21aec8da83431b26596457480e714590d0e8da828301da28b2141c283236a4ad41c28343069a0dfc5ba434d8e0e038435d834c86a700b41a543438e0e038435d834d068605041c28283236a4ad41aa800303ce3dfa1a1d1b5256a0d542038343070a0a0c38380e10d7646d492392b50006079c52f883f1e325bfc2b996ab23ca13344d34343870a0a0c38380e10d7646d495a83031076596466c85550686000c0f389ad1a6e13341a94407870a0a0c38380e10d76491c22c9659080e2e0a22cc38505061c1c07086bb236a491c95a8ae114de128c0f3872f00060d0e13f94610685101e8da92b506fd0e1614191b5256a03b44d3837f83ce000c1aac27f28c20d221a9cbb323c90a0e07087070d760a0c1a6c1ad09490a0e30692b5069a31cc3098c5b236a31d463688cf19b220ec1418a8e869b183430992b501da0e244eb80ef0c1a184c1a691b5248e4ad41a98c65153220ec1ee807e86a703bc1a98a8d068a20ec2d3856118c10d4e0778353152e20ec1ee8c9686a7130c1bc91ce869b1c1c07086bb236a491c95a8c891956184c3068c6b194a0d340cb8c7a869b20fc467807e85074ad407380ef13a909c60778a9684d337fc01f885a841f1a541274193801e075a0b2c1c51825012e3208d128073012c0c9800f02ca19fc0258039232e31720b2c04b02ca064eaf9965482cb012c2e3800f0cfe1c340258039097e18f41a6801525fa1b64b9f948912d23ca2025c20f009617b4387803902ca1b64a734165841e5e8455a86bf0326012c2f6870f0a8e00e425f864102ca1904517801515d607041c280e701a60af41b693f482cb05944e5420fac6e18ec0c98039097e543c1b6816503d5064e02580392cf659fc3878581147a20bc31d92fd0c3a064c36c84df16e9064e37b88e916de06dc25f948f25fa1d3c34f86d90dae285c5289015220a11641a9404b80961bdc0db80050e9e19fc31e8039291d012e33f84bf0dee3d1c1b6804b06e2001461686d52166171a025c4bf1e8e0e0c6c084bf1e8e0dfc78c8b7b019e0db4025847322e61b4433f8715105e4bd4b6585b7110622e4b1b80052b0500e60c9858d0072003c51e40398b1a00e4002874f275222cc44886d50dee2dbcb3f90b3080e3a1c3049516832716340c9800f19d2134c1414193897e00e47a3836d1e32038438d882f2866083c99e81930b1a00e423991730e2a12fcbd08de1198a254c138420f89a613fa01cc5310b2e163410784cf0bda42cc37d88b310fe4f7401c84bf0a5622c41d6889106aa134c4b0942d04d10d5643f93dd007222441aa88ed04d30ab420382688bdb372c2698a3a8b2f133c2c685971b8e134c51b4597841e1bec45987ef0a5612fc00081c10b8e3afc78644cf8a6259ea0c9c193099e14fc2988ae2899f064c269853f0a6226620c9c597032617b4267853f15d517b629f8acc8327165c38d85ed0b52064c0f1918e8327163400284bf0dee064c71e45ed8b1a165c2e3c00f2959165e2c68005097e165c78c8f4701c20e0c2e38015038252022e3c1c32ed9165e2c68597001e5c822cbc58d000a1c6c00a97550f320704a8f458d9f0212fc2c68f191e8e03841b691f50d7e0e0c99e96548b1b14dc2c684d30a6237122c6c5311469141ebc0858d1dd622cc28385971df618fc92145979822306a2c6d5b5184a27746f4450b8aa22bea283c30b0aaa154c28385cd1b950e7ead881a30a160e7a2c4ced1014a1d2413a869684ef09dc55e457d9c4a43ac83e811b208515de2bb898d137606444e24577a80e26a453a42cb85524a84187939103fa0b2a164d307059115a61bc8f388acf03b4798455f8c820df42e788870fee0adc3528ad68abb193c0eb4135899204d2290c28b032a08143e392a289ff05d430689ed134e) (q (ReplayFast.packedGroup 6 0x87600b821c81970bec065427da79e0962008c329002109a617b8fd6842700a4109421d80425df40f942138c9616f410981ec82ab1cac128872b268a05520f9c72b03b6277a0f6c6311eea18d20d4d3572f9a01620d1cb6914da06445d1419b94464062099d04f1345047600c80251c9504562719220820346848e1833521e103ae0fa90e7146100de1da8f9a80571c743fb82bd16b607145ee400d84fa515410e40098c0e18340048dff04d2346c0068133005600dc07592b5022e184c02d93072f3200641ae838b074100260068133005600dc07592b5022e37fc0048613021e1834983950d1c66346c1cc835d26b6425a004c60d001a04cc015803701d64ad408b8dff001209a468d8101020e079c83690732dee25ec4579436820337fc1348d1b001a04cc015803701d64ad408b8009130e184c087906d260e01748a293130966045201bc613256a37fc015813306664e5402d950d05c250ec39a89e3003607dc78e80371a36183403a913f08263eda01bc2e12f3237fc1648ffd229246ec885814911a500ae01581ad26b24024181854b006d034e7c384af1fe100ae0158dff2a1a00fc6478611140e06b4069402b89fe06b401581010a524ad416384a9094a1cac362961b0bb204cc004800d1bfe4e1c087811d0392090480380e7022a133457e411da006039c07b8fb8821f0f44a1d40f79f421554285402d8b0e27da015c1ad00561cac254803d01a500ae01681011fa20d0400692b50dd203dc0049527074a1b340158dff0a524bec19e82590c2637fc98384a50d8a17643428d331502043c2688e2720da12cc8a2410f8352263a015c711033617c40154101820204cc0d1854324c2394a080c1a30e560034099854324c257342b9924b0e5e4ad473b800903da0d1c8c592fb189e37fc9a8805d0a0a09fc308858109fe043c080811d02424192080c10120d907b609981a30a8600b49d3857283530a4c4ce41a38266068c2399261035a4d4425441a39b52137a0afc3030a9219a2099c61305c2184c6e4805d2f321cac39785410b420d1c1609304822b417c850811b2219043e5408075130e048c98e40eb898e133466c40e381f2011e6ff84b4806f37fc7248c4b02c5002695a800d02be269c01b84d11696182c0878611099a011c07182a901d60454bb385470012001c0d180e7235e1fcc3f6888302662e9c5cb8baf0e1e11bc3b0413382be00344d38047006e13342688b4b0c22182c95a810f022a001c0d48b95175259b409941a982be00344d38047006e13342688b4b0c22182c95a810f022a001c2a382a90b4e04cc1d68b9883475d5c1548a6714d2298c53585a708de0f9c31186e10ee2194cb0f8a6e8013269c0eb836b2dd21fb40048a6714d21c2453140098fda269c08380e7001201cc59481a31655002602a80088347169c09995851ef62c92099c70f123504561548a6517262e7c5ce80e7235e1c3c23785a71ca903ae071815f001a269c01b84d116961334023854308e63d1c78c80eb06da03844bc80cf235e149c3f983e510624e4c53283cd164d038e0af800d134e00dc2688b4b099a4ad49c98b3c806f011c08a815f0266184445680e3006e151c18a8d1a806f00dc08a80e301d603844d3800d256a2ccc1548123235e2e4c3f6846f0ff2213c42888ab1aba153c1848fd1174904ce983811581c60c0401b8047026600dc0af89a7256a039c8029023031a06a46eb40e3806e057c02389a7001a4ad416380e3022a039c1ae86030c222d045a584cf2685045695a800d008e057c01b82c701c6269c08380e72009038eb0d811519a6498c2524037808e269c00692b514b2041c07180e1128a156401b88a320da2a04301861114d20a0c5a54037808e00dc532800d134e4ad452c80e301c203ac531846f0aa22142075c04703e6057c366854308e62ef46dd4037801a269c95a804714b2041c071894502be151c0758a630a5200dc239978f034622b48368a81000e2d920d1c611056903ae0af854701c6038402392b514b2269c006846f27fe2142071c02d008e4ad452c82a9001a269c0af8f1914c60dfc07580e3034629940d4c5472e2a07aa0d1c1070dce23e447b9289073e068c42b83590ece22ac167826b03521d7498a81ed0bb6169c2ef8a671dc610021bfcf1914c6269c52c8107200a39dcbb3905f0aa22992126cf8102464f4c66c4133a56a04540998cd2808f00344d3804709a2106a023c303008e057c2a58611070a4a120afcb4d001a269c95a8aa11ed1043e37186e71681011e126837f09464ad40878e81117e1b34023802d256a1c0c309815e849b128c95a810f1d020c0c36690950b8e152c9ac8f4705021aec36483fd049a3f6a2e3c6130745043e08a963b0032043a251d2b5001a269c0838b328203041c080814321b24d4408d835c880f3b4494e435d83ae401481781070285003600689a709462dd495a8b3906ba2e2415484070c223312203c53b01da0dd426e917a86bb00344d384a316ea4ad459c835d171a03b420394f886bb00342518b75134e1b3430386471716169c1be80ed27ee0d7491c8b232cc213641809041170d128e2e3854b0606003495a8b3905521b341408b8d0c26128c79a92851646512c5c445c78b8e184c66245c7801a18345c492b51672181c5c589a714c2039c8d787f3110645422dbd1b72151) (ReplayFast.packedGroup 6 0x1ba4040800d0a7224c44948ea70f4e13fc266901e804f026401380d311f63a9c3d5887b12624b2c47040d3801a24a204cc70b128e009c47d807f001e184c49e892b0c0e536449f408191f6009e4a3800d0102009a02bd4852371009e494802700fe243c030806509fe24240ca828b038a08bc95140278d9a019c030806500ae094c0a980271f8e0b7c04c8fd12a4e493cb6a83c1004a0374980821e8133026402b802705be018403380651f8e034c7f196e312d5034e033802700c2015c0698ffb04a6054c0ab8ff881a7015c0308067004e0b7c129817f1f0a054c7fc8931096612b47f68ff70be20f3c860409984a6015c01382df02a6019c03080651f8e028c05092d1004a087ca2d806100ce028c16f817f1f0a3fe4a588fe30132111c0a58fec8133019c0308ff902ae3fea013c15304a6015c3668061004e028c05095db088610fc19680d3027e05fc04c905b28921c4c31686cb0dda1bac0dc893f2432091406d402782a6094c02b802700ca0184722817f1efa3f2c91f8fc5029712cc49840d380ae391403080651c72054c12983050d9a549c06993b506520f043ac86ed07f9034e030805700ca3f340a995271f96094c0ab8fc2804f054c129805700c25024a9380270dda1bac194893f2db2486409f80db02fe034a013c15304a65024a9386cd004e3ba409f905b289202643898d48827f054ca93825300ae018c0308f9d1f3e055c7c8402784a65024a4d87130c96009a069c2450371009e0a9952704a6015c18286cd00c248fc9a483f71bc6009c0ac817f2daa06e449882451f0e3fc47f580d3096201fc0338537027e21c42c783b1029625f42089234829704fc43882310c26052c4a84245926201840ab8ff309663e220dcc0611fca3f847c184b312ce25bc2a9896282b3054ca93825300ae018c0308f9d1f3e055c7c882d11f1d055e39b8931130615444be415384a6015c031806100ca054c0c1818905be3e34a04929d0ae5054e12980572c52492c366806700c2390c16f92d120b6146c01286cb0aea018403380651f8e028c22484450b7224fc3b781f51f79015e02b883502a6151479a415382a6015c41a83050d9a018c03380650372055c2a5975b120a0914aee90bc82af3e04497893300c6019c38788651c55054e4a483050c9e57eca368057106a22fc7c0807f027e21c40a588c30c8218344ba414b9252154c497885911c104fe499929500c6019c4ae894880af0564366873100ad02062a480811d42015e02b8f3481b73efc80085e11fe10266a4d94b525a1015e41a83e90e2a02649e3821f00ae028c1fd4099906a04fc03380651ce23c04464922d1e0d0206033806100ca020441a935f1c723c049a0922d25dd020630980810132243c2a4892b01b61f7444095c10c0e24f48a8893e81b701840328981001e24f204cc8e1013224c4268892a8133181c495893100c6018449f832b07323fbc0ab90c8810313b449788e1121e003c030806501da356c49e400d801a251c00484ed125e002425f84f1010213b447d83030a920342040c53d01021ea4947884701de3c22040c06300c23ab2006c07f001a251c49988e101b614b40a98009029602042778098810314b40338063029614442a7921712ba002403084f512de2de4970808111fd052e031886110ce214c3d5814b053624fc167893108de1544781892a859f0024277892e8537182c00484f511f60c0c0a7c54b0cd1036e03380631c5621844238009097e4a5c4b883752ac6238c30788f08133018c0338e2b242e2562006c099001a251a040c151124d00360a7861305921b3400487050e02191c055871500c6018404080db059e00347c786c50c8e351428f8d6d0c5d0036b9981bd0536200c00642cf80c201947e040dbaae211649b640818c8e02ac031806100ca02047e094c72175020632380ab0e2a1f64040809f06365accb9940818fb21c54031806101025a8406d96b3026e5ccc7c7932d102d02060318061195a20a423d801b026e02047c742c98fa600220a7c14f00fe019c03288fb128614e478281b98c1a24f20a7c3030d9a47fc1638152813301fc4a3814f04420b2447d82cf013203e403289231ec60bcc6d587d920750266366871508e6248ca3382f31b5606e404c42cf91f601840a888e085931b3418195d523fd053eaea86cd015623ec38a814f0a8652e4487414f8a72018c03082cf029e0b243d442cf81ce03bc47342c9908e4a3c00484bf235e0ae4355848d124a0a7448842538a8a1c5479a4119832a3cb2064c1190192094c2fa83731961032612981190bea032426584d313f9032606482c78a6e01fa064c07f0c82070c2a58253023217d4a1686f7194e3bec6608c3f1796032418282fd2c3a593a129c5f519660466163882f0e26070ca16825302322f42129c641285a01fc29b8563099622ec45e88771022094c491892113a2065477393b1089e1154ba992af0676155c77b425380fe14dc32081c3058e17d4a1682530592070c0418bd8859301fc2a586f7060a0bf40ba961d020e39d474b42538ac622c4427882f0e26070c37b94df06da05d40ca928904a60384788811917a50b1e7c0864114120df4ba98b4c82ef0c142a289551ffe05da118c6d12e9a152c11842c18632318a15ac321053e193c71b42838426076a0cfd00b033e2b3c581845323b9))))) (q (q (q (ReplayFast.packedGroup 6 0x544c04d850f26521d243a3857504ea150c239974d0a4e0c1c99083272bb21254b2c40278c9a1bbc04f860f1ae62fa437880bf0dd21aec00795c72a26009c2a185271cca40ac2a7874325f20bdc688806300060bbc03381450732079c63440679e464214b838c6903d614dcb13402797d2027c32686ef0d72183c6b986f10dd20bdc05f800f165a1bbc3748d110de2194c39f9493004e018c001839900ce4762013ccc51b0e16ac013409faf7e19345bc8be9013e150c2398f1127aa45049f6409f844a1a2411286752316027c190928d063a183407582fb222503ae04f82250cea003c5f4864d0c1a41e438883cd0d9e183c5bc92fb28a655f40759781132e546c1a0819e81d7183c983409f844a003c04f8675079a1d2c2ba81870c0203ac1e7860d0ba61a2c1a3872f07a2565425443d18c9a2de41e687110d9e4c9cb5143cf8c9a1764363860d0d160bc453b43cd8c9a1ae41e5c60f06fd0d0601c83ca844b2fa41e686b90e8e08943a483212316003c04f864d16f249847188c4f068255247eb43cd8c9a183c3cf8f968797395c051d3191de5027e04f80a3063e19dc8f643c18002096c98c43ad8db212f21cfca852d3a30221bfd50d272a17621a6c33111662264a47923086630d34198800f0df61b649d48ddf08962e421a6c33106d61bfa198c3310df61b5c36c86ff275200e40468ab90c123792198c6ff06fe47d437d86d30dfe00e475883091d2a1b5c36c860f0c124a645c5948917d644240e4834d06610dfe37f93a914650dce4108cda86d7003c37b84bf007204c44fc861503ae00ec9cf435d83ae00521accb5b155a2d521a6d28f116a4b3a06bc7fb0d321a949c0400d801a035a078c00d01e1063e006818e867b003473d4103801a040a0bcc00d02f1013e006804e8277003409d433b801a4dc219ac00d1cf10cae00693648637003497f4315a39a175c898424b84961f9a175c3050c9615148ff84870d6624b43a342958ad63daa0f5cc9d190e132463441818c8617ba036c1eb030201b404d8e152652143c14a42a39c2a0a563748691017616220f5c06d0e66561414a824503d617040eb860703020ebc6b482a305d626bc2688b8485d70bac26887c51a610bae4fd8a2705bf0a2c1cc912085471ccc12283af0c0e01b4ac2829503d635a42e081d70302449c16f82a322890b7e03685c10e66075cac29127048a0ebc303829503d635a40c08705225a0a8e1cc8b85051634c20f5c60700da0a8c0f589c30e0a1ccc036818117ca56142e081d7048a15a460184ed21aa065460d41eb8e6601b4151818117ca56142e081d7048a0ebc4e18569180606b498381eb201e402418d42a38e6609141d78bf4852b181c0c0806d1a82307c3e28b96849b0a54988418183020c840c1d29d0d16060a0c0c06d05460cac0c0962b0d9a0b7c38882eb0d22259430386e92b0a576c126843b0b82075c004833512ae0c5219ac733048a4becab8854d063612747c542df86560604175824d08760b7c1a5432b85d6025c048964d017a0b7e374830325f61ccc30382a3048a0ebc6b49357035a4c1c6ab831a85471ba488b818101221194151818305d6444c8d687452995060e004870506910606b3b918b080d021e0c081831fa101b6399806d010e0b7c12242f9aa560bd216fc64f075e1c146e4872f011101b6164806d0c0e1ccc12283af0656072417c82df2f32442217cc733048a0ebc442887705f232d41e580c286572e145c988cf172d0c6e5718af5119e2bc218cd4392c1e087a036c0870e6609142e082eb05ea0ebc036820f8d12549a036ce07045601b40349155041d021e92380870d124a74a93818907d9021e3998245075e021c88482a100b90c563998245075e17041c493571fad021e3998245075e193ca3c82a10d2e4d5ca86808700b50bae382800885bf19041bb89151ea637ea168c009210d002e005974a829b0bcc18e814c859f13742b4429b89da0022122ccfb044e091434282538c2633e2126d4752cee3f42122c60f0c1a35d2119c15b04632b4c0eb422f801e33ca113ccc703a307443078cf283a350b4b568bd30382182400a8cf5266e537c1be8cd683732adc0778f7082972a9c0a58cd683371bec4598aa72f0e33da0bfc095012e5a5a0bac31d05e6182c0a64159a7a6322a0abc65b1f0215f40a98ae327a626620a9ca1918de2b541268d8c829b1ba43a582eb1a7613f20a5c0ef156e0af412492c2827f079c59a81c90c5103760768eb480e344540388227223d036e13e933081a737fc18097992a1a2f7c12c40c18ade15c49464099a5ba252c1a640679a2237f4177855100c50196ae882bc80c7321c0608b8e80c311344c2405f85fe03e4099819a804f35d46c388631af10036006802711661bec36c8930804f003404c86d110be1fbc013871300be018c0338061121e019415b9515054e248cb568931127a16bc000928103a2487436586f11292145449980818bae0362032c00d0382000449e81c9121101863ed800d00c201944c08081113e24f204cc00d125e461400686f702e9020603080650465009e4a18081001a3c5444988b5004d02060338065010222cc4488099127e250c2d5863d0c490266300893c81030034013c0390dfd00360138933010224c4031806708de0034030814d1252062c27f4027804e2524002807f128e) (q (ReplayFast.packedGroup 6 0x17d4037807f0a6e579493f417f863e0d8499a968320e105de3a584490e91022e06f806f0c96008404592c90cfa16ec3a4838d0e99055606f802102aa025c768956e80d751740ad406986060cfcb9a4021860601ac010801700d207cc0b14155a592037c37b8176828b037c181806f2332207c0a2815525de15ac9649643068d055606f8233103e051414b919900de16640bf81550e960d84853415581be207c0a2806f1d1601e42a487110d5e092c0ad41458a92466419095ad0115037e1ae801501be05148aa962c828b05142fa81e3007206820a2c2310029037e3d080df0ffa462c33993110d021bbc03780151662207c99a83010c9e0a7cab7969b0569037e45b87a0818f1c4410a83fe80df031c0378155028a037c0d1873f0f5e00520d1c06f028a45cc06080c7000a519c2fa81a3097e00e4a608f4707a644220d1c00500fe031ca3385f502aa0014abb806f018e519c2fa973f0df222ec43b814522e603042a7858f089a442434b8d252e390516037854f018e00147c0814515a617d4b9f90a500fe1be445d93f110ee1d14ab441a1a7ae311a0bbc3032cd1055618186f72cd20c0c8fe80c100dd0516063881e80df031c0a2806f02aa068440f8093245e0c0c32592c900ee09f40bb41a182aa48bc83890a70e9a1aeca84963e82ab0fcc148877680df051487981450d72031c00a86f700de4c34336861f1cd60c7c44d90b8828b051406392e10bea349400281550d5e1b4c01c81a3002a55dc0e081a11d51068e2a295c882ab051497085f5018e00143a5874702aa19d491785450bea031c83880772a5a038462386db05521bec45987ef29e20aea0aac0152aee05540e081a1aa8218f465041559a4a57e46234145818e4b842fa9311193e031c61892e10bea34940028039072a3aa2063c6cf0002031c2ea80aa818f031c00286f709ee031c0d0814502aa00020a2c0c703420014178814483430014a07414597d229540a241558382568a0a2cf8120a227749d140c78a86068404f40998a8611cc96e894b013256bc06340f781ee3e841858aee811f324415e405f801e01fa008c0110c1e5432021c57129b900969a382850d2d00463078011060a19441c8935703fd0046007807f0c1a00043078cd10c1a00046778453004a004402193470d121bc43078601140618340008d11001e0e6426484fb2405010e30786010c1a000468882f1001e010c58b8e171ab2362c6f584c92a9a21cc43a9787104635847114043801e01fc30680010c1e017c0218cd080bf00043068cee8087003c306860f0c02000468884c90aaa0f74696929f10e621d441188531a3e5ac41b6801303d629f4700402585e21834000860f001e160c18480250086017c58b8b0315da114c26487ba80bf003c178860d0c1e00042c18309004a010c047805f032201fa047cd4b1ab2229469c84530f75017e00782f10c1a183c0008309004a010c02f86011a220ce44058809244a023c70b9787218a2dcc70986530a9e0b4c74c94b32899023e677880f10ee13242c940439a4635e45678d8b198a0644106402580be0c24178860d0002183c008800f0b061bc402181452abe023c01291791a4635e46c381912ad90516378977d28ae19b41fa97310e8d009602180110de2017c367808f004a1264b5b836e804b180430680011a2245e467783990e5e010c307865100be026c1d48011004a0554035814482ab0e1c24a967c828b01a47ca40258c0218340008d1122f233bc1cc804300220c94307865100be026c1d48025026e0dbc1218f94811f0e1c38886510d9e514c0aa8251092e06f2021c60f0ca2017c007860d0b66004c7cb86c509f61284252872f0085017e007860d00020bc402f40118c1a0bc417b8651001e180430792f9002218340008d1105e24b9428292d9189a1a5c0428e4d0006079c5b4814502010046307935705e218342d980130c1e003c32881a3043e1a541348011011e43ea008c651001e183c2d980130346087c34a8f970b621ae430081f700021834178826905ee43ec1fc800310d6004210fc24f043e1a5a0d1c68b0ea900466888c4d0022079c0d1421f9006087a178c60f0b190bbe07684fe85bf1bc4062428fa66e018a13ad4a7120e10cc18782a910221fdc3b383370672545493d80af02e20cea130cad3003d09763878e92844b0d0c1a941eb9b7e5e1c56f41d5839a06020cfd50d228906661548f8115da32a49198c9482df05bc130825d0f660cd200fc60d0332183c757819f0c1e4d5c00f8be90de2077c00780631f6a19340c380bd017607542e988af000235bc66841d58c9a0f2a0cfc60f033e1bc403187110d9e0104147419f8c1e1934363837e830f0c8c37880a51c623bf4287401f8de2183c300806306461c443678093064a53742b88187003e0bc4363857925c63e5a0ccc00f00c613da075cf8116962e045c796eb028a0ee204dc3810331018e307806300cf1fc401f81d480c71934300809f00c6183400780010bb213ec36295d9094a0bfc2df406397d2027c306806300ce51dc300864d1ae60e1c7ad800106da003c1ab8cd11a22026c075819f1a9637540e282de833f067c8928d38833f0e642648db881d72e3c5d181452dd61324901409bab8e305c6158c390e1a14dc2e88d1e80cf183400784fa80c71834013809f17d21934007860f0d16) (ReplayFast.packedGroup 6 0x19b43a3854f17d23a543238331117621dc45980311f021bdc44c870f00fe135c2c7844d004a5d3c43581d10c2901c601780330cda1d1c2a78be91d620c943238e9506460cc445d8877116621140188f8128521104052807700e2226428e86a300fe0dcca07848d0b1e0384226815d016e442203bc03100662fa40178eb1061219b43a38331117621dc7c0917100422fa42a78c2709ae163c2269109050e50943208cb8806700cc0088076813f136cbd8408f9a4a2262019c331117621dc459885f00623e0401c808f064a53742a785711cae01fc2c7809f1132100c31e8db3006637d2047c07700620c8c017808f06ce21ac0d5854f00fe395c19888b310be5c6c04fc1af0661023e03b8305133e193c191802f0e224cd40478e091db2517446d91ff1bf205dc23e81db14022b1a047c64f060a5a24718407780623e0419888b3003e4074b17942d1a4901c61988071116500c6018802f013e0cc4459808f064654ac0179117001e1524388830506ce0e4c4cf8e09014a3ffc03b8502813f445c0028021025619b475886470e8e18cc2b68e4d1ed5023e002808f013e256c49a89191131027e191952b005e445c00780310a92001476980a506d608ac04f8c310a762264204837d2c69027e8848a45016e1ca4065408f801e001443f873322e2023c44c870f0d42367496b8244811f5cdc2f9960c80e3226406b86b11e2500c600a8193006204c419888b3000a4da472b8899007700540e0833111661fbc0474031800a00bc0958eb1222e3a5433687470ada0e7438c809520d100be017803b00e2001437886ef0e66027c01884db098a0914675870f0a5e02b49d284c51826320432295f8815b00bc01d8031098a027c08680710d5e5a3c0e18ce88063027c017810d00e21bc435780312d1e070c00a81c1034100c604f802f00e2001437880ad025a00c49eb8bc4825b1bc40388005005e02b43208030815b027c017803b00e21b4c29d9603000a02b478980f31d5102b60e695cf29ad00c675c93d7176d00be038800f021a191c35c866d0c5e01c4002803108be00bc1eb97310b4100be08680710062001439983af048a191c33686ef0d7218bcb6c83e50de239ac90c812d0dd2344401d802f09fe0bec07684c700063b742f0854f209a25146b5402f821a01c4018845f2212191c33683af0dde1ae431796d90de239ac90c86e90c2e00ec357802f09fe0bec07691d5208e433c2098fd8805f15fc388873322da47dc8fd842704da1994409883908ae02b40178fe680631ba403880052cba1bbc08686470d7219b431796d90de239ac90c812d1a2200ec3428eef07120e648b68f3d23f617740cb8030825b1ba403880052aca1bbc68886f1190e37740a28b8e8063328c0188ddc821b058c37486f10256027c0868ca302aa07245a2410d80e21c4435783930dd21bc409580050dde344404f810d2ba6559401d95310fda54bc09641638dd21bc409586ef1a22027c0868071000a574cab28bab2352055637486f1025601c4002965d0076321c5dd84fe8257008405f409f801e01c201dc071001e01c400286e90de21bbc01d8d112aca31e46da8145170100ee03880050de21b4c3578021017e027c37e88b3116a1fbc0958c731b3a545401d93bc82571bc401086d3013e1bf445980bf00e21bbc35781c302561524398868522e217cc1f88c06813f1bc401080bf00e21abc04f81c30a921cc4095942d17e104ae03886f1004202fc0e185490d5e1cc48b880050da61ccc1d782450df622d49de409f8de2008405f8071000a1abcb9b8c731b3a1c3caa095f9007707048b8803b0e620052038c09f00e21bc4064815519b501c67c08071013e1bc4064812b0da61bf445987ef108a05540b381632e79059ea13822682c7070400a86f1004202fc32386e90d5e47fc1828bd7038a0d62095c6f1004202fc5f4846d0de2008405f86d30dfa22cc422885f091a01fc323846d0da649f407786f10d7219b431783e50a26143490b854f190204ac30f82a92a45055604f86f100422fa405f410d8b4e16ac70d409f813e04345f486e90dde34443788c791702079c36980111b7e302c2d595b30c1e1fcc6b28896821b027c37486ef1a221bc43698be90022183c62680eb19de0aa4aaf846b17ba3454be495b2813f027c3748d0a813f027c0aa86e917022e3c03886e90dde34442d3810c82ab1ba4377813f1a210516a7287170981027e37486ef1a22169c03886f118f2043464340718dd23ed437880710192183c85240718dd25aea037c5e10005009e88a807104463f3a010c02105e2008400780210002009c0378dad25ba56e404f860104c2183c72b978119322974051409f813e0082013c02104c2008400085d30042000401385d516f1009e03780210002252c01386cf0e2237e47d19228804f0084007802681bf3a8c7a4402780422fa436980390042009c7c0806f1cae462c1e08ea88043008419093f1103d0086010881e8197058c98d816681171384342402181be0c0c03781550042192c045831f01961ae424387410c5e08741af934f086e4b2400e8077140e3ada065c23301be0084325815501160d84181806f0dee084c065801703e645ba010c155028a08cc06f806f034606f41b0831f0042029403b80690e5605fc75b41bdac024df20d1c233028a00e43698155089a))) (q (ReplayFast.packedGroup 6 0x322c4288a3480cb055c0a9884d00ca07145e140e59f0237145718d8d144e0374a5d40e38e661c2c7c08d9b01ee28a405e8c0f25d218346e340bd81ca0562014ca630052269a059caf70d3637ba023d6ab172500a65c28b9301ca2dda011d38700460514392869680471b3c3948725004600fc0eb87bf03620952011c02907c6011c05980e1004605dc36686d1144606dc3668dff0ee60bfa059c023028a1b3c39486cd0e4a3b5c5d5808b9bfe0962023c7270e521b440718725028a1ca46ff825900461b3c36680e88053008c0a287270d9e1ca436686d10e4a54349ab80d104b2288c0b380e880471b4401886530046153c023926f00523dba023c0470e4e1ca4368950d01a20052023c3e30052059c72f80230a9e1b4401886530e4e49bc1f085a32a8d008e01180298da21c9c39480468047008c1f0817d0d9a1b4427b8167004605f436880310ca60514014808b017a3c5c7608f571e9e02cc2128e9f19b203b40778901160a05bc45040bd8da2122475e8cd88117059c36880310d9e1b3472f919102aa5314aa340298da200a475e8cd907b6058c72e402987b63cfa011c17d0da200c439386cf016e027c05e941d1eae3d3c0458e9f1e7e33640208df1071e5ebc0148e5f004603bc07b408b8da2027c3678f4f1d3e33641bc808a817b02f421e846682fb1c9c2cf86870b3905de0bb817d0d9a1b441f181b71e4d05f6344817d010a3c820becf25016e5eac1d88f1e82ef1a24393817707c605f479085f105ad05f60bb83e3016e3c9436786d1076213a478f41778e4e168a0bac3b7016d059e36880f882c713147344155a14a52a20a2c7270e521b4402386d101f21b340a287270d9a1b4405d9377270e34a472f41459446323c00a40e99756393a072c0e918a502de05b80e5199902de30380b681cb2d2c05b860d199603941898f7281cb058c0a280e50a620912072c1550a56039405b87151d060c14b5241559c6602da0a2c1550d0a007c0a24155828a058c5ff82bf02a905160b180b7028a38cc635416382c61c6c05b860d19962f345a594eb039221f44439225111e1fdc15e8f77016e14ac38d86cd1e6a1cc438a8ccf198e1404a884163828a055605b860d19962d2ca3288870fee071c110852b01ca0af40eb8c410f8a32bc1798ecf1d060c0c7bb4145969602dc1a7871b09810396396872b0e3e02dc0728145169618e4189861c828b14ec39580b71d56330c2769440825b14ec2b3410d8e0a44aa072d5c1199502de668857b001e3aac66880e5025a043418980b71ebe0cc205bccd101ca0c4c05f8333016e1b6c472412d821a0044665410d99a203944178331116617041898d7d1d562262072ccd10af6334418980e5066222d40868be9001e01347ee91b8821b00445e640e599a217045f489b5068902de1a2802118a102b607c912b06ca4092054d213001101de3068d90806701dc2e080330d0a3e041bc80a914d64e8c23c40a989222d62019c0310066384c03b80311952379ca358064806701dc0198009097e4e8c0ba80a9015a2c044268aea815b0aa41be96dc8153326c5a18c8503920192019c03300ef00c46df8add19b217049d18a2116fe072415e87f50f2e15843098684806700cc38b8031005e01dc7098d551626064475d880b10e60ce4184874b0a9e02a477c4077a74617047c086130d0a0de423c8a6b17420fbc5b340339f0200cc5ac81c92bda1872019c7f3251e220c1be832e806300c47c0807702560cc445987ef108a02dc056803301de03945f640338062009405b80771f020434386861b0065043601880b700ee04ac19888b31f02550a056c0b700ee04ac19888b3004a00c47c080ad09022b7205bc077016e032e0958011003d02de03b812b066222cc01280311f0202dc056807700725a72056c02100ee00c40178cd9196200e4062407780ee00940188021005e2fa405680cb19b232c456c8db103221b5c7598ec8819702b45f48025006201fc55b8aaa815b00940e1408b85da2bf203bc601004a00c47c086090d0a01dc09583311166022c05680b791ba2c22056c0210062027c01782ed156e0314658408b80ee00c43048685013e0084017808b19b232c40628031004a3e0456e94d114bd022e03b812b066222cc422887f00621824342809f004a3e049b5969d12be2baa03bc0310c121a1404f80251f0201dc19888b310fe211404580b706f202b424540b780623e043d28cd8815b1a9c0f185ca811701dc19888bd102222ec43b86090d0a022c0108031013e009466c8cb11d8e2b62045c031004a1824342809f1f0245f40778aaa80ef009401881c300ee31cc64b827129e901de01280310c121a1404f81e327ad01c619888b31f022264019c71701ad00960108031004a03240958be9005e19b475894fd04f6340464f86fb117621dc3a3818920ea4424226854f1f02429403b4025805e00c40198071015a19b43a3854f17d23ac419283091d2a0c8c19888bd102222ec43b8f810042009466c8cb1066e0a1c884844d2396022c2c740ad9d620c9474a866d0646151443582eb07aa0292012c031247a00cc038802f0cda1d1c2a78331117621dc0188f81004a113403bc58f00fd0096010832302fa01dc017866d0e8e3ac41848e950c8e0cc4459884500623e048848025050e08ec22094250cae3d642454077805e) (q (ReplayFast.packedGroup 6 0x20c27f80e9032a038c5a892a30be6202a074c08300fe009430384ff01c6073401280e901ee040c16780a88207367ca328b7681ef221c3fb8a79057903a601280070a9213b43098dc881c7001c5e98305004a184c15940bd89c602da053c6130049020e05e80258046001c67c80e319f60914012828f266e03dc04186d701d225dc6468c1d06620c8c45988b9116222d43f7888d109e29141728df52c6a20dc2d5978d2a560daca83856b146e371c2a780a507322f84781839b08e2029c2f393db075a19640d382b70396040a074c08301c6091467c86d70df622cc43f91508107001c0718cfb19f2009499b80e9010650b460f40f781d203dc00380e319f633e4012933701065674aa040f7800e038c67d8cf9004a4cdc122828f01d20b941f840e9800e038c67d8cf9004a0a3c67940e3800e1ccc07197bb19e5038e0118cf901d2038c05f8713000e03241c98bd3285a33e2071c0e319f203dc117849f00fd03de0718cf9066222cc43f863b0e661c2c0839675016e0d349c98dae81c7038c5e98cf9000e1cccbdd80f681c7008c0038305002204e42a580e3050237d2071c023027233e400380830a960c1419888b310fe051c1408dfb22a2038a0a3ccf900fe07741984139802233e419888b30e1633cc083c8a919ad03a607481070b4e33e40108cfb0daa056c3209750820f041c09c8cf901d217d419888b30b82001c0ad828303820f6453c8fa8827333e407485f5066222cc43f802119f61c2c003815b03824f746fd808311523682083ccf9105603a667c802119e65eec00340b38c821c2c92b404786ee038a003c00709fd00a61bc80b6800f00a400380b701d204e402380150382051c0838af32a7a0cc2023c1390052011c09c8029016603a209cc1c301d3001c12980b6800f001c67c8aa701ce00a42bf824909ce078ca6140b3801e3d746ce4047801e2bca003c04701d2001c0238ae309a200a41d786071c062bd41cc8a630392067a023c04700520ebc00384f8808f03e40038029075e1834023860709ba36746cf806d1b4a5362023d35700b601746e48f9b0032024c09c40078052001c25f84ed008e02cc0c58cb116c6039607281458c1a34fa059c02909da12fc5318ad501ca03a2023c02909da03e40f88705203100a60598af10052298c3068af3008e108467d40b3808e33ec38580290c1a02cc51a8a370862269a059c07f005202f405980b716a2049607381c92c621582059c613005102a630980b6808f00a403680bc8053001c65a807f19f200a40238107066222f440888bb10ee2a9cbc0819119ca132c34e93ab19f5011e0148be919f62a9cbc081910c1e02dc27085e9117621dc9d58ce48053001c05f8331116600a4008801f19f656d4bc08899000e02fc19888b30152011c3a88c20815318f457b40478a72465a014c007017e0cc44598aa71cae33dc1868cf2800f02cc0238029015233e419888b515e2008467d870b000e05a460d4047800e02a467c802119f6003c07b8bd2800f02a467c8047002a07040108cfb0daa066c003814a808f02cc5788125015233e41788ded004233ec0238a2901ce5312059c0b3005202a467c83311166008467d870b028a1554178949f1b8d05160598125815233e40108cfb18ce4fca059c57f005202a467c8331117621dc0108cfb024a127c0594125815233e4092977d04b60052092cbd3015233e40108cfb01ef56a467940bd8c1a33ca054c0f7017a02a207bc0bd00520bcc6b180b70c1a181c6bb80f7146a289c51c88cf146d03de07b80b701ce048e983806481ef15cc07b8a6315e60724a869134817b00a49fc80b7001213b417984ff01f207c4032c10f035a4e1c6ca402980ca00a405e812315f2324c6fb8cd51b45048e05e8065038632345798d9d055206e205ec065017a041e0e181ef191902f60328029192637dc05e8df717360b343fb81072b0e3ebc9c14107800e549470040bd8052324c05e8b9b0526038e9c980b6817b00a46118c932b0e190c5cd80bd0e660a4c12240bd95820672032c0650052003cac382f11846324c1718faf033a2e6a032c02119f600540e082f12a82003cbc08c8b1786592c99d4029801201942768029016e12fc05e8c7d15c63634154860d2dba0de46e340bd8012019401484bf017a038c4cc89d9055218345238a37039a0f0a071c0bd001200a405b84bf01c618346468b3b01cb07242b440e38c1a038a05ec00900ca13b425f8ad518de286432d80bc81c703b423594ab27a61fd42b2884b1a55019600484bf01ca01940718cfb00da041c3068a36820f33ec03681070c1a3232083ccfb00da048c074c60d15e5039601480b718fa37145718a272362063407387f50f2e42ba032c0e50e16019407480e714c618342188af281d3269c385860d086228da032c029016e01944ec8555001212fc8d787f510ee4a7a032c009097e03a4549810700ca46ba074c1231885039600484bf01c72bc46458a3501ce02f68d8810700cb1fd43cb8124805300241d784ef09e2091407c8f8102ae1ccc2b981530052019407180bd15e1038e7c08009097e1c2c2aa94db1cc618e42a694b880cb002427784f102a60ebc122870b097e31f46e28ae3144e0aa40a881fb082a5b72014c00909de13c41d78245097e019401440bd817a28d2032c15302ae038c072806508d6) (ReplayFast.packedGroup 6 0x19497780ad843602b20b1c0a909e213b41a840cd82c602a201bcd4d006e3e52054c1ad021e0024005871101520f841ab922726ae00640bb815d0d121a3ca938307019905de37483c68153168c2a485a1000a02a400594770c264c1c85f817e8153002c054860d150102a60bb817d015105fe69980a882fb165c0be913d0766450a0bec3b5076e44ea0bbc00b1d11054e21797648017002c0bb80050dd21c4401f86c30b46151c0a9937882ef002c278950c82c71664107400b82ee0a840bb86e90016002492382f90c26445c1398ed8801705dc00284f109da002c2ca872b0e5e09dc374871126ae058c12b400b82fa0274050856b0016167a0bec4f11d5e09dc0528e15233d027e11e8239013d05de0bb81710dd2093c0be817f0b3a13b492780050e22058e879816282ff00142b6829482fb05dc0b88dc109da02540bb824f000a1ba438883c502c505ee05290692c6505de0bb85491c7d05de0bb84f126ad05de21c859d0ad615b42d180b9014a0024374842c82e31cacb42416f8dee031e14797ba8047008c063416980465a3a0b3c0230429058e011831882b3008c398415780464a2a0a9c0231bf1054601182b08157008c055414f80465ada0a5c0231e65051e011932e828b008c7b3413f8046410209cc02323fd048e0118392820f008c416410580462592081c023050103de01182dc81d3008c65640e580465cca071c02324bd0336011923a8147008c365409f80465e0a03ed0db2146142486b404f8bf218c406682ff030900d601a86f7016e003c03e8031009a020c008804f0b5a00c404f86ff1172223445987ef1f02028c072969d01c6599c5bf89dd1641039601896ed1de6039454d8a1b073d039631f80e914ad028e018809f0dfe22e444682ed160229945828aff139a2a52027c0350c0200d437b8083002201f4018804d016e003c32680f70bb2070404f80312bc21be445987ef01ca028ca8a804f1685039604f80312bc21be445c888d01ca0e7c07482ed01c75a7407140e5813e00c4af086f911661fbc7c095b301460af4b7980e5193203bc31f8a9a81ef079401a40e995122a0c4e68a7081c722cc3f7820b01c6039663b8a8f0b9a2efa071c8b9111a22cc3f7803103ce262c99295b30f262aea051d51505da2a52041c0350b5e19341bf407d806a193437b807d00c6180404185af00024b74051932711464f140d986f503d9028e2eb92dd0b5e193478881ed007e4f12041c039006a003c03e86f700c6013400080992b6a5e04051407d802200d2027cb190b9a296201ac025016e020c37b807d071200d426d8379009d00d60118025010601f406481c3017e1c4c01a839301c500d601280e5275222c43fc88b30fde00d4064857f0386050418786d52a2a46bc0e78f0b257a32f476440e580fa00940188c2d0dfe22cc0828ce281c700c463d95a9177d01f60128641016e0094071807d275222c491288bd006a0ddca6f82752ea62cca071c0250c8200940648005000e02dc1bb8531141101f661680250dfe22d403e80d1a87a001a03ec083017e00940e180c906521bdc17e80350a9230b437f807d11660344a1291c7050e4204071938b2251038e0e09357168e3f544e7864b060a06a2068c0230192070c05f87130be60e4c3b4404f85fa46fa01ac025016e020c01a97912bae013a01ac023004a070c04180350191013e37c8641116621fc1bb8b1d0b9d00960418025197100d6b4780be804b311c0278035004a07bc99b8bd6809f02dc62b86db0dfa22cc3f795b316a900d66868c47061e013c15494c1014e52dc9929139116222f408d92250ff200d2027cc4703de050402780b717ae15fc18782a91fd2269c273921f12760aa418788b3116222f43f792250ff2204413a94a7120e0f7cb3183390cba197c9cd817b051a0cf2027c04f015f07bc623404f804a020c20580be806b4c949eb803505521b6cb5c88110e1652dcb43830f11a2448c13a966324f610cc13181710bba07a4057832b009e4f92012c083016e592401880a711621fe445987ef01a2009411080e501c631ccb288cb081cb029c45e881111621fe491288b30fde276c47794bf13fe241ca8a95e32cc6097c0fe818e804b00c406886d50e16029c45987ef004a050445e88111162489407289db11de52fc50e89c713fe241ca8a833711424bdc0b8822d051a0a2421985eb0679039601880a7117a204445887f911661fbc0718cb118e63c2c933811b235d038e01880a7116614ec06e40d180623294526891d1b6d00968148025235e2f1c8be40a79dd6461a041d50d02b501b60118303053e193c2d291ff000d00968d78c72800f00943068007010634fc041800716c6020c003806d18aa009409f86071a81001e01280070606029c00480d1029e13d2068c0a7004a001c2a48303001213b4068406d804a183401280e319e62d4403681c90c824f8c0728cd7166e36bc2f740e581ca029c05b819719c90396012860719e9038e04180a7016e00945b189fb01d234f427180e301ca32c2071c0e3000e152c05380250e0a137a074c0a7004a001c2a484ab004a020c5b180a7016e27ec65884dd01c9038e04180a7016e27ec01280e31a7a349c65880ed0245038e04180a7016e038c6a080251a620e640748cfb00da0512074c57f0e66570c2b9810f23b1038e30380248107)))) (q (q (ReplayFast.packedGroup 6 0x84bdd4031804200540e9802100ca170c0188331116a2f5cb9491b8806300542a58001015a005437b80212f7600c437b80250c2900c600a86f700425eec03285c3066222cc02f939300fe14dc44c80f309ca029a010c015004a000437b8021006200e401a803b0de2152c389864717d219b419190f30c2a50a428c8da701ca013a01dc0350de200e400a80310a96009400086f7003603d401d86470cda0c8c87986151b4e085c1b49428806b00c401a8021007200542a58025000201940bf875b1b4e038403694c9116500e600a93370061005600a8011007101b619896e50df50056036833111661fbc0328071002a070415e80e713d901c60328aaa80db0194057404ba6ae1f3406d403b97d2000201cc35d001e017c01c81c50002183c0418331116622d43f782b72efe1a948dc4039801e00540e08001004a2fa4ac188b30fde0af482881c1004a00045f4958311661fbc15e80e10dee460caca8f18804b00e430080650c12009201cc6f3000201b401c860100021c4c3258d010cd6391c091803b00e2005201cc039055e00042da804b1a02085c3048803102d01c646d823706be1a5a025c001066222e43e486f300be01c40f0804b050e080a025c03900021bcc19888b30fde0a9c680804b0422391c335864b0d921c4c34b940d0c12119c05c8f0f028901c6723866b0b6a17fc30487ce807300e400086f300db182440e40398072000432585b50de61c4c051806d0cf6012c0918e47020600540a3811d271101b6325871300763402025c23f060a005201dc123027e08fc00a40398002180401c803b00fe1804032804b00ab1554674404b806218040328d0c8077000430083310b6a1bcc38980a308d200e40188f8100ca429445d8877116621142ed86170b8601fc2c78ef3007636dc208848a807722ec43b85910b1e02c4458884f244a019436a93d9258e09bcb66866319d221b40bc84b8807316d43798713014611a419888b310be019492a80072f1a391c16183e504821432000c0390c0201c401d80390002152c60c80bf007201c4000804b00fe11fc01d80a500be1bdc003852d05e2020402a4001807600e4178806d0072000404c807080db001c05f808f0a6600ec0368038811f001c05f83311162489402580a5018a023c19888b5155e18fc12e807e818b00ec178803880e301c405fc185007101c601c803b00963e04036c0a505e20cc445983eb0ef100ee038806d009600e4008803b185253d4077864527dd023e5428a8914fe5644541403b817e00e4008807100da0cc4052804b2bea183c05b8a5d007630a445d88770a0e1182040c0c72be901c605281d3007101b605f86f7014a012c01c805f00da01c402ac33111661fbc37b834d1132523c215805480e3031c7c0406d817e012c01c8001038201c406b80812f010156352870d2b7e30ea025c00f007100ee01c80010382020201cc0c5014a012c01d803900ca377c36c86f911662c34bc38e1c807700ec0328d0880774ea445c888d014a017c032803b004a1824065403b80aa193c02580a500ca357c06c801500760704123945d11b601b4a7684732cd500ee9d488b300ca023cb90803b2af103663278055027e012c00a81c1009601b6032969300da035a047c0652f0e2b9a02ac63d00960194abb948e809701940478331116a012c00380552779012e02587150246031602f8039103e029e0328bd7135632e2047c04b014a1bdc50a80be809701fc05280c50096193c0478007060a04e2047c331116614b4032808f00db019402ac63d1a11012e37b8065017e01540aa80bf00aa3e040328d5f014e22c491285c5062e01b402540cb988e34344e68d06818b031440f80be818b0cc4459815f00fd0296062807f019600c4052933702560cc445a8005000e30c49de40a5819604ac37880310dee0c8c06c952b222e00540eb91550c9e029476c93052726538206cc07f018b032c01880d9007204ac19888b30042019499b816f0c0a019437880c5155505be032802102562c2416f8d4e81b3036409583311166057e0328c310a6e023a06cc0630061017e0328b5500be057c0b780d9006a296c0c68b5d00420b7c5a4418d82be036401a83311166017c52d88bb10ee02dc0b7870b0ea2553458d82f1169103660af80d900be296c55b8b4c81b305bc0af805f0706000437f81c1116622ecad180d910be21dc0038a5b08ea2d3a0b7c05f09c2183c05b415f82de00c45fe405f80be057a0c2c60f006905fe05f8be903a5057e0328b5481a30384064cf11000d015602a88be80cb2afc032882f019205a40e14065834a019419888b501a1019655f8015060a019207dc00501f6018c0778ce081f7018c3008d11003e3d340cc8ade81170dd405b4069a19a482202ac0550e3e0c0c14f808a80ab323c390871506060d1c6ff8068807b15240af8dff2cae1dcc02a803d01f505de278800882c7130c05b40cd828202a2056c303020502a68bc80658c9e04e2005c0650ad615b405484f11d5e0a8c05484f126ae058c032856d019a02dc276800b000a1c149c5810f02ee017402d9307004e025400d8d9502fe086400980ac82ff4d5c7e9815c82ef02a438280a909e24d5c0b180cd016e13b4005805b260e365400c905102ee0572032c0a909e213b41a8860d0152033427880b709da002c0eb8705260e) (q (ReplayFast.packedGroup 6 0x293c5178399099201b687887052201018e7628cb88087150c2398b651ea900be15086f110d6437c0218ed880470614a674001800a000401780231bb6018c9bb924680c70bd4011c0010dd200bc002806303060c842ba90f30e8e008c34480090e0a06b46ff8fd680c7002404b9376805f000430980010dd20b4400086e910d6018c043929d231600bc9469074805f01b400a80010e0a021c94e80630dd200bc055860d08e6150c2938107286a39345d8408780c6000401780ab0dd2183400a871100da11cc2a18527020e055c0d6820680c7000401780ab00c6183400280931afe021c2b890fd071214942a2870526da3f5a055c6e90e22059c155406d800a13d2031c0010c26543403193570222000412782990d162002031c02f00021ba4a52801b0c26016a017c0010dd221ac38886470cda3a548798eb10ae200bc735862f02f609ec28b85191c9a038c072402f80021ba487985711d623a5443586c5005e05ec0748e4d05420024382946e805f000437490f30ae23ac432387111d3600bc0829074805f0004374866d0c8e00149364001802a0014036864d0c1e4be4036860f000a030c002801500da2fa400880630c1e00bc05b803116da0004003402f805e063401a80af03ce280c0bc84f31f6a45d2000c06d0022018c30780b708a603043268015031a00141ba84d500020bdc18a8d7309e61a248f3400180da2fa4008860f016e0dd4060800500c63e0432680ab00024382060c06d002203040e280708183005403680110c1e018c00280ea80db066c03680b98392017a036c19b0c8200540c6959f0336017c166806c802b005430380b90ce618040c2819b13f200c49ee888510661bbc0ef81d7028a182405b800500fe0ddc29b8453082e2fec8a640158ffa00548c586812cbe4c4205cc0150c0e011200ac6730dde1ff498887110c12005472385b50a321f3c07b40158ce6005430080c10c9e181c06a86972622001430496c90172066c21d86ef0062533c0e0824f029e42ac1bd40d5800a1c447c088bf01dd030600280c107763a5430381390336533c01840c18c12505430381d7002a061488f8673226e066c3fe93110bb6001439993571f6601848848697226200c4395872d084e05fc33393dd100e221c3e5820112fe4d5c7d990d502d605b4858906b01aa19a448b8405225d0186401965e802b1824143824d262202dc00a860100c203042b78ed90c0e27e40a2819b030a1ff4184800500620ddc48a8887102216a43868e35066e14dc06540618d22001c9888601016e153c002860703360184ba7803101be4bd443e8885252a20cc06c845306c5037e0cd809f86ee02da030c0150c02181c0cd800501ea001c38780b7049a3b640a2818506ee495a00ac091002e3a12002c005001601840179117013e191c3368015036a3ac4319804501d1027e0028007001600c41f3806102de14c401780df0e8e153c28688611102003c0cd8819013e4f7206fc00b000a001c01880610ca60f9c007819b28b2224c44093dd083a027e0e4803480c30014005800f00c200c49c9898880c3185c0028007001600c4298800f03364e4c56580b6802b00140038531001e066c38886470cda037c098956b002a027c0c686b9005e13ac317979b016e0f94030885c81bf001406f802f0295037e002814b0c8e001433681b5000e14c4007819b0d721bbc317818d07ca037c27580b7130a1134a1f910881bf151c06f409f800a191c33681b5002a1ae40178e6b0c5e151c7a4809f2c210056002813129fa445c00a40cd802219040cd40b5817e028622980b6809711dc0a84045808a0c04178864f009637ca022d3f1033a00c402280b504220334050916b27760b0417d40cda2d609e2022c0b5033a00c4180829f05e2193c3ac8e3b008a399c0668282816b193c178829f060206740188103016a0d520ced3bb033a55bc22d846305f645ac16093f0833b182430b8301053e193c9f8946f2bfe5b4413f4135826a02da06cced501b103ee218805e8003000407d419b8002342a066c001019902a600080a883330004b6f40eb800203aa0cbc0012ab100ae000802a832700046c4418f800206ea099c001026503f600080fc831b0004688418580022eaa0bfc0012dd505e60008d6482c300040b0416f800255920afc0011f5d056e000919282ab0004905414780024c0a0a2c001245504fe0008a228273000448f412b8002571a08ec0012b1103d6000959681e70004ac340ef8002160a06dc00119dd03660008dd481af000465f40cb8002352a062c00114d902fe0008b028163000454340af800231e2056c0011745029e0008bb8814b000461540a380022fba04cc0011879023e0008d588107000468c4081800237aa03cc0011c2d01c60008bdc80db0004626406b80023382032c0011561017e0008b5a80ab000458b404f8002305a024c001171d00ee0008b2e80730004576403580022e02018c0011a290096000801f232500862398006800300d400040158c96084433886328003005401280010c96008414f80ab02b601ac141807900920e2a010c0650042343400a802500021c4c091806500fe0e5402a8065197200940008713002a048c03f806519d24ec40ca89ec804b00d401280651a0e00c401c840d00bd00c601a803100ca311a01cc03500ca2f5a01ac6f7002a) (ReplayFast.packedGroup 6 0x191c4ab80150002051ca66819a80d701140ad8185033618540188001031a169c2e4887d111e01ac07782d880d7221c3fb802500c2008475f8da6800f01840108006805702942aa804e804b01ac17780010116051c7c08025008a033401540b9855a04ea012c0d701163e040698001019a051c035807f010622642b388d50049022e03580d30002033404180cf011602e407980708173003c385819b02b2048c018804b0b5214bc05c8e3481e7003c385819b039a14ec92b40d380d6034c01780f2804b036cacd802481e70df40cd40d380d6033e0008147002a03340678837108e04fc47980da819f00040a38015019a04fc03f8837001e4a3c0cd80b905790336066864500e1001e067800680db0024382829b05c237fc069930700ba06b4a1f950d00b62f7c1a48093012e0d2c889801b0032255ca5784a71052402c010802714fe2a0421a9418800f01b4b038006819f033c09e955b01fd03160bf80c481e3103c98e812f0286042c7b040ef8caa020a075c0a10149022e045819b0c82018c2958001028e066c45380eb11060f941f380311c8e0634a75805e81d7152400081470a56230c94a854b010601fc934806a81d3110c9f0408b80025eea032c53b013a022c249402380462832021c03d00ca03a4021803d00ca003c09f80090436075c814813f0712027c08640e982ee04fa032c0e100ca1dcc9c9935680cb13fc073829b00c90396844811b21e9038e0e4819a81bf04a403640d99cb20292062c03b1cb2031206ac11d00f2154404040c78e160752061c55500de3be205bc3bd016d03061cb80b6815f0ec405b40ab88a202da054c3b5016d027626e80b681230ecc05b408d89a202da043c399016d01be26480b6800f148c003406d8a4e001a031c545000d01862a18006809b1504003404b8e2a001a021c2c9008900de3918384806b14e4a4340338c1a031a017c00103a5009629a80f080471704502401f801e00040418601032e05546bd8192802f000402640158a7e0192000c01f00020c8c00a868906ae4a74a9380172cbd00560128333003e008c00083232a32005430691091861008e00f861300460c141594015800a01fc012802f003e184c05b86e90c1a005427f84e3006a14dc019403597ae2d540e28520806700cc2f9901e806750dc883901e802b007c30980b70c1a008c00a87110c9e0c1479a93372bf614ac66d8cdd0f82001a017c01f000a009403f86e91d8a13fa00fc001005e007c00a818d028a00cc0cd86a500e20664a9f4033800200bc00f8015031a00140cd85a7030a0b1ca66402f804605040028011266e02a40cd815f005e00d466c402f80460504054815f0022066c00a8ad70319009601280d7004606fc0004025804a00bc14e8000805f008c01293370e22184c05b802f06ee32c479a852b002a00cc93c8cb2806721244418637197500be0118025266e32c430686e9000a351c03189fe804b18340008d771972001403f8005002a008c306861300020c8c6bb8025005e191c336942907ca282c05b402f997201fc207858b1ea6221c3fb88851096075c05b82b70d563bb46b48cb10a9632cc1cc84bb09bd009600a8cba804700040178015003e00940118d770c29008e01187110066055c0178306806701b4017801f0de2005400287110e8e30c403080371a1200cc60a804b0086395c2f740378e22001400a86f1005e007c03680250e8e4d1ca3380611862153c18480370e1a02dc88e82291a8e1c3427f911d022900de3868711000a0054378802f003e01b43a3934728ce01846188309006e533a030cf812f02012c0214037a63a103c80b8a80804b01b4309802f003e066c0c28015031a00947a988870fee0182011c06d005e007c29580370c2600c4011819a80c30af427f80e700c900de395802f06461bc40028037268e519c3a3832500de21ac043809100c202ec34b4087800a0a946a8406f800a15d4930809d030d00de01786f100da00dc00a801f0c2a1c140ef81d7000a1a2434584f5029a126c72880270aee3e9201bc6f1002a280c017801f00de1a2405b81d7035a394402e805b260e05f40498019150204dc01b406f8a561cac036802f003e0c8c3788005268e519c3a383090a9e01bc2a18e0724c2563a037c0b70e6a021c0378032810f03e488e9029204501be386863b083e32c466c90172c2e2652036c02f06461bc4323866d011a43cca1483070206145c0a5402f80da00040438e950cda193c002806f005e49b2037c06d00020234191808721e63ac40c4866d1d2a193c00a800524c215d471884450fbe02ac0c6813305fe43e403790f0815701b404390f300020c8c3278e951d62062400292611c62184cbcc406d80da021e378800080db00040088015000a021c386806d031a066c31d80ab01de02bc16d976b02c20df401ac431006902be1b6976a81570014008806d0336021c07994cf038200540c68323015e0db405586890d2a0d6c3a4843928bd02be079863b0e1a5daa055cf2b15a601b471f81d880db021c27f8613016e001400a801115a6280c03f84e3015602bc88e806d1a0d02be2d48613016e138c1df40ab954a2d3c0928ce8810f2b4c0088015000a00c430980b71a12280c4858087015638346e984d100db0e6403640ab8062138c055806d073233b2055cbaf024a2c3a043c0311486))) (q (ReplayFast.packedGroup 6 0x23ac05483ab239100e600a800d006a005401d8067008201540098011028601dc0b280390595010689980a902ea44b496f912a8073153c2ad8038807700540109387006a010401d808e8083004402780410019013e01f87f103b501069ab81711b91004e00a80410026015c036808e8083004c0208695006901060108013007705d405480bb25ca016476191c88027004c03680568027004400a80750082013c0188e1900ae003435d86b70d7201bc65595251c3e19bc0098053051630dc0918225007601e47a4808925b200d2029c05700ea010470c803100de32ac16687f30f920724102404180ea00c40208053012a005402b806f04cd014e02981f900ab01bc02b405380ea00c4020c00303ce01d40188011002a4e1c02b800d00de32246528055010e1f145e4864f0d2e02142d08073020100360069387006a06b405481752392022c009400d804201d4008801500ae01bc04791a7011a1a2404283a5006a475c2118053015e473c28280410fe24bc40ed90f7238e415c006408f802a1a5401a80bb25ca01648e7801d015e253a046c01500224e1c01a86970c9e157489980a12639022e05491c9088a47442c2807e8113470c05491c68107002c56d4009801203c2003c429000d02061e1800680fb420c003407b9e6a001a03cc009189101de004840e80eb491c003407380121dea038c4f1000d01be376800680db1bac003406b89de001a034c00919610186004832c80bf1c1400340578e0e001a02ac00918b1013e0048d52809b13b40034049801232e2023c00919750116003804b0c1a2b6460280631e69010e0058ad8807b001c30980bc807700241944039809a166a01ac4ff21ea00d48f1811f024242245619048806b0f8c983805b00ba412400c809302260392019c0a1255500c6003861300222eb44d3800916d619040188b8317220234019807f032a14dc0508bf71ce500ce25b80068063027c320812c804b4e5498380c8803f002417a400b969a0024003803519b200cc65886130016062c00f400b800e18340058a1d144a031c1e1401f800e00d466c86130c1a00cc00f8cdb1eca0024003800b158a32c40128007039200c41e140358012007c658857f0322005403780f909ea3d8c811403398e200240038011003e32c40c580e716be5c8430981c90063023494d82bc803f14fc00f8077000d007e00f8cd9000e002c6cc870b16ea285c0e480e70c82501200fc01f00023662012d5672b75007e2108b748013001c0048705000e007c00480250086484a012c007003e009407c802100120054017d3950d0e017402d90452092025c00e80af074e411a016c02908f100960038015003e002401e84f4803f001c00f93a10011007e003800909de007c391806d000e007c004938b09de4c1c4cb401f800e0024a1f87050695005e07680dd024d004e00386070755003e0038613000e1834983810f272a12942a58d2f002e151c030800118664e1c71f805d0126025c3ea807b27c2004c00f81d718661c3c0078a81011a400c03e811b20d9004e0eb80751f16004a010c607000d004e009899a803f3e4c7cd80911f29005e397872b011100563098006802701f40168069229e142485a40118c1a001a007cae514c210c45734007800e00440174007802e001c0518025196600bc3228001011e003c01980cb002a015c0224007805e003c012801f00c2008402392bf0002005c02b800700620264040807901fa015403780a100e638bc7464007803e011c02b802f000e00d4322804f014a004c03788750c02208c0c68087016d00d63858015004a008403088a7113220c44398013006a00ec05f836d00e6032420c80e107ca037c7a04035802a1c2c38e87ab004a04d4024818f00720db40688034800f015c07586450e16007c0238057002a009444c8873000e03241b68013008e005438e8811114e0c4402b80c5019a501414592a3046a052405a4013809e02c406180a4800f011c00a870b0e3a1fdc00f8057005e193401280e1057a070404d800700260db406680c4800f001c01240578c1e00ba023c025006600ba00fc01f005e00040e9860f001e03540188645009e02c405286df018601bc43a88530c02022c0c640318002191404c401f806200bc29880db0dbe11bc2ad91eb246a194c1f287e3003d00c60008082805f00bc163806a80571904015402f805e00c4023819b004a017c07193dd1102015ca1e8015009622fa017c047004a151c0ac802e80d7015c02f404780e2011c0cd87c500bd015e00081471ee6066a023c01701ad01160508134805f00040a380150336190430e805e802f000402280170086003c0c2802f057a003c0cd80250fe6220c02385ce809300543858135031e49aa01dc0d9017d005e00b8147033603ec03f40178c02005a017c045002e18040a2402b813e5daa00bc04500d6183c00b8015005e03840008147001e063401d802b009e071402b402b810e0dc400a80490132029401580a10b1e21cc43a87ef10a64f6c15c4049802a00ec32280151cd900ee01d80a7009202b40bf8645026903360e280ea805f00bc0358025019a0f2416a806a819b01ac00795948117021cbce402f805e009403585d70192183c96e96f501d24f844028e98805f01ac01780150256007a035c18d00d601140c2819b0b4e009402281450e26) (q (ReplayFast.packedGroup 5 0x5e0028d068007000c6034013800636c2007c00316f900360018dbc8017000c00580050042020cb8f8a8b07420822005c00500160084583400b800a002c0108a488017000c0218019000f00840238005801a00140088048800b000c0058013001a0004008800f00363e0400e800719b6382c26c8004800f000c11086dd000e005c66c8195007a0ba40224017802e000c7c080dd10e601fc08c8008803b000c00d800f00220004005800d15fa010c5868edf15cd006e008800b002600345558123002a00da007c0110002002c009800d133a2934007816914962254004400f802a000c51f8f81143a3ec40048553004600ca005c00300220504005800d001e005c00a81631455003e27f80030282003c0054019802e003a009c00d002600445aa40138022004c27f80ed0026007415e87f5109600540324013801a000c0088cda801b003400f801b0006003400c86410026007c385861d004b14c4004401f801a000c5a6401b800601a43e28bce80270034001800119c5003600681c90abd00364d380ed002e003438d8015005242a4442884b00261aac2474017802a0272006c9a7000200c4006801501da001c36e85a7005202749d788491086220c44692250b96178c2f281cf018245ec05c873a802700a4247801322f500260258008801f14f40c5801680070054001800e800f001c3298647003500760e29436803700549c397990d2d00660058aa2800f000c32a8007002a0064007c00f09bd006600a80110e1600645258ad7144100660088d0919be169c01480ed04c9001e385801500222ea456b802b16fe14dc0038ba080271c6c24284830b6e0ae2006c2bf0019000e02f8002801b007c001c00100420054001805d00b60254049801b003207d4089806105cd000e08b80028013018c03d40038042000a002c195002d000e0018005002200040068687006a37fc9849271003600740fb801526ee0254049809725e20d9c1d3802f028644b4057912a800b00446ff803f03ae323c182850280070014006802700d60084a1d9357260e5e6402e93092a1a016c3438025234a02540498097003200d4b978435000200440fc900b02e64bc400196ff0026014405590e3283209ac0fe800904420c6a017c003001a004c1628e2d082601f2013c015000a13d40064005804200340268005005e15f41d08071004e000c0f38152804f4d5c90c89130c32009c1279050805f0034026800501f201c40174013a38202bc8e14005801a01c4002868726ae4c2498392ef02ba04247eb400da70e00840088035002a003401d8067008200e402a801300ea050c03b830f22fe0e8c1c491c1239e) (ReplayFast.packedGroup 2 0x1500220084003800500120004006870b0026002c00781c90f8a000c012909a80130004002801700520024529845d0e16006404082c70165006629d81808013005c014800b01da0064004800527ee2f6200cc0ed002e0014297802d16ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39297 : (runProg 6 (evenMask 217) (s39297,get4 s39297 0) p39297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s39297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,Z7035,(R u1 Z3 1)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z4834 u76 76),Z7822,(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u38 Z1925 38),(R Z5268 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z5833,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R Z298 u102 102),Z3778,(R Z7248 u28 28),(R Z298 u102 102)⟩,⟨(R u71 Z1174 71),Z4931,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2140,(R Z5475 u107 107),Z2140,Z2140⟩,⟨Z2869,Z6220,Z2869,Z2869⟩⟩,⟨⟨Z493,Z4093,(R Z7470 u80 80),Z493⟩,⟨(R u126 Z1541 126),Z5038,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2297,(R (R Z5568 u29 29) u93 93),Z2297,Z2297⟩,⟨(R u116 Z3105 116),Z6472,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z745 71),Z4659,Z7627,(R u71 Z745 71)⟩,⟨Z1746,(R Z5155 u84 84),Z1746,Z1746⟩,⟨Z2455,Z5697,Z2455,Z2455⟩,⟨Z3412,(R Z6907 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3653,(R Z7077 u80 80),(R u65 Z29 65)⟩,⟨Z1076,(R Z4864 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5288,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z5868,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z3824,Z7287,(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),(R (R Z4967 u29 29) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,Z5495,Z2183,Z2183⟩,⟨(R u57 Z2942 57),(R Z6294 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z559,(R (R Z4313 u29 29) u93 93),Z7515,Z559⟩,⟨Z1589,(R Z5063 u84 84),Z1589,Z1589⟩,⟨Z2342,Z5594,Z2342,Z2342⟩,⟨(R u126 Z3198 126),(R Z6542 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4747 u76 76),(R Z7690 u28 28),(R u1 Z814 1)⟩,⟨Z1790,(R Z5174 u84 84),Z1790,Z1790⟩,⟨(R (R Z2505 u80 80) u128 128),Z5764,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3447,(R Z6932 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3696,Z7122,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R Z4884 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R (R Z5419 u29 29) u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6076,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨Z387,Z3868,(R Z7356 u28 28),Z387⟩,⟨Z1352,Z4989,Z1352,Z1352⟩,⟨Z2243,(R (R Z5520 u29 29) u93 93),Z2243,Z2243⟩,⟨(R u121 Z2959 121),(R Z6334 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z652,(R (R Z4405 u29 29) u93 93),Z7543,Z652⟩,⟨Z1637,(R Z5097 u84 84),Z1637,Z1637⟩,⟨(R u126 Z2377 126),Z5627,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3255,Z6632,Z3255,Z3255⟩⟩,⟨⟨Z864,(R (R Z4775 u76 76) u107 107),(R Z7733 u28 28),Z864⟩,⟨Z1845,(R Z5213 u107 107),Z1845,Z1845⟩,⟨Z2560,Z5785,Z2560,Z2560⟩,⟨Z3506,(R Z6972 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3737,(R Z7178 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4912 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,Z5447,Z2074,Z2074⟩,⟨(R Z2847 u56 56),Z6155,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨Z440,(R (R (R Z3995 u29 29) u76 76) u93 93),(R Z7428 u80 80),Z440⟩,⟨Z1384,Z5020,Z1384,Z1384⟩,⟨Z2259,(R (R Z5549 u29 29) u93 93),Z2259,Z2259⟩,⟨(R u57 Z3031 57),(R Z6410 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4589 u107 107),(R Z7591 u28 28),(R Z701 u80 80)⟩,⟨(R u65 Z1695 65),(R (R Z5118 u84 84) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2425,Z5667,Z2425,Z2425⟩,⟨Z3327,Z6887,Z3327,Z3327⟩⟩,⟨⟨Z917,(R (R (R Z4813 u29 29) u76 76) u93 93),(R Z7756 u28 28),Z917⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5235,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨Z2632,(R Z5807 u107 107),Z2632,Z2632⟩,⟨Z3533,Z7002,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7054,(R u1 Z12 1)⟩,⟨(R Z1044 u29 29),(R Z4841 u76 76),Z7833,(R Z1044 u29 29)⟩,⟨(R u38 Z1930 38),Z5273,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z5841,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),Z3784,(R Z7252 u28 28),(R u7 Z306 7)⟩,⟨Z1184,Z4936,Z1184,Z1184⟩,⟨Z2151,(R Z5480 u107 107),Z2151,Z2151⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6240,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z514,(R (R (R Z4135 u29 29) u84 84) u93 93),(R Z7476 u80 80),Z514⟩,⟨Z1553,Z5043,Z1553,Z1553⟩,⟨Z2310,(R (R Z5573 u29 29) u93 93),Z2310,Z2310⟩,⟨Z3124,Z6492,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z751 71),Z4715,(R Z7645 u28 28),(R u71 Z751 71)⟩,⟨(R Z1759 u102 102),(R (R Z5159 u84 84) u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2463,Z5704,Z2463,Z2463⟩,⟨Z3422,Z6916,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,Z7088,(R u65 Z33 65)⟩,⟨Z1086,(R (R Z4869 u76 76) u107 107),Z1086,Z1086⟩,⟨(R u7 Z1990 7),Z5294,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2758,Z6032,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),Z3835,(R Z7300 u80 80),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z4972 u29 29) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2188,Z5501,Z2188,Z2188⟩,⟨(R u57 Z2946 57),(R Z6304 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R (R Z4371 u29 29) u93 93),(R Z7522 u28 28),Z599⟩,⟨(R Z1601 u93 93),(R Z5067 u84 84),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2347,Z5609,Z2347,Z2347⟩,⟨(R u126 Z3206 126),(R Z6555 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4755 u76 76) u84 84),(R Z7694 u28 28),(R u1 Z827 1)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5179 u84 84),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u57 Z2512 57),Z5769,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,(R Z6939 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R Z7132 u28 28),(R u65 Z69 65)⟩,⟨Z1115,(R Z4889 u76 76),Z1115,Z1115⟩,⟨(R u71 Z2023 71),(R (R Z5426 u29 29) u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2803 126),Z6104,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,Z7379,(R u1 Z398 1)⟩,⟨Z1360,Z4995,Z1360,Z1360⟩,⟨Z2247,(R (R Z5525 u29 29) u93 93),Z2247,Z2247⟩,⟨(R u121 Z2963 121),(R Z6348 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z663,(R (R Z4419 u29 29) u93 93),Z7557,Z663⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z5102 u29 29) u84 84) u93 93),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u126 Z2390 126),Z5634,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3259 u128 128),Z6656,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u26 Z879 26),(R Z4779 u76 76),(R Z7741 u28 28),(R u26 Z879 26)⟩,⟨Z1849,Z5221,Z1849,Z1849⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z5791 u107 107),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3512,Z6978,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3753,(R Z7196 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4916 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5452,Z2083,Z2083⟩,⟨Z2851,(R Z6174 u80 80),Z2851,Z2851⟩⟩,⟨⟨Z453,(R Z4012 u76 76),(R Z7439 u80 80),Z453⟩,⟨Z1389,(R Z5024 u107 107),Z1389,Z1389⟩,⟨Z2264,(R (R (R Z5553 u29 29) u93 93) u107 107),Z2264,Z2264⟩,⟨(R u121 Z3045 121),Z6424,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z705,(R Z4600 u107 107),(R Z7596 u28 28),Z705⟩,⟨(R u65 Z1703 65),(R Z5125 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2431,(R Z5673 u107 107),Z2431,Z2431⟩,⟨Z3341,(R Z6891 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z932,(R (R (R Z4818 u29 29) u76 76) u93 93),(R Z7767 u28 28),Z932⟩,⟨Z1885,Z5241,Z1885,Z1885⟩,⟨(R u116 Z2640 116),(R Z5813 u107 107),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3547,Z7010,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,Z7062,(R u1 Z16 1)⟩,⟨Z1053,(R Z4845 u76 76),Z1053,Z1053⟩,⟨(R u38 Z1936 38),(R Z5278 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 Z2706 116),Z5846,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3803,Z7259,(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R Z4957 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2161 u58 58),Z5484,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6256 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4215,(R Z7491 u28 28),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1574 u29 29),Z5050,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2319,(R (R Z5579 u29 29) u93 93),Z2319,Z2319⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6511,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z774,(R (R (R Z4737 u29 29) u76 76) u93 93),Z7667,Z774⟩,⟨(R Z1763 u102 102),(R (R Z5164 u84 84) u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2477 u64 64),(R Z5755 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3428,Z6923,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R Z7097 u28 28),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R (R Z4874 u76 76) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),Z5299,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2767,(R Z6044 u80 80),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z343 7),Z3858,(R Z7310 u28 28),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R (R Z4977 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,(R (R Z5511 u29 29) u93 93),Z2204,Z2204⟩,⟨(R u121 Z2950 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4387 u29 29) u93 93) u107 107),(R Z7526 u28 28),(R Z625 u29 29)⟩,⟨(R Z1605 u93 93),(R Z5072 u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z5617 u107 107),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6572,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4761 u76 76) u84 84),Z7712,(R u65 Z843 65)⟩,⟨Z1819,(R Z5185 u84 84),Z1819,Z1819⟩,⟨(R u121 Z2541 121),Z5774,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3471,Z6947,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3718,Z7147,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,(R Z4896 u76 76),Z1124,Z1124⟩,⟨Z2035,Z5431,Z2035,Z2035⟩,⟨(R u126 Z2816 126),Z6116,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),Z3880,Z7387,(R u65 Z421 65)⟩,⟨Z1368,Z5001,Z1368,Z1368⟩,⟨Z2251,(R (R Z5530 u29 29) u93 93),Z2251,Z2251⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6368,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z678 u30 30),Z4483,Z7563,(R Z678 u30 30)⟩,⟨(R u1 Z1666 1),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z5645,Z2402,Z2402⟩,⟨Z3318,Z6678,Z3318,Z3318⟩⟩,⟨⟨Z897,(R (R (R Z4799 u29 29) u76 76) u93 93),(R Z7745 u28 28),Z897⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2589 116),(R Z5796 u107 107),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3521,Z6986,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z247,Z3758,Z7221,Z247⟩,⟨(R u71 Z1158 71),Z4922,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),Z5466,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u120 Z2855 120),Z6188,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z462,(R Z4027 u76 76),(R (R Z7446 u28 28) u80 80),Z462⟩,⟨Z1393,Z5029,Z1393,Z1393⟩,⟨Z2285,(R (R Z5559 u29 29) u93 93),Z2285,Z2285⟩,⟨(R u121 Z3057 121),Z6436,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4623,Z7608,(R u7 Z714 7)⟩,⟨(R u38 Z1717 38),(R Z5136 u84 84),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2443,(R Z5678 u107 107),Z2443,Z2443⟩,⟨Z3376,Z6895,Z3376,Z3376⟩⟩,⟨⟨Z943,(R (R (R Z4822 u29 29) u76 76) u93 93),Z7782,Z943⟩,⟨Z1909,Z5248,Z1909,Z1909⟩,⟨(R u116 Z2645 116),Z5821,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3566,Z7019,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R (R Z7072 u28 28) u80 80),(R u65 Z21 65)⟩,⟨Z1072,(R Z4860 u76 76),Z1072,Z1072⟩,⟨(R u38 Z1948 38),(R Z5284 u107 107),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2722,Z5856,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z324 71),Z3818,Z7277,(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),Z4961,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2171,Z5489,Z2171,Z2171⟩,⟨(R u57 Z2938 57),Z6272,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4232,Z7507,(R (R Z545 u67 67) u107 107)⟩,⟨Z1584,(R Z5058 u84 84),Z1584,Z1584⟩,⟨Z2332,(R (R Z5586 u29 29) u93 93),Z2332,Z2332⟩,⟨(R u62 Z3182 62),Z6524,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z780,(R Z4743 u76 76),Z7677,Z780⟩,⟨Z1773,(R Z5168 u84 84),Z1773,Z1773⟩,⟨Z2485,(R Z5760 u107 107),Z2485,Z2485⟩,⟨Z3441,Z6927,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,Z7103,(R u1 Z45 1)⟩,⟨Z1104,(R Z4878 u76 76),Z1104,Z1104⟩,⟨(R u71 Z2010 71),Z5308,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2772,Z6056,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z364 71),Z3862,Z7326,(R u71 Z364 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z4983,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2212,(R (R Z5515 u29 29) u93 93),Z2212,Z2212⟩,⟨(R u121 Z2955 121),(R Z6326 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z647,(R (R Z4395 u29 29) u93 93),Z7533,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5093 u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2364 62),(R Z5623 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3232 u64 64),Z6592,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4770 u29 29) u76 76) u93 93),Z7719,(R u65 Z851 65)⟩,⟨(R Z1839 u52 52),(R Z5192 u84 84),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2548 121),Z5779,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3500,Z6956,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3725,Z7160,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1128,(R Z4906 u84 84),Z1128,Z1128⟩,⟨Z2061,Z5442,Z2061,Z2061⟩,⟨Z2838,(R Z6132 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),Z3884,(R Z7407 u80 80),(R u65 Z428 65)⟩,⟨Z1375,Z5015,Z1375,Z1375⟩,⟨Z2255,(R (R Z5544 u29 29) u93 93),Z2255,Z2255⟩,⟨(R u57 Z3021 57),Z6392,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z687,(R Z4555 u107 107),Z7582,Z687⟩,⟨(R u1 Z1678 1),(R (R (R Z5111 u29 29) u84 84) u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2412,Z5652,Z2412,Z2412⟩,⟨Z3322,Z6708,Z3322,Z3322⟩⟩,⟨⟨(R Z913 u84 84),(R Z4805 u76 76),(R Z7751 u28 28),(R Z913 u84 84)⟩,⟨(R u68 Z1859 68),(R (R Z5230 u29 29) u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2611,(R Z5802 u107 107),Z2611,Z2611⟩,⟨Z3527,(R Z6994 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z290,Z3763,Z7242,Z290⟩,⟨(R u71 Z1167 71),Z4927,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z5471,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2862,Z6200,Z2862,Z2862⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4051 u84 84),(R (R Z7452 u28 28) u80 80),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5034,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5564 u29 29) u93 93),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6456 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4633,Z7618,(R u7 Z722 7)⟩,⟨Z1726,(R Z5150 u84 84),Z1726,Z1726⟩,⟨Z2451,Z5691,Z2451,Z2451⟩,⟨Z3385,Z6900,Z3385,Z3385⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z4829 u76 76) u107 107),Z7799,(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1920 u102 102),Z5252,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2651,Z5827,Z2651,Z2651⟩,⟨Z3572,Z7024,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,Z7039,(R u1 Z5 1)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z4836 u76 76),Z7823,(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u38 Z1927 38),Z5269,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z2694 116),Z5834,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3780,(R Z7249 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),Z4932,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2141,(R Z5476 u107 107),Z2141,Z2141⟩,⟨Z2877,Z6224,Z2877,Z2877⟩⟩,⟨⟨Z497,Z4105,(R Z7473 u80 80),Z497⟩,⟨(R u126 Z1542 126),Z5040,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2299,(R (R Z5570 u29 29) u93 93),Z2299,Z2299⟩,⟨(R u116 Z3106 116),Z6476,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z746 71),Z4671,(R Z7633 u28 28),(R u71 Z746 71)⟩,⟨Z1752,(R Z5156 u84 84),Z1752,Z1752⟩,⟨Z2458,Z5700,Z2458,Z2458⟩,⟨Z3413,Z6908,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R Z7078 u80 80),(R u65 Z30 65)⟩,⟨Z1077,(R Z4866 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5290,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2740,Z5871,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z332 71),Z3825,(R Z7293 u80 80),(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),(R (R Z4969 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2185,Z5497,Z2185,Z2185⟩,⟨(R u57 Z2943 57),(R Z6296 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4315 u29 29) u93 93),Z7516,(R Z569 u28 28)⟩,⟨Z1597,(R (R Z5064 u84 84) u107 107),Z1597,Z1597⟩,⟨Z2344,Z5596,Z2344,Z2344⟩,⟨(R u126 Z3199 126),(R Z6543 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4749 u76 76),(R Z7691 u28 28),(R u1 Z817 1)⟩,⟨Z1791,(R Z5176 u84 84),Z1791,Z1791⟩,⟨(R (R Z2506 u80 80) u128 128),Z5766,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3449,(R Z6935 u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,Z7124,(R u65 Z66 65)⟩,⟨Z1110,(R Z4885 u76 76),Z1110,Z1110⟩,⟨(R u71 Z2019 71),(R (R Z5423 u29 29) u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2790 62),Z6080,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3873,(R Z7359 u28 28),(R u1 Z389 1)⟩,⟨Z1353,Z4990,Z1353,Z1353⟩,⟨Z2244,(R (R Z5522 u29 29) u93 93),Z2244,Z2244⟩,⟨(R u121 Z2960 121),(R Z6338 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z653,(R (R Z4407 u29 29) u93 93),Z7547,Z653⟩,⟨(R Z1654 u128 128),(R Z5098 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2380 126),Z5630,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3256,Z6636,Z3256,Z3256⟩⟩,⟨⟨(R u26 Z873 26),(R Z4776 u76 76),(R Z7734 u28 28),(R u26 Z873 26)⟩,⟨Z1846,Z5214,Z1846,Z1846⟩,⟨Z2570,Z5788,Z2570,Z2570⟩,⟨Z3508,Z6973,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3738,Z7182,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4913 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2075 120),Z5448,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z2848 u56 56),Z6160,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4003 u76 76),(R (R Z7434 u28 28) u80 80),(R u26 Z443 26)⟩,⟨Z1385,(R Z5021 u107 107),Z1385,Z1385⟩,⟨Z2260,(R (R Z5550 u29 29) u93 93),Z2260,Z2260⟩,⟨(R u57 Z3032 57),(R Z6411 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4591 u107 107),(R Z7592 u28 28),(R Z702 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5119 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2427,Z5668,Z2427,Z2427⟩,⟨Z3333,Z6888,Z3333,Z3333⟩⟩,⟨⟨Z921,(R (R (R Z4814 u29 29) u76 76) u93 93),(R Z7759 u28 28),Z921⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5238 u107 107),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R Z2634 u52 52),(R Z5809 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3534,Z7003,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R Z7058 u28 28),(R u1 Z13 1)⟩,⟨Z1046,(R Z4842 u76 76),Z7837,Z1046⟩,⟨(R u38 Z1931 38),Z5275,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u116 Z2700 116),Z5842,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3786,(R Z7253 u28 28),(R u7 Z309 7)⟩,⟨Z1193,(R (R Z4952 u29 29) u93 93),Z1193,Z1193⟩,⟨(R Z2157 u58 58),Z5481,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6244,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z515,(R Z4143 u84 84),(R Z7479 u80 80),Z515⟩,⟨Z1558,Z5045,Z1558,Z1558⟩,⟨Z2313,(R (R Z5575 u29 29) u93 93),Z2313,Z2313⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6496 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z770,(R (R Z4733 u76 76) u84 84),(R Z7646 u28 28),Z770⟩,⟨(R Z1760 u102 102),(R (R Z5160 u84 84) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2467,Z5707,Z2467,Z2467⟩,⟨Z3424,Z6918,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3666,Z7089,(R (R u65 Z34 65) u67 67)⟩,⟨Z1088,(R (R Z4870 u76 76) u107 107),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5296,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2761,Z6036,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),Z3837,(R Z7301 u80 80),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z4973 u29 29) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2194,Z5502,Z2194,Z2194⟩,⟨(R u57 Z2947 57),(R Z6308 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4375 u29 29) u93 93),(R Z7523 u28 28),(R Z620 u29 29)⟩,⟨(R Z1602 u93 93),(R Z5068 u84 84),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2348,Z5611,Z2348,Z2348⟩,⟨(R u126 Z3207 126),(R Z6556 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4756 u76 76) u84 84),Z7699,(R u1 Z828 1)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5181 u84 84),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u57 Z2518 57),Z5770,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3458,(R Z6940 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R Z7133 u28 28),(R u65 Z70 65)⟩,⟨Z1119,(R Z4890 u76 76),Z1119,Z1119⟩,⟨Z2024,(R (R Z5427 u29 29) u93 93),Z2024,Z2024⟩,⟨(R u126 Z2807 126),Z6108,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z402 1),Z3877,Z7382,(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),Z4996,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,(R (R Z5526 u29 29) u93 93),Z2248,Z2248⟩,⟨(R u121 Z2964 121),Z6356,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z675 u30 30),Z4465,Z7558,(R Z675 u30 30)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R Z5103 u29 29) u84 84) u93 93),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u126 Z2393 126),Z5636,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R Z3260 u128 128),Z6664,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u26 Z881 26),(R Z4780 u76 76),(R Z7742 u28 28),(R u26 Z881 26)⟩,⟨(R u68 Z1851 68),(R (R Z5222 u29 29) u93 93),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5792 u107 107),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3515,Z6979,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3754,(R Z7205 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4917 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z5453,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2852 120),(R Z6176 u80 80),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4016 u76 76) u107 107),(R Z7440 u80 80),(R u26 Z454 26)⟩,⟨Z1390,(R Z5025 u107 107),Z1390,Z1390⟩,⟨Z2279,(R (R (R Z5554 u29 29) u93 93) u107 107),Z2279,Z2279⟩,⟨(R u121 Z3046 121),Z6428,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4607 u107 107),Z7599,(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5126 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2435,(R Z5674 u107 107),Z2435,Z2435⟩,⟨Z3372,Z6892,Z3372,Z3372⟩⟩,⟨⟨Z938,(R (R (R Z4819 u29 29) u76 76) u93 93),Z7770,Z938⟩,⟨Z1888,Z5242,Z1888,Z1888⟩,⟨(R u116 Z2642 116),(R Z5816 u107 107),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3550,Z7013,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,Z7063,(R u1 Z17 1)⟩,⟨Z1056,(R Z4847 u76 76),Z1056,Z1056⟩,⟨(R u38 Z1937 38),(R Z5279 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z5848,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z3805,Z7266,(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),Z4958,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2162 u58 58),Z5486,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u120 Z2920 120),Z6260,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4224,Z7495,(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1577 u29 29),Z5052,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2320,(R (R Z5580 u29 29) u93 93),Z2320,Z2320⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6512,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z775,(R Z4739 u76 76),Z7673,Z775⟩,⟨(R Z1764 u102 102),(R Z5165 u84 84),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2480 u64 64),(R Z5756 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3430,Z6924,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,Z7099,(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),(R (R Z4875 u76 76) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),Z5301,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2769,Z6047,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z344 7),Z3859,Z7314,(R u7 Z344 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z4978 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2207,(R (R (R Z5512 u29 29) u93 93) u107 107),Z2207,Z2207⟩,⟨(R u121 Z2951 121),(R Z6316 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z629,(R (R Z4391 u29 29) u93 93),(R Z7527 u28 28),Z629⟩,⟨Z1606,(R (R (R Z5088 u29 29) u84 84) u93 93),Z1606,Z1606⟩,⟨(R u62 Z2358 62),(R Z5618 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3211,Z6576,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4762 u76 76) u84 84),Z7714,(R u65 Z845 65)⟩,⟨Z1820,(R Z5186 u84 84),Z1820,Z1820⟩,⟨(R u121 Z2542 121),Z5775,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3472,(R Z6949 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,Z7154,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,(R Z4897 u76 76),Z1125,Z1125⟩,⟨(R u38 Z2041 38),(R Z5434 u107 107),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2825,Z6120,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),Z3881,(R Z7399 u80 80),(R u65 Z422 65)⟩,⟨Z1372,(R Z5012 u107 107),Z1372,Z1372⟩,⟨Z2252,(R (R Z5531 u29 29) u93 93),Z2252,Z2252⟩,⟨Z3018,Z6380,Z3018,Z3018⟩⟩,⟨⟨Z683,Z4499,(R Z7568 u28 28),Z683⟩,⟨(R u1 Z1668 1),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2404,Z5646,Z2404,Z2404⟩,⟨Z3319,Z6680,Z3319,Z3319⟩⟩,⟨⟨Z909,(R Z4801 u76 76),(R Z7748 u28 28),Z909⟩,⟨(R u116 Z1856 116),(R (R Z5227 u29 29) u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2590 116),(R Z5798 u107 107),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3522,Z6988,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z3759,Z7223,(R u38 Z267 38)⟩,⟨(R u71 Z1161 71),(R (R Z4923 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5467,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u120 Z2856 120),Z6192,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z473,(R Z4035 u76 76),(R (R Z7447 u28 28) u80 80),Z473⟩,⟨Z1427,Z5030,Z1427,Z1427⟩,⟨(R Z2289 u107 107),(R (R Z5560 u29 29) u93 93),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u121 Z3059 121),Z6440,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4624,Z7612,(R u7 Z716 7)⟩,⟨(R u38 Z1718 38),(R Z5137 u84 84),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2448 u107 107),(R Z5679 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3378,Z6896,Z3378,Z3378⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z4824 u29 29) u76 76) u93 93),Z7787,(R (R Z964 u67 67) u84 84)⟩,⟨Z1911,(R Z5249 u107 107),Z1911,Z1911⟩,⟨(R u116 Z2646 116),Z5822,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3568,Z7021,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7074 u80 80),(R u65 Z22 65)⟩,⟨(R Z1073 u93 93),(R Z4861 u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u38 Z1949 38),Z5285,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2723,Z5858,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z325 71),Z3820,Z7278,(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),Z4962,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2173,Z5490,Z2173,Z2173⟩,⟨(R u57 Z2939 57),Z6276,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,Z4239,Z7508,Z547⟩,⟨Z1585,(R (R (R Z5059 u29 29) u84 84) u93 93),Z1585,Z1585⟩,⟨Z2334,(R Z5589 u107 107),Z2334,Z2334⟩,⟨(R u62 Z3191 62),Z6532,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z782,(R Z4744 u76 76),Z7682,Z782⟩,⟨Z1782,(R Z5170 u84 84),Z1782,Z1782⟩,⟨(R Z2501 u128 128),Z5761,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3443,Z6928,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3691,(R Z7108 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R Z4879 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z5309,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2777 62),Z6060,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3863,(R Z7333 u28 28),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z4985,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2213,(R (R Z5516 u29 29) u93 93),Z2213,Z2213⟩,⟨(R u121 Z2956 121),(R Z6328 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4397 u29 29) u93 93),Z7539,(R Z649 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5094 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z5624 u107 107),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R Z3233 u64 64),Z6600,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4771 u76 76),Z7723,(R u65 Z853 65)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z5208 u29 29) u93 93),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u121 Z2550 121),Z5781,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3501,(R Z6961 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3727,Z7162,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1129,(R (R (R Z4907 u29 29) u84 84) u93 93),Z1129,Z1129⟩,⟨(R u120 Z2062 120),Z5444,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z2839,Z6136,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z430 65),Z3885,(R Z7408 u80 80),(R u65 Z430 65)⟩,⟨Z1376,Z5016,Z1376,Z1376⟩,⟨Z2256,(R (R Z5545 u29 29) u93 93),Z2256,Z2256⟩,⟨(R u57 Z3022 57),Z6400,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z696,Z4560,(R Z7588 u28 28),Z696⟩,⟨(R u65 Z1689 65),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,(R Z5663 u107 107),Z2413,Z2413⟩,⟨Z3323,Z6884,Z3323,Z3323⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4807 u76 76),(R Z7753 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z5231 u29 29) u93 93),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨Z2613,(R Z5803 u107 107),Z2613,Z2613⟩,⟨Z3528,(R Z6995 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z294,Z3764,Z7243,Z294⟩,⟨(R u71 Z1169 71),(R Z4928 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z5472,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2863,Z6208,Z2863,Z2863⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4067 u29 29) u93 93),(R Z7455 u80 80),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5035,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5565 u29 29) u93 93),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6460,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4635,Z7619,(R u7 Z723 7)⟩,⟨Z1727,(R Z5151 u84 84),Z1727,Z1727⟩,⟨(R Z2452 u107 107),Z5692,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3386,Z6903,Z3386,Z3386⟩⟩,⟨⟨(R Z969 u67 67),(R Z4830 u76 76),Z7802,(R Z969 u67 67)⟩,⟨(R Z1921 u102 102),Z5254,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2656,Z5828,Z2656,Z2656⟩,⟨Z3575,Z7026,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3612,Z7049,(R u1 Z6 1)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z4839 u76 76),Z7826,(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u38 Z1928 38),Z5271,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 Z2695 116),Z5837,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3782,(R Z7250 u28 28),(R u7 Z304 7)⟩,⟨Z1177,Z4933,Z1177,Z1177⟩,⟨Z2143,(R Z5477 u107 107),Z2143,Z2143⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6232,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z500,Z4108,(R Z7474 u80 80),Z500⟩,⟨(R u126 Z1546 126),Z5041,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2304,(R (R Z5571 u29 29) u93 93),Z2304,Z2304⟩,⟨(R u116 Z3117 116),Z6480,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z748 71),Z4679,Z7637,(R u71 Z748 71)⟩,⟨Z1753,(R (R Z5157 u84 84) u107 107),Z1753,Z1753⟩,⟨Z2459,Z5701,Z2459,Z2459⟩,⟨Z3415,Z6911,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7085 u28 28),(R u65 Z31 65)⟩,⟨Z1079,(R Z4867 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z5291,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2744,Z6030,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3830,(R (R Z7297 u28 28) u80 80),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z4970 u29 29) u93 93) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,Z5498,Z2186,Z2186⟩,⟨(R u57 Z2944 57),(R Z6299 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4331,Z7517,(R (R Z570 u4 4) u28 28)⟩,⟨Z1598,(R Z5065 u84 84),Z1598,Z1598⟩,⟨Z2345,Z5597,Z2345,Z2345⟩,⟨(R u126 Z3204 126),(R Z6550 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4751 u76 76) u84 84),(R Z7692 u28 28),(R u1 Z823 1)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5177 u84 84),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2507,Z5767,Z2507,Z2507⟩,⟨Z3451,(R (R Z6936 u28 28) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R Z7129 u28 28),(R u65 Z67 65)⟩,⟨Z1112,(R Z4887 u76 76),Z1112,Z1112⟩,⟨(R u71 Z2021 71),(R (R Z5424 u29 29) u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6092,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z3874,Z7364,(R u1 Z392 1)⟩,⟨Z1358,Z4992,Z1358,Z1358⟩,⟨Z2245,(R (R (R Z5523 u29 29) u93 93) u107 107),Z2245,Z2245⟩,⟨(R u121 Z2961 121),(R Z6340 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z654,(R (R Z4408 u29 29) u93 93),Z7548,Z654⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5100 u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 Z2384 126),Z5631,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3257,Z6644,Z3257,Z3257⟩⟩,⟨⟨(R u26 Z875 26),(R Z4777 u76 76),(R Z7735 u28 28),(R u26 Z875 26)⟩,⟨(R u116 Z1847 116),Z5216,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2579,(R Z5789 u107 107),Z2579,Z2579⟩,⟨Z3509,Z6975,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3739,(R Z7188 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4914 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2076 120),Z5449,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2849 u56 56),Z6168,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4004 u76 76),(R Z7436 u80 80),(R u26 Z446 26)⟩,⟨Z1386,(R Z5022 u107 107),Z1386,Z1386⟩,⟨Z2261,(R (R (R Z5551 u29 29) u93 93) u107 107),Z2261,Z2261⟩,⟨(R u57 Z3033 57),(R Z6412 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z703,(R Z4592 u107 107),(R Z7593 u28 28),Z703⟩,⟨(R u65 Z1700 65),(R Z5121 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,Z5670,Z2429,Z2429⟩,⟨Z3337,Z6889,Z3337,Z3337⟩⟩,⟨⟨Z924,(R (R (R Z4816 u29 29) u76 76) u93 93),(R Z7763 u28 28),Z924⟩,⟨Z1871,Z5239,Z1871,Z1871⟩,⟨(R Z2635 u52 52),(R Z5810 u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3545,Z7006,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7060,(R u1 Z14 1)⟩,⟨(R Z1047 u29 29),(R Z4843 u76 76),Z7839,(R Z1047 u29 29)⟩,⟨(R u38 Z1933 38),Z5276,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z5843,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z3789,(R Z7254 u28 28),(R u7 Z315 7)⟩,⟨Z1196,Z4954,Z1196,Z1196⟩,⟨(R Z2159 u58 58),Z5482,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u120 Z2914 120),Z6248,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z518,(R Z4167 u84 84),(R Z7483 u80 80),Z518⟩,⟨Z1559,Z5046,Z1559,Z1559⟩,⟨Z2316,(R (R Z5576 u29 29) u93 93),Z2316,Z2316⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6500,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z771,(R Z4734 u76 76),Z7654,Z771⟩,⟨(R Z1761 u102 102),(R (R Z5161 u84 84) u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2472,(R Z5753 u107 107),Z2472,Z2472⟩,⟨Z3425,Z6920,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z7090,Z35⟩,⟨Z1089,(R (R Z4871 u76 76) u107 107),Z1089,Z1089⟩,⟨(R u7 Z1993 7),Z5297,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2764,Z6040,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),Z3840,(R Z7302 u80 80),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z4974 u29 29) u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2196,Z5505,Z2196,Z2196⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6310 u28 28) u80 80),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z621,(R (R Z4376 u29 29) u93 93),(R Z7524 u28 28),Z621⟩,⟨(R Z1603 u93 93),(R Z5069 u84 84),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u62 Z2351 62),Z5613,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3208 126),(R Z6560 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4758 u76 76) u84 84),Z7705,(R u1 Z830 1)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5182 u84 84),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u121 Z2535 121),Z5772,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3469,(R Z6941 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7136 u28 28),(R u65 Z71 65)⟩,⟨Z1121,(R Z4893 u76 76),Z1121,Z1121⟩,⟨Z2030,(R (R Z5429 u29 29) u93 93),Z2030,Z2030⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6112 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z3878,Z7383,(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),Z4998,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2249,(R (R Z5527 u29 29) u93 93),Z2249,Z2249⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6362 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z676 u30 30),Z4473,Z7560,(R Z676 u30 30)⟩,⟨Z1659,(R (R (R Z5105 u29 29) u84 84) u93 93),Z1659,Z1659⟩,⟨(R Z2396 u102 102),Z5638,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3261 u128 128),Z6672,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u26 Z882 26),(R Z4782 u76 76),(R Z7743 u28 28),(R u26 Z882 26)⟩,⟨(R u116 Z1852 116),(R (R Z5223 u29 29) u93 93),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2585 u58 58),(R Z5794 u107 107),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3517,Z6981,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3756,Z7211,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4919 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z5464 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2853 120),Z6180,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4017 u76 76),(R (R Z7444 u28 28) u80 80),(R u26 Z456 26)⟩,⟨Z1391,(R Z5027 u107 107),Z1391,Z1391⟩,⟨Z2280,(R (R (R Z5555 u29 29) u93 93) u107 107),Z2280,Z2280⟩,⟨(R u121 Z3048 121),Z6432,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4608 u107 107),Z7605,(R u7 Z710 7)⟩,⟨Z1712,(R Z5128 u84 84),Z1712,Z1712⟩,⟨Z2437,(R Z5675 u107 107),Z2437,Z2437⟩,⟨Z3373,Z6893,Z3373,Z3373⟩⟩,⟨⟨Z940,(R (R (R Z4820 u29 29) u76 76) u93 93),Z7776,Z940⟩,⟨Z1897,Z5243,Z1897,Z1897⟩,⟨(R u116 Z2643 116),Z5817,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3563,Z7016,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7064,(R u1 Z18 1)⟩,⟨Z1062,(R Z4848 u76 76),Z1062,Z1062⟩,⟨(R u38 Z1943 38),(R Z5281 u107 107),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5849,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3806,Z7268,(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),Z4959,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2164,Z5487,Z2164,Z2164⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6264,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4227,(R Z7502 u28 28),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1578,Z5053,Z1578,Z1578⟩,⟨Z2321,(R (R Z5582 u29 29) u93 93),Z2321,Z2321⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6516,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z777,(R Z4741 u76 76),Z7674,Z777⟩,⟨Z1765,(R Z5166 u84 84),Z1765,Z1765⟩,⟨Z2481,(R Z5757 u107 107),Z2481,Z2481⟩,⟨Z3433,Z6925,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,Z7101,(R u1 Z43 1)⟩,⟨(R Z1102 u30 30),(R Z4876 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1998,Z5302,Z1998,Z1998⟩,⟨Z2770,Z6048,Z2770,Z2770⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3860,Z7316,(R u71 (R u68 Z361 68) 71)⟩,⟨(R u26 Z1296 26),Z4979,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2209,(R (R Z5513 u29 29) u93 93),Z2209,Z2209⟩,⟨(R u121 Z2952 121),(R Z6323 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z632,(R (R Z4392 u29 29) u93 93),(R Z7528 u28 28),Z632⟩,⟨Z1614,(R Z5090 u84 84),Z1614,Z1614⟩,⟨(R u62 Z2360 62),(R Z5619 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3229,Z6580,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4764 u76 76) u84 84),Z7717,(R u65 Z847 65)⟩,⟨Z1823,(R Z5188 u84 84),Z1823,Z1823⟩,⟨(R u121 Z2544 121),Z5777,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3475,Z6953,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3722,Z7155,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1126,(R Z4900 u76 76),Z1126,Z1126⟩,⟨(R u38 Z2045 38),Z5435,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2836,Z6124,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),Z3882,(R (R Z7401 u28 28) u80 80),(R u65 Z424 65)⟩,⟨Z1373,Z5013,Z1373,Z1373⟩,⟨Z2253,(R (R (R Z5542 u29 29) u93 93) u107 107),Z2253,Z2253⟩,⟨(R u57 Z3019 57),Z6384,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z684,Z4500,Z7572,Z684⟩,⟨(R u1 Z1672 1),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2407,Z5648,Z2407,Z2407⟩,⟨Z3320,Z6688,Z3320,Z3320⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4803 u76 76),(R Z7749 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1857 68),(R (R Z5228 u29 29) u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2599 116),(R Z5800 u107 107),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3524,(R Z6992 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z268,Z3760,Z7232,Z268⟩,⟨(R u71 Z1163 71),Z4924,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5468,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 Z2859 120),(R Z6195 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z484,(R Z4044 u76 76),(R (R Z7448 u28 28) u80 80),Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5031,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5561 u29 29) u93 93),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3069 u107 107),Z6448,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z719 7),Z4627,Z7614,(R u7 Z719 7)⟩,⟨(R u38 Z1723 38),(R (R Z5148 u84 84) u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2449 u107 107),Z5685,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3382,Z6897,Z3382,Z3382⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4825 u29 29) u76 76) u93 93),Z7791,(R (R Z966 u67 67) u84 84)⟩,⟨Z1914,Z5250,Z1914,Z1914⟩,⟨(R u116 Z2647 116),Z5824,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3569,Z7022,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7075 u80 80),(R u65 Z23 65)⟩,⟨(R Z1074 u93 93),(R Z4862 u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u38 Z1950 38),Z5286,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2731,Z5859,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z326 71),Z3822,Z7279,(R u71 Z326 71)⟩,⟨Z1222,Z4964,Z1222,Z1222⟩,⟨Z2175,Z5492,Z2175,Z2175⟩,⟨(R u57 Z2940 57),Z6284,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z550,Z4240,Z7509,Z550⟩,⟨Z1586,(R Z5060 u84 84),Z1586,Z1586⟩,⟨Z2336,Z5590,Z2336,Z2336⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6536 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z783,(R Z4745 u76 76),Z7684,Z783⟩,⟨Z1787,(R Z5172 u84 84),Z1787,Z1787⟩,⟨(R (R Z2503 u80 80) u128 128),Z5762,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3445,Z6929,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3692,Z7112,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1106,(R Z4882 u76 76),Z1106,Z1106⟩,⟨(R u71 Z2013 71),Z5312,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6062 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3864,Z7337,(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z4986,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2214,(R (R Z5517 u29 29) u93 93),Z2214,Z2214⟩,⟨(R u121 Z2957 121),(R Z6330 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4399 u29 29) u93 93),Z7541,(R Z650 u93 93)⟩,⟨Z1633,(R Z5095 u84 84),Z1633,Z1633⟩,⟨(R u62 Z2367 62),Z5625,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3234 u64 64),Z6603,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4772 u76 76),Z7727,(R u65 Z854 65)⟩,⟨(R (R Z1843 u4 4) u52 52),Z5210,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u121 Z2551 121),Z5782,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3503,Z6965,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3733,Z7163,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z4909 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2064 120),(R Z5445 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2842,Z6138,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z431 65),Z3886,(R (R Z7413 u28 28) u80 80),(R u65 Z431 65)⟩,⟨Z1378,Z5017,Z1378,Z1378⟩,⟨Z2257,(R (R Z5546 u29 29) u93 93),Z2257,Z2257⟩,⟨(R u57 Z3029 57),Z6404,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z699 u80 80),Z4563,(R Z7589 u28 28),(R Z699 u80 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2415,Z5665,Z2415,Z2415⟩,⟨Z3325,Z6885,Z3325,Z3325⟩⟩,⟨⟨(R Z915 u90 90),(R Z4809 u76 76),(R Z7754 u28 28),(R Z915 u90 90)⟩,⟨(R u116 Z1861 116),(R (R Z5233 u29 29) u93 93),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2626,(R Z5805 u107 107),Z2626,Z2626⟩,⟨Z3530,(R Z6996 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),Z3775,Z7244,(R Z295 u102 102)⟩,⟨(R u71 Z1171 71),Z4929,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u107 107),(R Z5473 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2865,Z6212,Z2865,Z2865⟩⟩,⟨⟨(R Z491 u90 90),Z4084,(R Z7457 u80 80),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5036,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2294 u76 76),(R (R Z5566 u29 29) u93 93),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6464,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4647,Z7622,(R u7 Z725 7)⟩,⟨(R u38 Z1729 38),(R Z5152 u84 84),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2453 u107 107),Z5694,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3388,Z6905,Z3388,Z3388⟩⟩,⟨⟨Z971,(R Z4831 u76 76),Z7804,Z971⟩,⟨(R Z1922 u102 102),Z5256,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2658,Z5830,Z2658,Z2658⟩,⟨Z3579,Z7027,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7050,(R u1 Z7 1)⟩,⟨Z1023,(R (R Z4840 u76 76) u107 107),Z7829,Z1023⟩,⟨(R u38 Z1929 38),Z5272,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z5839,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 Z305 7),Z3783,(R Z7251 u28 28),(R u7 Z305 7)⟩,⟨Z1182,Z4935,Z1182,Z1182⟩,⟨Z2149,(R Z5479 u107 107),Z2149,Z2149⟩,⟨(R u120 Z2908 120),(R Z6236 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z503,(R Z4123 u84 84),(R Z7475 u80 80),Z503⟩,⟨(R (R Z1547 u90 90) u93 93),Z5042,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2308,(R (R Z5572 u29 29) u93 93),Z2308,Z2308⟩,⟨(R Z3120 u128 128),Z6484,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4688,Z7639,(R u71 Z749 71)⟩,⟨Z1758,(R (R Z5158 u84 84) u107 107),Z1758,Z1758⟩,⟨Z2461,Z5703,Z2461,Z2461⟩,⟨Z3417,Z6914,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,Z7087,(R u65 Z32 65)⟩,⟨Z1082,(R (R Z4868 u76 76) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5292,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2757,Z6031,Z2757,Z2757⟩⟩,⟨⟨Z334,Z3833,(R Z7299 u80 80),Z334⟩,⟨Z1235,(R (R Z4971 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2187,Z5499,Z2187,Z2187⟩,⟨(R u57 Z2945 57),(R Z6300 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4335 u107 107),Z7518,(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1600 u93 93),(R Z5066 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2346,(R Z5608 u107 107),Z2346,Z2346⟩,⟨(R u126 Z3205 126),(R Z6554 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z4754 u29 29) u76 76) u84 84) u93 93),(R Z7693 u28 28),(R u1 Z825 1)⟩,⟨(R Z1814 u67 67),(R Z5178 u84 84),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u57 Z2509 57),Z5768,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,(R Z6938 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R Z7130 u28 28),(R u65 Z68 65)⟩,⟨Z1113,(R Z4888 u76 76),Z1113,Z1113⟩,⟨(R u71 Z2022 71),(R (R Z5425 u29 29) u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6100,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z3875,Z7377,(R u1 Z396 1)⟩,⟨Z1359,(R Z4993 u107 107),Z1359,Z1359⟩,⟨Z2246,(R (R Z5524 u29 29) u93 93),Z2246,Z2246⟩,⟨(R u121 Z2962 121),(R Z6347 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z657,(R (R Z4415 u29 29) u93 93),Z7553,Z657⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5101 u84 84),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u126 Z2386 126),Z5632,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3258 u128 128),Z6652,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z877,(R Z4778 u76 76),(R Z7737 u28 28),Z877⟩,⟨(R u68 Z1848 68),Z5218,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z5790 u107 107),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3510,Z6976,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3741,(R Z7189 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4915 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u102 102),Z5450,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2850 u56 56),Z6172,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4011 u76 76),(R Z7438 u80 80),(R u26 Z452 26)⟩,⟨Z1388,(R Z5023 u107 107),Z1388,Z1388⟩,⟨Z2262,(R (R (R Z5552 u29 29) u93 93) u107 107),Z2262,Z2262⟩,⟨(R u57 Z3034 57),Z6416,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z704 u80 80),(R Z4595 u107 107),(R Z7594 u28 28),(R Z704 u80 80)⟩,⟨(R u65 Z1701 65),(R Z5123 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2430,Z5671,Z2430,Z2430⟩,⟨Z3339,Z6890,Z3339,Z3339⟩⟩,⟨⟨Z926,(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),(R Z7765 u28 28),Z926⟩,⟨(R u38 Z1879 38),Z5240,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2637 u52 52),(R Z5812 u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3546,Z7009,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,Z7061,(R u1 Z15 1)⟩,⟨(R Z1049 u29 29),(R Z4844 u76 76),Z7845,(R Z1049 u29 29)⟩,⟨(R u38 Z1934 38),(R Z5277 u107 107),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z5845,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z3801,(R Z7256 u28 28),(R u7 Z317 7)⟩,⟨Z1203,Z4956,Z1203,Z1203⟩,⟨(R Z2160 u58 58),Z5483,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6252,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z519,(R (R Z4199 u29 29) u93 93),(R Z7485 u80 80),Z519⟩,⟨Z1560,Z5047,Z1560,Z1560⟩,⟨Z2318,(R (R Z5577 u29 29) u93 93),Z2318,Z2318⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6508,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z773,(R Z4736 u76 76),Z7661,Z773⟩,⟨Z1762,(R (R Z5163 u84 84) u107 107),Z1762,Z1762⟩,⟨(R Z2475 u64 64),(R Z5754 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3427,(R Z6922 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,Z7091,(R u1 Z40 1)⟩,⟨(R Z1097 u30 30),(R (R Z4872 u76 76) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),Z5298,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2766,(R Z6043 u80 80),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z342 7),Z3854,(R Z7303 u80 80),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z4975 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R (R Z5509 u29 29) u93 93),Z2198,Z2198⟩,⟨(R u121 Z2949 121),(R (R Z6311 u28 28) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4383 u29 29) u93 93),(R Z7525 u28 28),(R Z623 u29 29)⟩,⟨Z1604,(R Z5071 u84 84),Z1604,Z1604⟩,⟨(R u62 Z2354 62),Z5615,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3209 126),(R Z6568 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4760 u76 76) u84 84),Z7706,(R u65 Z840 65)⟩,⟨Z1818,(R Z5183 u84 84),Z1818,Z1818⟩,⟨(R u121 Z2538 121),Z5773,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3470,(R Z6942 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,Z7146,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R Z4894 u76 76),Z1123,Z1123⟩,⟨(R u38 Z2032 38),(R (R Z5430 u29 29) u93 93),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6114,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z3879,Z7385,(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),Z5000,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,(R (R Z5528 u29 29) u93 93),Z2250,Z2250⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4480 u107 107),Z7561,(R Z677 u30 30)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z5639,Z2401,Z2401⟩,⟨Z3263,Z6674,Z3263,Z3263⟩⟩,⟨⟨(R u26 Z884 26),(R Z4783 u76 76),(R Z7744 u28 28),(R u26 Z884 26)⟩,⟨(R u68 Z1853 68),(R (R Z5225 u29 29) u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z5795 u107 107),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3519,(R Z6982 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3757,(R Z7217 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z4920 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z5465,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2854 120),Z6184,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4025 u76 76),(R (R Z7445 u28 28) u80 80),(R u26 Z459 26)⟩,⟨Z1392,(R Z5028 u107 107),Z1392,Z1392⟩,⟨Z2282,(R (R (R Z5557 u29 29) u93 93) u107 107),Z2282,Z2282⟩,⟨(R u121 Z3055 121),Z6435,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4619 u107 107),Z7606,(R u7 Z713 7)⟩,⟨Z1714,(R Z5132 u84 84),Z1714,Z1714⟩,⟨Z2441,(R Z5676 u107 107),Z2441,Z2441⟩,⟨Z3375,Z6894,Z3375,Z3375⟩⟩,⟨⟨Z942,(R (R (R Z4821 u29 29) u76 76) u93 93),Z7781,Z942⟩,⟨Z1908,Z5245,Z1908,Z1908⟩,⟨(R u116 Z2644 116),Z5819,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3564,Z7018,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7068 u80 80),(R u65 Z20 65)⟩,⟨(R Z1070 u93 93),(R (R Z4859 u76 76) u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u38 Z1945 38),(R Z5283 u107 107),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2719,Z5852,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z3809,Z7274,(R u71 Z322 71)⟩,⟨Z1210,Z4960,Z1210,Z1210⟩,⟨Z2167,Z5488,Z2167,Z2167⟩,⟨(R (R u120 Z2928 120) u128 128),Z6268,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z4231,Z7506,(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R Z1579 u29 29),Z5056,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2323,(R (R Z5583 u29 29) u93 93),Z2323,Z2323⟩,⟨(R u62 Z3181 62),Z6518,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z779,(R (R Z4742 u76 76) u107 107),Z7675,Z779⟩,⟨Z1768,(R Z5167 u84 84),Z1768,Z1768⟩,⟨Z2482,(R Z5759 u107 107),Z2482,Z2482⟩,⟨Z3437,Z6926,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7102,(R u1 Z44 1)⟩,⟨Z1103,(R Z4877 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z5306,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2771,Z6052,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z363 71),Z3861,(R Z7322 u28 28),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z4981,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,(R (R Z5514 u29 29) u93 93),Z2210,Z2210⟩,⟨(R u121 Z2954 121),(R Z6324 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4393 u29 29) u93 93),(R Z7530 u28 28),(R Z646 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5092 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z5620 u107 107),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3231,Z6584,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4767 u76 76) u84 84),Z7718,(R u65 Z849 65)⟩,⟨Z1829,(R Z5189 u84 84),Z1829,Z1829⟩,⟨(R u121 Z2547 121),Z5778,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3498,Z6955,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3724,Z7158,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1127,(R Z4904 u84 84),Z1127,Z1127⟩,⟨(R Z2055 u56 56),Z5439,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2837,(R Z6130 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z427 65),Z3883,(R Z7405 u80 80),(R u65 Z427 65)⟩,⟨Z1374,Z5014,Z1374,Z1374⟩,⟨Z2254,(R (R Z5543 u29 29) u93 93),Z2254,Z2254⟩,⟨(R u57 Z3020 57),Z6386,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z686,Z4508,(R Z7578 u28 28),Z686⟩,⟨(R u1 Z1674 1),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2408,Z5649,Z2408,Z2408⟩,⟨Z3321,Z6690,Z3321,Z3321⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4804 u76 76) u107 107),(R Z7750 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1858 116),(R (R Z5229 u29 29) u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2602 116),(R Z5801 u107 107),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3525,(R Z6993 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z287,Z3762,Z7240,Z287⟩,⟨(R u71 Z1165 71),Z4925,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z5469,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 Z2860 120),(R Z6196 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4049 u84 84),(R (R Z7449 u28 28) u80 80),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5032,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5562 u29 29) u93 93),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3071,Z6452,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),Z4628,Z7617,(R u7 Z720 7)⟩,⟨(R u38 Z1724 38),(R Z5149 u84 84),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2450 u107 107),Z5687,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3384,Z6898,Z3384,Z3384⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4828 u76 76),Z7798,(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1919 u102 102),Z5251,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2649 116),Z5826,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3570,Z7023,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7076 u80 80),(R u65 Z28 65)⟩,⟨(R Z1075 u93 93),(R Z4863 u76 76),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1977,Z5287,Z1977,Z1977⟩,⟨Z2732,Z5865,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z330 71),Z3823,Z7283,(R u71 Z330 71)⟩,⟨(R u120 Z1223 120),(R (R Z4966 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2177,Z5494,Z2177,Z2177⟩,⟨(R u57 Z2941 57),Z6292,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z553,Z4248,(R Z7512 u28 28),Z553⟩,⟨Z1588,(R Z5061 u84 84),Z1588,Z1588⟩,⟨Z2339,Z5591,Z2339,Z2339⟩,⟨(R u126 Z3197 126),(R Z6538 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z811,(R Z4746 u76 76),(R Z7688 u28 28),Z811⟩,⟨Z1788,(R Z5173 u84 84),Z1788,Z1788⟩,⟨(R (R Z2504 u80 80) u128 128),Z5763,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3446,Z6931,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3694,Z7114,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1107,(R Z4883 u76 76),Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R (R Z5418 u29 29) u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2781 62),Z6068,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z370 71),Z3866,Z7347,(R u71 Z370 71)⟩,⟨Z1341,Z4987,Z1341,Z1341⟩,⟨Z2242,(R (R Z5519 u29 29) u93 93),Z2242,Z2242⟩,⟨(R u121 Z2958 121),(R Z6332 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4403 u29 29) u93 93),Z7542,(R Z651 u93 93)⟩,⟨Z1634,(R Z5096 u84 84),Z1634,Z1634⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5626,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3254,Z6614,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z856 65),(R Z4774 u76 76),Z7729,(R u65 Z856 65)⟩,⟨(R (R Z1844 u4 4) u52 52),Z5212,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2556,Z5784,Z2556,Z2556⟩,⟨Z3505,Z6968,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3735,Z7167,Z194⟩,⟨(R u7 Z1135 7),(R Z4911 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2073 120),Z5446,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2843,Z6154,Z2843,Z2843⟩⟩,⟨⟨Z436,(R (R (R Z3993 u29 29) u76 76) u93 93),(R Z7417 u80 80),Z436⟩,⟨Z1379,Z5019,Z1379,Z1379⟩,⟨Z2258,(R (R Z5547 u29 29) u93 93),Z2258,Z2258⟩,⟨(R u57 Z3030 57),Z6408,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z700 u80 80),Z4575,(R Z7590 u28 28),(R Z700 u80 80)⟩,⟨(R u65 Z1694 65),(R Z5117 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2423,Z5666,Z2423,Z2423⟩,⟨Z3326,(R Z6886 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4811 u76 76),(R Z7755 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R u68 Z1862 68),(R (R Z5234 u29 29) u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2629,(R Z5806 u107 107),Z2629,Z2629⟩,⟨Z3531,(R Z6997 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),Z3776,Z7247,(R Z296 u102 102)⟩,⟨(R u71 Z1172 71),Z4930,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z5474 u107 107),Z2136,Z2136⟩,⟨Z2866,Z6216,Z2866,Z2866⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4087 u107 107),(R Z7462 u80 80),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5037,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R (R Z5567 u29 29) u93 93),Z2295,Z2295⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6468,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4651,Z7623,(R u71 Z742 71)⟩,⟨Z1740,(R Z5153 u84 84),Z1740,Z1740⟩,⟨Z2454,Z5696,Z2454,Z2454⟩,⟨Z3390,Z6906,Z3390,Z3390⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z4832 u76 76),Z7808,(R (R Z992 u28 28) u52 52)⟩,⟨Z1923,Z5257,Z1923,Z1923⟩,⟨Z2665,Z5831,Z2665,Z2665⟩,⟨Z3608,Z7033,Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39297 ok39297)
