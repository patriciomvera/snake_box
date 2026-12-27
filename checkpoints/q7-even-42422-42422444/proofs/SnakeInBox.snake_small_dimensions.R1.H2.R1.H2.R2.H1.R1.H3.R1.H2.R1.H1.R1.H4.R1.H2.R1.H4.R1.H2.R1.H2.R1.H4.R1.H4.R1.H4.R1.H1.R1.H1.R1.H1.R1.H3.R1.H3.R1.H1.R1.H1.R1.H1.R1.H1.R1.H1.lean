import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36367 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9329000538) (lf 90170691190816) (lf 57349)) (node (lf 15100813469) (lf 1035922479409578028) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852101) (lf 1080973869248757832) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712130775) (lf 137999715794980) (lf 16712130775) (lf 16712130775))) (node (node (lf 9740205152082650513412) (lf 1035913683047759900) (lf 118760007204926) (lf 9740205152082650513412)) (node (lf 94569476931722) (lf 1080980466318344244) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553901283135817486237712) (lf 1035953265735155812) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162395) (lf 2056376) (lf 3162395) (lf 3162395))) (node (node (lf 1204243) (lf 94566456066088) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503480342) (lf 123157516861494) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885013) (lf 134702523580428) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 7305586267904576503816) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 131948912394280) (lf 32437539397651) (lf 32437539397651)) (node (lf 4765294659) (lf 126450951569466) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929895) (lf 1103500666028621846) (lf 62129856929895) (lf 62129856929895)) (node (lf 3892740107) (lf 108861046964236) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 1204357) (lf 1116978477548240924) (lf 93469494558756) (lf 1204357)) (node (lf 11476983971) (lf 109955995090996) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1080976069211586636) (lf 1663051) (lf 1663051)) (node (lf 2056413) (lf 134701315129382) (lf 2056413) (lf 2056413))) (node (node (lf 80999653353768227677749252) (lf 1008916278163341340) (lf 118760812511306) (lf 80999653353768227677749252)) (node (lf 95119165653132) (lf 15033253940) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531272257522515988) (lf 1130484879457419272) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3457321) (lf 138001863393348) (lf 3457321) (lf 3457321))) (node (node (lf 10182836931262867980292) (lf 1026920777309929512) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622839) (lf 105559156588602) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451359) (lf 1130485979774369812) (lf 69825364451359) (lf 69825364451359)) (node (lf 3441009) (lf 7969786148149640167432) (lf 3441009) (lf 3441009))) (node (node (lf 18143888236565) (lf 1116987273641361452) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 900825487046672448) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040902862) (lf 1130507970409906202) (lf 16040902862) (lf 16040902862)) (node (lf 864791188308672523) (lf 87970862596116) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 1409359877) (lf 85765799706652) (lf 891803991053746214) (lf 1409359877)) (node (lf 125355869642884) (lf 105559156588596) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 123159664345174) (lf 42336231399437) (lf 42336231399437)) (node (lf 3350935) (lf 138000118448170) (lf 3350935) (lf 3350935))) (node (node (lf 253959) (lf 85769021243420) (lf 253959) (lf 253959)) (node (lf 62126769446957) (lf 131949851967540) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 138001058430984) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309887) (lf 16443326538) (lf 3309887) (lf 3309887))) (node (node (lf 14429642899) (lf 105561572507688) (lf 14429642899) (lf 14429642899)) (node (lf 368669) (lf 963882476215304250) (lf 368669) (lf 368669)) (node (lf 15369789603) (lf 1103489670777962516) (lf 15369789603) (lf 15369789603)) (node (lf 3416479) (lf 909801896888844296) (lf 3416479) (lf 3416479))) (node (node (lf 990879889489035404) (lf 94565114003500) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670170696942895236) (lf 123158187950144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1666396739890462770) (lf 1103475377931894816) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 125351036928011) (lf 693636812295585814) (lf 125351036928011) (lf 125351036928011)))) (node (node (node (lf 13221666949) (lf 7822239228152575868956) (lf 972886383511928902) (lf 13221666949)) (node (lf 1035927981061849222) (lf 109959619084340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 15033417818) (lf 6376005711) (lf 6376005711)) (node (lf 3162383) (lf 16443113520) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 85770363551772) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 8486367065097252634678) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1130534357481406472) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178833) (lf 2056286) (lf 3178833) (lf 3178833))) (node (node (lf 12416458901) (lf 15033122856) (lf 12416458901) (lf 12416458901)) (node (lf 12819284126) (lf 15033122874) (lf 12819284126) (lf 12819284126)) (node (lf 13208400238163494748198) (lf 1103472078725873686) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 1116978478555529244) (lf 6051252709085342334988) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 12819095707) (lf 918828889097732140) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 1008922878185996360) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224480056518695862450) (lf 137999447474208) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 112159514902604) (lf 118757322850326) (lf 112159514902604) (lf 112159514902604))))) (node (node (node (node (lf 548869) (lf 126458870685798) (lf 108862389141536) (lf 548869)) (node (lf 15100813457) (lf 1080958477025542188) (lf 15100813457) (lf 15100813457)) (node (lf 12101460473106039095364) (lf 1008922878454431820) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577650871) (lf 137999715909668) (lf 16577650871) (lf 16577650871))) (node (node (lf 900799099506311300) (lf 85770363158556) (lf 909834882237677636) (lf 900799099506311300)) (node (lf 3288703019) (lf 1026938369496236084) (lf 3288703019) (lf 3288703019)) (node (lf 5839167571) (lf 125352782151780) (lf 5839167571) (lf 5839167571)) (node (lf 3293467) (lf 1130514569895690302) (lf 3293467) (lf 3293467))) (node (node (lf 10134659219) (lf 109955995041832) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1117015865104990262) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1103490769752735756) (lf 16711885001) (lf 16711885001)) (node (lf 3457381) (lf 7305604282303086018568) (lf 3457381) (lf 3457381))) (node (node (lf 50031738707987) (lf 94561892728876) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 131948912394298) (lf 13624713411) (lf 13624713411)) (node (lf 62129856897103) (lf 16845553686) (lf 62129856897103) (lf 62129856897103)) (node (lf 109960223064116) (lf 9396011020) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 1204359) (lf 774704901707366428) (lf 882806693040783396) (lf 1204359)) (node (lf 15235113123) (lf 6040272948) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1026943874570682452) (lf 58829979607107) (lf 58829979607107)) (node (lf 1720444884563640414) (lf 134701315244070) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 95118293082253) (lf 900805695837372444) (lf 14496284760) (lf 95118293082253)) (node (lf 4228259887) (lf 125351439925300) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 1130488177992351752) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260715) (lf 134703462613062) (lf 3260715) (lf 3260715))) (node (node (lf 117108525670547) (lf 15032860712) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341787) (lf 105560230330426) (lf 4228341787) (lf 4228341787)) (node (lf 123709890961569) (lf 1130491477332590612) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391859) (lf 101164197216264) (lf 3391859) (lf 3391859))) (node (node (lf 18143888187405) (lf 7896026213243641315372) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 8412634137495366893632) (lf 125907571876035) (lf 125907571876035)) (node (lf 202317723713584) (lf 1130514567479771162) (lf 202317723713584) (lf 202317723713584)) (node (lf 123157517230134) (lf 104463537258516) (lf 123157517230134) (lf 123157517230134)))) (node (node (node (lf 2483134469) (lf 954848888547082268) (lf 7969786166841337839658) (lf 2483134469)) (node (lf 56628540153895) (lf 105560230330420) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920055308) (lf 1117010363385856086) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3178761) (lf 16443064362) (lf 3178761) (lf 3178761))) (node (node (lf 81605370723245044590002182) (lf 1026943870812586012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 918834384642457654) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 1130511267736879112) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227975) (lf 138003205521488) (lf 3227975) (lf 3227975))) (node (node (lf 7896026205551422750854) (lf 1117002666804314152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956087) (lf 112157300195386) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542276) (lf 1103492969312894996) (lf 195719848542276) (lf 195719848542276)) (node (lf 3441023) (lf 118756383326216) (lf 3441023) (lf 3441023))) (node (node (lf 4228128799) (lf 7822284272944942678060) (lf 4228128799) (lf 4228128799)) (node (lf 47833655337027) (lf 1026943873228505152) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007251) (lf 138001058627616) (lf 2007251) (lf 2007251)) (node (lf 9329000506) (lf 96767089967126) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 188423) (lf 8486322014807327686684) (lf 118759604551760) (lf 188423)) (node (lf 26940786647049) (lf 123158993141812) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 126452293746778) (lf 7449731147) (lf 7449731147)) (node (lf 3293455) (lf 138001461477438) (lf 3293455) (lf 3293455))) (node (node (lf 2214731785) (lf 94561892663336) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 900819988146356278) (lf 12282388643) (lf 12282388643)) (node (lf 119311441764553) (lf 1130485979237498892) (lf 119311441764553) (lf 119311441764553)) (node (lf 3375445) (lf 5460866824533992112136) (lf 3375445) (lf 3375445))) (node (node (lf 14564139157) (lf 131948912263208) (lf 14564139157) (lf 14564139157)) (node (lf 35738356162593) (lf 131948912263226) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805189808295) (lf 1130496975025029142) (lf 135805189808295) (lf 135805189808295)) (node (lf 112155286634507) (lf 87970325725196) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 10625612834976808796176) (lf 954857687458938924) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7896134315035445444742) (lf 123158724821064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023543) (lf 1130494776941264932) (lf 2023543) (lf 2023543)) (node (lf 123159530528852) (lf 7010483408616565243930) (lf 123159530528852) (lf 123159530528852))))) (node (node (node (node (lf 286731) (lf 85765396955164) (lf 10738188320) (lf 286731)) (node (lf 1335331) (lf 100061598367796) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 123158993256524) (lf 110514274869385) (lf 110514274869385)) (node (lf 206716307161176) (lf 1130496976098770982) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 352267) (lf 864776896402423836) (lf 118760409858116) (lf 352267)) (node (lf 26941055082509) (lf 117656200593460) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 9150666050922397696102) (lf 14430150867) (lf 14430150867)) (node (lf 3277089) (lf 138001460740158) (lf 3277089) (lf 3277089))) (node (node (lf 10403111059) (lf 15032811560) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 1035927978309894198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 137998105182220) (lf 15101305045) (lf 15101305045)) (node (lf 3424615) (lf 828752500516749320) (lf 3424615) (lf 3424615))) (node (node (lf 85232590957989897410068490) (lf 954857684640104492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 131949851967546) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324303) (lf 1103472078994309146) (lf 69826438324303) (lf 69826438324303)) (node (lf 125351036878859) (lf 6125012668180596998164) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 1335435) (lf 7822194192156302082076) (lf 111061680865316) (lf 1335435)) (node (lf 55528357437477) (lf 7114014772) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 1117015867118256212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3187075) (lf 1130534359494672422) (lf 3187075) (lf 3187075))) (node (node (lf 112711552966797) (lf 1008922875233206300) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 126450951569460) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 1130493675550572552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244337) (lf 16443293766) (lf 3244337) (lf 3244337))) (node (node (lf 1237015) (lf 8456192040) (lf 1237015) (lf 1237015)) (node (lf 483381) (lf 963880277192015930) (lf 483381) (lf 483381)) (node (lf 15101264032) (lf 1130494775867523092) (lf 15101264032) (lf 15101264032)) (node (lf 3408249) (lf 7305793433487435923464) (lf 3408249) (lf 3408249))) (node (node (lf 86322065875085) (lf 864785690750566444) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 7896161332227578953792) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175186096) (lf 137999044821018) (lf 16175186096) (lf 16175186096)) (node (lf 105562444922938) (lf 108861583835156) (lf 105562444922938) (lf 105562444922938)))) (node (node (node (lf 9463472261) (lf 1026906483658752028) (lf 108863060230186) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 918844280247222324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960038027460) (lf 1080987070233444438) (lf 120960038027460) (lf 120960038027460)) (node (lf 3293449) (lf 1130507971886301232) (lf 3293449) (lf 3293449))) (node (node (lf 1695889) (lf 123155772325916) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 123157516599350) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108004270019068054) (lf 134699301863432) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3457353) (lf 2056272) (lf 3457353) (lf 3457353))) (node (node (lf 14563860629) (lf 1080976068271767592) (lf 14563860629) (lf 14563860629)) (node (lf 96114251527134608856825886) (lf 116555346772026) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 134155788370116) (lf 1103500665894404116) (lf 134155788370116) (lf 134155788370116)) (node (lf 85771235524636) (lf 7010429357724455305228) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 6375596059) (lf 864785693569187884) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 1035933474525855808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023635) (lf 1130512368859136032) (lf 2023635) (lf 2023635)) (node (lf 9329164346) (lf 7305766419586253045782) (lf 9329164346) (lf 9329164346)))) (node (node (node (lf 1237127) (lf 864776894657544220) (lf 14497022040) (lf 1237127)) (node (lf 58827026571307) (lf 1080976068271767604) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893198023) (lf 1117018066946818148) (lf 13893198023) (lf 13893198023)) (node (lf 3227925) (lf 134703731900490) (lf 3227925) (lf 3227925))) (node (node (lf 5436088337) (lf 963864884028997672) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 1008918478931460150) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101272279) (lf 1130491476795719692) (lf 15101272279) (lf 15101272279)) (node (lf 3359063) (lf 630578719991365640) (lf 3359063) (lf 3359063))) (node (node (lf 14564139145) (lf 131956428636200) (lf 14564139145) (lf 14564139145)) (node (lf 106115691323553) (lf 126458870415418) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 1130507970141470742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 94567328546860) (lf 7969759128750899150860) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 10805829789) (lf 94565114265644) (lf 10805829789) (lf 10805829789)) (node (lf 8486466157489704943750) (lf 1035951073020133448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147447) (lf 138001058660388) (lf 8121147447) (lf 8121147447)) (node (lf 123159664746582) (lf 12349292570) (lf 123159664746582) (lf 123159664746582))))) (node (node (node (node (lf 548899) (lf 954848888546983964) (lf 7969741127546529169444) (lf 548899)) (node (lf 11208532131) (lf 100062672109620) (lf 11208532131) (lf 11208532131)) (node (lf 972888033719779464) (lf 123158993551436) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905708437688) (lf 1130507971215212582) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1400971) (lf 864776897476165660) (lf 13288210502) (lf 1400971)) (node (lf 97318390243469) (lf 136347495645236) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1117024657439916144) (lf 14430134419) (lf 14430134419)) (node (lf 3227943) (lf 1130512371275055172) (lf 3227943) (lf 3227943))) (node (node (lf 14161240211) (lf 131948911951912) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 900825483422728250) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 16442818572) (lf 14832803997) (lf 14832803997)) (node (lf 3441003) (lf 747672310303211528) (lf 3441003) (lf 3441003))) (node (node (lf 86871888846986) (lf 1026915279751774252) (lf 86871888846986) (lf 86871888846986)) (node (lf 1613893) (lf 7896107289032050409536) (lf 1613893) (lf 1613893)) (node (lf 110621361578709332299202606) (lf 1130496975293464602) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 8456142859) (lf 6051252713483388846100) (lf 8456142859) (lf 8456142859)))) (node (node (node (lf 1597603) (lf 8855211860285916020764) (lf 96768163708966) (lf 1597603)) (node (lf 125905692565637) (lf 900825483422728244) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263322349706) (lf 1035944470984310868) (lf 113263322349706) (lf 113263322349706)) (node (lf 3252619) (lf 1130507971483648042) (lf 3252619) (lf 3252619))) (node (node (lf 7527046286980976582794) (lf 1008923974744850460) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 131948912394292) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1130496974085505032) (lf 1761367) (lf 1761367)) (node (lf 3359031) (lf 138002265931850) (lf 3359031) (lf 3359031))) (node (node (lf 10256777044239291965446) (lf 963875879145439272) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 532525) (lf 109958276907066) (lf 532525) (lf 532525)) (node (lf 7181475939) (lf 134702523645972) (lf 7181475939) (lf 7181475939)) (node (lf 3506553) (lf 891787498379329544) (lf 3506553) (lf 3506553))) (node (node (lf 720662262378037388) (lf 94564040261676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182341) (lf 954868682575216704) (lf 125908377182341) (lf 125908377182341)) (node (lf 974931) (lf 1103472079396962336) (lf 974931) (lf 974931)) (node (lf 15032860679) (lf 118757188632596) (lf 15032860679) (lf 15032860679)))) (node (node (node (lf 10000375941) (lf 1116978477548339228) (lf 107764488208452) (lf 10000375941)) (node (lf 100066766635142) (lf 1026930672914726964) (lf 100066766635142) (lf 100066766635142)) (node (lf 120960037978252) (lf 125359358771290) (lf 120960037978252) (lf 120960037978252)) (node (lf 3244301) (lf 134701986218032) (lf 3244301) (lf 3244301))) (node (node (lf 1695879) (lf 9150620974244193681436) (lf 1695879) (lf 1695879)) (node (lf 105564995944592) (lf 7379562420672666271798) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 134699301978120) (lf 1777753) (lf 1777753)) (node (lf 3293515) (lf 16443441240) (lf 3293515) (lf 3293515))) (node (node (lf 12416376969) (lf 1080980466318344232) (lf 12416376969) (lf 12416376969)) (node (lf 105565935550622) (lf 123159664312378) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455)) (node (lf 963856091224653852) (lf 6051225687487578062860) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 10805829787) (lf 7822320301741961707564) (lf 10805829787) (lf 10805829787)) (node (lf 113812943986883) (lf 105561572851776) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056371) (lf 137999447359520) (lf 2056371) (lf 2056371)) (node (lf 105560230330375) (lf 891795194960723990) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 40134926016521) (lf 963856087936090140) (lf 7969885257028256448574) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 123159530078260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434569) (lf 131956428636266) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227927) (lf 134704671424600) (lf 3227927) (lf 3227927))) (node (node (lf 11879456909) (lf 1035922479140667432) (lf 11879456909) (lf 11879456909)) (node (lf 11437260579116744491030) (lf 1008922876978036790) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622493385) (lf 1130494775330652172) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244383) (lf 7305577260705321746440) (lf 3244383) (lf 3244383))) (node (node (lf 972878684649324680) (lf 126450951569448) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115624272032) (lf 15033417786) (lf 106115624272032) (lf 106115624272032)) (node (lf 1630363545429098538) (lf 1130512368188047382) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 94567328858156) (lf 96766418878476) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 15100813471) (lf 1117015864433901612) (lf 15100813471) (lf 15100813471)) (node (lf 40136939708425) (lf 123158725115976) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798679) (lf 1103490771363348516) (lf 7986798679) (lf 7986798679)) (node (lf 15033491546) (lf 891797393983979546) (lf 15033491546) (lf 15033491546)))))) (node (node (node (node (node (lf 90117) (lf 131950724382810) (lf 12349341728) (lf 90117)) (node (lf 106113677893777) (lf 8855473077860397006892) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120437257) (lf 1117002666804592712) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130743) (lf 1103500666968145956) (lf 16712130743) (lf 16712130743))) (node (node (lf 9740205152083120300038) (lf 85769020981276) (lf 891820483728162884) (lf 9740205152083120300038)) (node (lf 11476942986) (lf 116556688949300) (lf 11476942986) (lf 11476942986)) (node (lf 12396716465226540220432) (lf 8855473108646722584676) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3195163) (lf 138004682702958) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 100059182432296) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 1026920777310224438) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 138001058463756) (lf 136904298930377) (lf 136904298930377)) (node (lf 3375461) (lf 82472499068936) (lf 3375461) (lf 3375461))) (node (node (lf 50029725442067) (lf 8456585256) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 1080990361923141690) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574827) (lf 1130522263792844822) (lf 69826572574827) (lf 69826572574827)) (node (lf 9328607284) (lf 111060070252556) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 1335429) (lf 85770363011100) (lf 828759099465662500) (lf 1335429)) (node (lf 12013854883) (lf 112155286782004) (lf 12013854883) (lf 12013854883)) (node (lf 58829040083011) (lf 1008923978502946900) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007261) (lf 137999850012710) (lf 2007261) (lf 2007261))) (node (node (lf 81000833945388945089052676) (lf 8486403079600620503068) (lf 13556760650) (lf 81000833945388945089052676)) (node (lf 96768634421388) (lf 131956428636212) (lf 96768634421388) (lf 96768634421388)) (node (lf 12544182333624451366932) (lf 1103464381204840456) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162411) (lf 16443277380) (lf 3162411) (lf 3162411))) (node (node (lf 10182981046450943836164) (lf 105557411708968) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 123158187737146) (lf 16711688377) (lf 16711688377)) (node (lf 12913148743045081579550) (lf 1103466581033435156) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457393) (lf 96766150443016) (lf 3457393) (lf 3457393))) (node (node (lf 18143888236557) (lf 94566456131628) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 7822338327135587500096) (lf 55531042054213) (lf 55531042054213)) (node (lf 1974385) (lf 1130511268944838682) (lf 1974385) (lf 1974385)) (node (lf 918834388870463542) (lf 90169885884436) (lf 918834388870463542) (lf 918834388870463542)))) (node (node (node (lf 2483101701) (lf 864776894657495068) (lf 108862791794726) (lf 2483101701)) (node (lf 1368103) (lf 123158187737140) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1035945568885227606) (lf 44535388872717) (lf 44535388872717)) (node (lf 3482023) (lf 1103500667370799146) (lf 3482023) (lf 3482023))) (node (node (lf 385055) (lf 1080949679992815644) (lf 385055) (lf 385055)) (node (lf 62126769446953) (lf 136347898544180) (lf 62126769446953) (lf 62126769446953)) (node (lf 65427317907479) (lf 1103486371437723656) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 16845979722) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 918844280247222312) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 112156226453562) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1130511268542185492) (lf 15504007363) (lf 15504007363)) (node (lf 3359103) (lf 111059801817096) (lf 3359103) (lf 3359103))) (node (node (lf 1302559) (lf 1080958476085575724) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 105560230543424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023669) (lf 1130496975696117792) (lf 2023669) (lf 2023669)) (node (lf 7114014727) (lf 84672461881366) (lf 7114014727) (lf 7114014727)))) (node (node (node (lf 13221798021) (lf 7896026204447548293148) (lf 108863999950918) (lf 13221798021)) (node (lf 26940786663461) (lf 954875276826345524) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 1035953265466703962) (lf 7449747535) (lf 7449747535)) (node (lf 3211535) (lf 16845766704) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 1080949680932519964) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 864791191127326774) (lf 3959873587) (lf 3959873587)) (node (lf 1549287205854937160) (lf 1103463281961631756) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3211601) (lf 138004682096734) (lf 3211601) (lf 3211601))) (node (node (lf 14563942549) (lf 125351037190184) (lf 14563942549) (lf 14563942549)) (node (lf 1581121) (lf 125351037190202) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 1130493676490096662) (lf 131407143526567) (lf 131407143526567)) (node (lf 94560953106439) (lf 6125039685380314759180) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 12819095703) (lf 918828890439909420) (lf 12819095703) (lf 12819095703)) (node (lf 127008023060679) (lf 954873079279550536) (lf 127008023060679) (lf 127008023060679)) (node (lf 2040053) (lf 16442982432) (lf 2040053) (lf 2040053)) (node (lf 1117004867103031372) (lf 10067099670) (lf 1117004867103031372) (lf 1117004867103031372))))) (node (node (node (node (lf 286727) (lf 136354475335800) (lf 111061412429856) (lf 286727)) (node (lf 15101075617) (lf 100059450884148) (lf 15101075617) (lf 15101075617)) (node (lf 12101460469257547055112) (lf 8855392030659290234956) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2039929) (lf 16443015204) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 7379562406379015110684) (lf 972885277557784644) (lf 1138699)) (node (lf 26941055131661) (lf 1035945568885194804) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1080989263351119972) (lf 6107603027) (lf 6107603027)) (node (lf 3178785) (lf 138001460625470) (lf 3178785) (lf 3178785))) (node (node (lf 10403094675) (lf 112155286732840) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 123157517156406) (lf 135802102669479) (lf 135802102669479)) (node (lf 9150593986187843240136) (lf 1130512367516958732) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3506533) (lf 7305631303900850290696) (lf 3506533) (lf 3506533))) (node (node (lf 85231410240267290920763402) (lf 864785690750517292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 136347495776314) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574799) (lf 1130534358420930582) (lf 69826572574799) (lf 69826572574799)) (node (lf 117656804573236) (lf 130851279847436) (lf 117656804573236) (lf 117656804573236)))) (node (node (node (lf 1335431) (lf 7084324429206577840156) (lf 12349374500) (lf 1335431)) (node (lf 8338730055520019054755) (lf 15032860724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1035951073825439828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1720444884563640382) (lf 137999850127398) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 95118293049477) (lf 1008918477186629660) (lf 130856380121176) (lf 95118293049477)) (node (lf 7449485359) (lf 1080989262411497524) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 1103469878763061256) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309867) (lf 138001997496390) (lf 3309867) (lf 3309867))) (node (node (lf 10537312389) (lf 126450682773544) (lf 10537312389) (lf 10537312389)) (node (lf 3959775259) (lf 1080969471201902650) (lf 3959775259) (lf 3959775259)) (node (lf 15101296856) (lf 1103472078591655956) (lf 15101296856) (lf 15101296856)) (node (lf 3424627) (lf 972878683709308936) (lf 3424627) (lf 3424627))) (node (node (lf 2214830101) (lf 819749696221659180) (lf 2214830101) (lf 2214830101)) (node (lf 125907840311491) (lf 918839884214009920) (lf 125907840311491) (lf 125907840311491)) (node (lf 202317723467824) (lf 134700509823002) (lf 202317723467824) (lf 202317723467824)) (node (lf 100064887128118) (lf 107762072190996) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 4630618117) (lf 963856087936040988) (lf 96768432144426) (lf 4630618117)) (node (lf 30239724199971) (lf 1080969471201902644) (lf 30239724199971) (lf 30239724199971)) (node (lf 121509793849541) (lf 117656200626262) (lf 121509793849541) (lf 121509793849541)) (node (lf 3211529) (lf 16845717546) (lf 3211529) (lf 3211529))) (node (node (lf 1187979) (lf 1035951070067343388) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 954863182198292534) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804116066455) (lf 1103490769484300296) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260743) (lf 16442441808) (lf 3260743) (lf 3260743))) (node (node (lf 10805764245) (lf 954875276826345512) (lf 10805764245) (lf 10805764245)) (node (lf 69823216705591) (lf 112158642372666) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542244) (lf 1130514567077117972) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473791) (lf 9127575560) (lf 3473791) (lf 3473791))) (node (node (lf 6375612447) (lf 7896071249239915102252) (lf 6375612447) (lf 6375612447)) (node (lf 47834058006599) (lf 1035951072483262528) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007219) (lf 1103486373048336416) (lf 2007219) (lf 2007219)) (node (lf 131948912001035) (lf 909828289865531414) (lf 131948912001035) (lf 131948912001035)))) (node (node (node (lf 319495) (lf 819740901202378780) (lf 12348801104) (lf 319495)) (node (lf 1333091880732508196) (lf 1026932871938015284) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 131948912394330) (lf 6375989319) (lf 6375989319)) (node (lf 3326223) (lf 134703329247300) (lf 3326223) (lf 3326223))) (node (node (lf 3288473609) (lf 864785690750451752) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 900819989488533558) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 1103466580496564236) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391829) (lf 5682227753418909384712) (lf 3391829) (lf 3391829))) (node (node (lf 12416458889) (lf 8456454184) (lf 12416458889) (lf 12416458889)) (node (lf 4362477601) (lf 136347495645242) (lf 4362477601) (lf 4362477601)) (node (lf 1108016365720846534) (lf 1130500273559961622) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 117656804573224) (lf 7969732107153134878732) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 1297054836638056464) (lf 1008923975818592300) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 8486430125394151096454) (lf 109958277054536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523817079) (lf 1130496975964553252) (lf 8523817079) (lf 8523817079)) (node (lf 117656804606038) (lf 7305631313796454940698) (lf 117656804606038) (lf 117656804606038))))) (node (node (node (node (lf 548875) (lf 85765799608348) (lf 130852622024736) (lf 548875)) (node (lf 2617548835) (lf 123157516566580) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 1080976068271882316) (lf 119310502125705) (lf 119310502125705)) (node (lf 25233924184) (lf 1130500274633703462) (lf 25233924184) (lf 25233924184))) (node (node (lf 614411) (lf 1008911880116764700) (lf 130855037943876) (lf 614411)) (node (lf 97318390292645) (lf 15033122868) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1117019159881777254) (lf 14295916739) (lf 14295916739)) (node (lf 3326241) (lf 16443228222) (lf 3326241) (lf 3326241))) (node (node (lf 12013723795) (lf 125351036878888) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1080963973644107830) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 1103500665357533196) (lf 15101305037) (lf 15101305037)) (node (lf 3457383) (lf 7969732104954111623176) (lf 3457383) (lf 3457383))) (node (node (lf 87421711769747) (lf 963864884029063212) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235342531) (lf 136347898544186) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324271) (lf 1130493676758532122) (lf 69826438324271) (lf 69826438324271)) (node (lf 9060565044) (lf 7010456383720266088468) (lf 9060565044) (lf 9060565044)))) (node (node (node (lf 1597579) (lf 774704903854850076) (lf 11006509092) (lf 1597579)) (node (lf 55528894308389) (lf 131948912001076) (lf 55528894308389) (lf 55528894308389)) (node (lf 927853687049044106) (lf 123159530422356) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3195139) (lf 1130500274902138922) (lf 3195139) (lf 3195139))) (node (node (lf 6346382602072256233604) (lf 8486457122796149047324) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1080990361923141684) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 1103473177297993736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260721) (lf 16845946950) (lf 3260721) (lf 3260721))) (node (node (lf 10256632915856606773254) (lf 900825483422728232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 483373) (lf 109957203165242) (lf 483373) (lf 483373)) (node (lf 123709823844512) (lf 1103475377126588436) (lf 123709823844512) (lf 123709823844512)) (node (lf 3424633) (lf 882780299124572168) (lf 3424633) (lf 3424633))) (node (node (lf 88521223348365) (lf 900814488306401324) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 1008922877649125440) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175186096) (lf 16442933274) (lf 16175186096) (lf 16175186096)) (node (lf 109960223064122) (lf 111060607123476) (lf 109960223064122) (lf 109960223064122)))) (node (node (node (lf 10000343173) (lf 1035913683047710748) (lf 108863462883376) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 954873077803057204) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713499443340) (lf 1117015867252473942) (lf 112713499443340) (lf 112713499443340)) (node (lf 3326217) (lf 1103489672657010736) (lf 3326217) (lf 3326217))) (node (node (lf 1302667) (lf 1026906485403975708) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 1035927976698921014) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076770979996205891734) (lf 137997836746760) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490121) (lf 138004682096720) (lf 3490121) (lf 3490121))) (node (node (lf 10805764233) (lf 123159530078248) (lf 10805764233) (lf 10805764233)) (node (lf 96114251527134608588390430) (lf 1080980466318344250) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 134155788370084) (lf 137998642167828) (lf 134155788370084) (lf 134155788370084)) (node (lf 85771235573788) (lf 7305577262904345001996) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 4228112407) (lf 8855301941074556616748) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 8855473088855513284672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 1103492970118201376) (lf 2023603) (lf 2023603)) (node (lf 900825487650652224) (lf 7969849206241004863510) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 1368199) (lf 900805692213379100) (lf 1507422) (lf 1368199)) (node (lf 58827831877675) (lf 112158642372660) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 125359358984292) (lf 16040714443) (lf 16040714443)) (node (lf 3277077) (lf 138002266783818) (lf 3277077) (lf 3277077))) (node (node (lf 5436219409) (lf 94564040146984) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 8486421108292781178934) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 1103472078054785036) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178841) (lf 76974940848136) (lf 3178841) (lf 3178841))) (node (node (lf 828750302433935496) (lf 136354475212840) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115288670369) (lf 15033253946) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076801067) (lf 1103489670912180246) (lf 61030076801067) (lf 61030076801067)) (node (lf 94567328596012) (lf 93467883945996) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 106113677910173) (lf 94566456442924) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646665) (lf 123158724952136) (lf 1646665) (lf 1646665)) (node (lf 8523800679) (lf 1130507971080994852) (lf 8523800679) (lf 8523800679)) (node (lf 1035945571099918422) (lf 855768597904474138) (lf 1035945571099918422) (lf 1035945571099918422))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123155771621404) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1080963973643681844) (lf 11476967587) (lf 11476967587)) (node (lf 110514207752328) (lf 1035940071595622476) (lf 110514207752328) (lf 110514207752328)) (node (lf 1121531563521802424) (lf 1103489671985922086) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1663115) (lf 9150449837458353291292) (lf 118760544075846) (lf 1663115)) (node (lf 792728653582860428) (lf 8456454196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1103458883646619656) (lf 1744981) (lf 1744981)) (node (lf 3260711) (lf 134703328395332) (lf 3260711) (lf 3260711))) (node (node (lf 7748434236364146507923) (lf 136347495333928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 918839882200645690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 16845471756) (lf 14832738461) (lf 14832738461)) (node (lf 3457387) (lf 7969741112153366380552) (lf 3457387) (lf 3457387))) (node (node (lf 85772310036618) (lf 1035922479140732972) (lf 85772310036618) (lf 85772310036618)) (node (lf 55530505150531) (lf 900825484630753344) (lf 55530505150531) (lf 55530505150531)) (node (lf 132507192058063) (lf 1130500273828397082) (lf 132507192058063) (lf 132507192058063)) (node (lf 100064618299446) (lf 6125039689778361270292) (lf 100064618299446) (lf 100064618299446)))) (node (node (node (lf 7158066364012550996100) (lf 9150359765465805717532) (lf 909828290939273254) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 918839882200645684) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 1080980466318524500) (lf 1679437) (lf 1679437)) (node (lf 3260675) (lf 1130511270018580522) (lf 3260675) (lf 3260675))) (node (node (lf 7527046286980775231620) (lf 9150548916650155622428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695688745) (lf 136347495776308) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232775721031) (lf 1103478674856214536) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522871) (lf 1103500669518282826) (lf 3522871) (lf 3522871))) (node (node (lf 84023517546408279781031942) (lf 1026926274868150312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532509) (lf 1080973869248479290) (lf 532509) (lf 532509)) (node (lf 7181492323) (lf 138001058529300) (lf 7181492323) (lf 7181492323)) (node (lf 3539321) (lf 7969885227341442498568) (lf 3539321) (lf 3539321))) (node (node (lf 990879889489084564) (lf 123156845510700) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172896167502018) (lf 1008923977160769600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 974899) (lf 1130493677161185312) (lf 974899) (lf 974899)) (node (lf 15033491514) (lf 9932881940) (lf 15033491514) (lf 15033491514)))) (node (node (node (lf 11074117765) (lf 85770363109404) (lf 13154844740) (lf 11074117765)) (node (lf 126455045701766) (lf 109958276907060) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695823) (lf 126458870415450) (lf 1695823) (lf 1695823)) (node (lf 3260685) (lf 138000521101360) (lf 3260685) (lf 3260685))) (node (node (lf 1695903) (lf 1035913684658733084) (lf 1695903) (lf 1695903)) (node (lf 131954281685164) (lf 7527136373262611120182) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106603593) (lf 137997836861448) (lf 48934106603593) (lf 48934106603593)) (node (lf 3342667) (lf 16846094424) (lf 3342667) (lf 3342667))) (node (node (lf 14563860617) (lf 117653784674344) (lf 14563860617) (lf 14563860617)) (node (lf 12886466742) (lf 1035945568885194810) (lf 12886466742) (lf 12886466742)) (node (lf 61029808136231) (lf 1130488178931875862) (lf 61029808136231) (lf 61029808136231)) (node (lf 85771235835932) (lf 6125012663782550487052) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 10805829783) (lf 1008916279237083180) (lf 10805829783) (lf 10805829783)) (node (lf 118210990497987) (lf 1080969472141819968) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859795) (lf 1103500666699710496) (lf 1859795) (lf 1859795)) (node (lf 105561572507659) (lf 108861718052886) (lf 105561572507659) (lf 105561572507659)))) (node (node (node (lf 9740061023700435124228) (lf 85767947239452) (lf 891817186132803646) (lf 9740061023700435124228)) (node (lf 90068884532267570048622602) (lf 1026937269984591924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62127843418185) (lf 15033417834) (lf 62127843418185) (lf 62127843418185)) (node (lf 3277079) (lf 16443179102) (lf 3277079) (lf 3277079))) (node (node (lf 10805715081) (lf 94565113888808) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 963870381855916086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 1130496974353940492) (lf 15101272277) (lf 15101272277)) (node (lf 3277151) (lf 666607517010395144) (lf 3277151) (lf 3277151))) (node (node (lf 972878685320429704) (lf 1080990361923141672) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115624206496) (lf 125351439925306) (lf 106115624206496) (lf 106115624206496)) (node (lf 1630363545428901930) (lf 1130514567211335702) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 1035922481624170540) (lf 12349177868) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 123708011454623) (lf 123156846067756) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933703852103) (lf 1035937872572366920) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798647) (lf 1130512369127571492) (lf 7986798647) (lf 7986798647)) (node (lf 15033524314) (lf 108861986488346) (lf 15033524314) (lf 15033524314)))))) (node (node (node (node (node (lf 155653) (lf 9060728922) (lf 882793493264105504) (lf 155653)) (node (lf 123705863938193) (lf 1035922480751755308) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166948361) (lf 109959619362888) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781975) (lf 1130522264732368932) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731907717) (lf 1080949679992553500) (lf 7969885260326791331908) (lf 9731907717)) (node (lf 1417261) (lf 117653784674356) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 1035953267077333092) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3244315) (lf 1130511271360757822) (lf 3244315) (lf 3244315))) (node (node (lf 1812111379) (lf 3892740136) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 1035927976699183158) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1130507969470382092) (lf 15101272265) (lf 15101272265)) (node (lf 3391845) (lf 5903651732698609958920) (lf 3391845) (lf 3391845))) (node (node (lf 50031738724379) (lf 131949851967528) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1117019159478976570) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929871) (lf 137998776385558) (lf 62129856929871) (lf 62129856929871)) (node (lf 105557411659783) (lf 9395896332) (lf 105557411659783) (lf 105557411659783)))) (node (node (node (lf 1597573) (lf 774704901304713244) (lf 7969786163542802956324) (lf 1597573)) (node (lf 15235080355) (lf 116553870164020) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 9150548947436481200212) (lf 58829979623499) (lf 58829979623499)) (node (lf 16779215068) (lf 1103500667102363686) (lf 16779215068) (lf 16779215068))) (node (node (lf 81000834017446539126980612) (lf 900805694495195164) (lf 14496235600) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 136354475212852) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 1130485978969063432) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195179) (lf 1130534361507938372) (lf 3195179) (lf 3195179))) (node (node (lf 10537312403) (lf 109955995090984) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 1026926274868150330) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357382577569822) (lf 1130488178797658132) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3482023) (lf 891813890416492552) (lf 3482023) (lf 3482023))) (node (node (lf 2214830107) (lf 819749694074175532) (lf 2214830107) (lf 2214830107)) (node (lf 55531042086981) (lf 7896125303430559924288) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856716849) (lf 1103490770692259866) (lf 62129856716849) (lf 62129856716849)) (node (lf 963870384875814966) (lf 101165002522644) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 4630585349) (lf 900805692213329948) (lf 118758396592166) (lf 4630585349)) (node (lf 30239321546787) (lf 1026926274868150324) (lf 30239321546787) (lf 30239321546787)) (node (lf 1495239061920104516) (lf 117654858448982) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3514795) (lf 1130522265135022122) (lf 3514795) (lf 3514795))) (node (node (lf 647199) (lf 1116978477548650524) (lf 647199) (lf 647199)) (node (lf 62125695639569) (lf 864791188308705334) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511405016791359471638) (lf 1130507969201946632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162439) (lf 1130534361910591562) (lf 3162439) (lf 3162439))) (node (node (lf 14429708439) (lf 954873077803057192) (lf 14429708439) (lf 14429708439)) (node (lf 35738356244535) (lf 123158993141818) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1103490770289606676) (lf 15504007331) (lf 15504007331)) (node (lf 3383707) (lf 972852292208951304) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 1116987273641410604) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167501956) (lf 1080969471202115648) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2056437) (lf 1130500274231050272) (lf 2056437) (lf 2056437)) (node (lf 9060565050) (lf 90170020102166) (lf 9060565050) (lf 9060565050)))) (node (node (node (lf 1105927) (lf 819740900128636956) (lf 13289062470) (lf 1105927)) (node (lf 22542605918217) (lf 963882476215304244) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 126450951569498) (lf 5302214727) (lf 5302214727)) (node (lf 3244303) (lf 1130534360165761072) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 94561490010152) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 864791192469504054) (lf 3691405347) (lf 3691405347)) (node (lf 1549304248486510664) (lf 1130484879725854732) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3244369) (lf 16443621486) (lf 3244369) (lf 3244369))) (node (node (lf 12416360585) (lf 126450683035688) (lf 12416360585) (lf 12416360585)) (node (lf 4362592305) (lf 126450683035706) (lf 4362592305) (lf 4362592305)) (node (lf 127008828350631) (lf 1103473178237517846) (lf 127008828350631) (lf 127008828350631)) (node (lf 94560953106443) (lf 7010483400919983849484) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 855771900802187414) (lf 1008922876306948140) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127008023044291) (lf 9150539933640156676168) (lf 127008023044291) (lf 127008023044291)) (node (lf 2007269) (lf 16845635616) (lf 2007269) (lf 2007269)) (node (lf 963886877550231636) (lf 6051252716781923729434) (lf 963886877550231636) (lf 963886877550231636))))) (node (node (node (node (lf 548871) (lf 126452293746699) (lf 10738073632) (lf 548871)) (node (lf 123708011454609) (lf 864791188308672564) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101460473106039095304) (lf 963882476483821644) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 206716307161176) (lf 16845668388) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 106507) (lf 7527136358968959959068) (lf 107758448410692) (lf 106507)) (node (lf 3020251173) (lf 117654858416180) (lf 3020251173) (lf 3020251173)) (node (lf 6107619411) (lf 1117019159479009382) (lf 6107619411) (lf 6107619411)) (node (lf 3211553) (lf 1103500668712976446) (lf 3211553) (lf 3211553))) (node (node (lf 12013707411) (lf 116553870114856) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1035927976967716918) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1130514566540247052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359079) (lf 720650712538939400) (lf 3359079) (lf 3359079))) (node (node (lf 85232590831888008332066826) (lf 900814488306352172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 8456585274) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324327) (lf 1103469879971020826) (lf 69826438324327) (lf 69826438324327)) (node (lf 15033491508) (lf 82473304375316) (lf 15033491508) (lf 15033491508)))) (node (node (node (lf 1597575) (lf 7379472334386467536924) (lf 7305766427282834440228) (lf 1597575)) (node (lf 1351717) (lf 125351036928052) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 123159530258516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1720444884563509310) (lf 16443031590) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 112710479093893) (lf 9150503880653881835548) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 1117018059967332404) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 1130491476527284232) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178801) (lf 1103500669249847366) (lf 3178801) (lf 3178801))) (node (node (lf 14295474325) (lf 7114014760) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 1116998268757737530) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709823844512) (lf 1130493676355878932) (lf 123709823844512) (lf 123709823844512)) (node (lf 3252619) (lf 101164197330952) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397525) (lf 8412535047308448284716) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 8855355995265201438784) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974510) (lf 137999044706330) (lf 1974510) (lf 1974510)) (node (lf 100064618856502) (lf 891794095449096212) (lf 100064618856502) (lf 100064618856502)))) (node (node (node (lf 4630683653) (lf 85767947190300) (lf 12349423658) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1116998268757737524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 1026943874704900182) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227913) (lf 1130534359763107882) (lf 3227913) (lf 3227913))) (node (node (lf 1187975) (lf 1080987066341130268) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491159056) (lf 963870381587251254) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1108004270019068102) (lf 1130512367248523272) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293511) (lf 16845094992) (lf 3293511) (lf 3293511))) (node (node (lf 10134659209) (lf 1026932871938015272) (lf 10134659209) (lf 10134659209)) (node (lf 69823216705583) (lf 123159530078266) (lf 69823216705583) (lf 69823216705583)) (node (lf 195719848296484) (lf 134700107169812) (lf 195719848296484) (lf 195719848296484)) (node (lf 774704907143184412) (lf 6051198665889813790732) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 2080595991) (lf 1008911881190506540) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 1117015865776078912) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056439) (lf 1130507970812559392) (lf 2056439) (lf 2056439)) (node (lf 136347495383051) (lf 101165136855062) (lf 136347495383051) (lf 136347495383051)))) (node (node (node (lf 581639) (lf 9150404801462079504412) (lf 1507408) (lf 581639)) (node (lf 1333091880732491784) (lf 1035940071326974004) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731143) (lf 8456585306) (lf 7449731143) (lf 7449731143)) (node (lf 3178773) (lf 134703463465030) (lf 3178773) (lf 3178773))) (node (node (lf 5435957257) (lf 918828887084204072) (lf 5435957257) (lf 5435957257)) (node (lf 3557187621) (lf 7896125297933001785398) (lf 3557187621) (lf 3557187621)) (node (lf 14564384981) (lf 1130488178260787212) (lf 14564384981) (lf 14564384981)) (node (lf 3473749) (lf 5903588682303826657288) (lf 3473749) (lf 3473749))) (node (node (lf 14563942537) (lf 125359358771240) (lf 14563942537) (lf 14563942537)) (node (lf 106115691389105) (lf 8456454202) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 134702523662358) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 15033491496) (lf 90169349013516) (lf 15033491496) (lf 15033491496))) (node (node (lf 10625612834976808796176) (lf 963864886713696300) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486466154191170060422) (lf 1117002666804461640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121147495) (lf 1130500274499485732) (lf 8121147495) (lf 8121147495)) (node (lf 123159664713814) (lf 87971265249306) (lf 123159664713814) (lf 123159664713814))))) (node (node (node (node (lf 286739) (lf 864776894657396764) (lf 828753601907441700) (lf 286739)) (node (lf 2885984291) (lf 1026920777309929524) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 112158642487372) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905775325369) (lf 134702523793446) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155211) (lf 8412580074508629049372) (lf 111063962566726) (lf 1155211)) (node (lf 97318390292621) (lf 7114276916) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 1117024657037197418) (lf 14295916691) (lf 14295916691)) (node (lf 3162407) (lf 16845881406) (lf 3162407) (lf 3162407))) (node (node (lf 14161207443) (lf 126450682724392) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 100064014712886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 134699570413580) (lf 15101304989) (lf 15101304989)) (node (lf 3539303) (lf 90169080578056) (lf 3539303) (lf 3539303))) (node (node (lf 711654513434574986) (lf 94564040212524) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 7527172407557188288576) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 1103473178505953306) (lf 69826438291535) (lf 69826438291535)) (node (lf 9329000500) (lf 7305604288900155785236) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 1335443) (lf 1008900885000323100) (lf 828759099599880230) (lf 1335443)) (node (lf 55528894341157) (lf 136347495383092) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263389532298) (lf 1035944469642133588) (lf 113263389532298) (lf 113263389532298)) (node (lf 3219847) (lf 134702523826218) (lf 3219847) (lf 3219847))) (node (node (lf 7526974222789667537028) (lf 954848890023739420) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 1117019159478976564) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1130494775062216712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309873) (lf 1130534361642156102) (lf 3309873) (lf 3309873))) (node (node (lf 10256777031044682629126) (lf 918839882200645672) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 483357) (lf 123158724673594) (lf 483357) (lf 483357)) (node (lf 1859683) (lf 1130496974890811412) (lf 1859683) (lf 1859683)) (node (lf 3449251) (lf 7969876220142187741192) (lf 3449251) (lf 3449251))) (node (node (lf 121506840682637) (lf 918828887084318764) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377247941) (lf 8412670166292385923136) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974448) (lf 16845586458) (lf 1974448) (lf 1974448)) (node (lf 112159514787898) (lf 972858889278717972) (lf 112159514787898) (lf 112159514787898)))) (node (node (node (lf 11074084997) (lf 85769020932124) (lf 909831590682116158) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 963880277192015924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120960038027404) (lf 123159664640086) (lf 120960038027404) (lf 120960038027404)) (node (lf 3178765) (lf 1130512369932877872) (lf 3178765) (lf 3178765))) (node (node (lf 1695883) (lf 1035913683316555804) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 100062672142390) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108004270018969750) (lf 1103500665089097736) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195211) (lf 134704670687320) (lf 3195211) (lf 3195211))) (node (node (lf 12416458903) (lf 1026937269984591912) (lf 12416458903) (lf 12416458903)) (node (lf 96114251522628260181950494) (lf 116556688949306) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099004218327990436) (lf 16442884116) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 864776894657298439) (lf 81373255860236) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 6375596055) (lf 864785694911365164) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 1080969471202246720) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056419) (lf 1130514567882424352) (lf 2056419) (lf 2056419)) (node (lf 963875882433953856) (lf 855766398881218582) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 1630343) (lf 918820090991296540) (lf 15973417070) (lf 1630343)) (node (lf 58827831894059) (lf 963886874261880884) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 1080990369439416422) (lf 16040714439) (lf 16040714439)) (node (lf 3162391) (lf 16443179088) (lf 3162391) (lf 3162391))) (node (node (lf 9731940489) (lf 123156845396008) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 918834386655871030) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 1130493675819008012) (lf 14564384969) (lf 14564384969)) (node (lf 3342681) (lf 5682263782215928414216) (lf 3342681) (lf 3342681))) (node (node (lf 972865490509791368) (lf 1117018059967332392) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 869299194036617376) (lf 131956428636218) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030076604459) (lf 1130511268676403222) (lf 61030076604459) (lf 61030076604459)) (node (lf 864785690750451719) (lf 792710505600253964) (lf 864785690750451719) (lf 864785690750451719))) (node (node (lf 123705863954589) (lf 1026943871886327852) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453701) (lf 1080987069293920328) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800663) (lf 1103489671851704356) (lf 8523800663) (lf 8523800663)) (node (lf 1035945568885194763) (lf 7305793443383040573466) (lf 1035945568885194763) (lf 1035945568885194763))))) (node (node (node (node (lf 1106053) (lf 1026906483658653724) (lf 828755800930730020) (lf 1106053)) (node (lf 12013838499) (lf 100064014286900) (lf 12013838499) (lf 12013838499)) (node (lf 118760746303624) (lf 8855473095452583051340) (lf 118760746303624) (lf 118760746303624)) (node (lf 1121531563521802424) (lf 1130512369261789222) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1155085) (lf 864776898818342940) (lf 13288325190) (lf 1155085)) (node (lf 96768634470564) (lf 125359358771252) (lf 96768634470564) (lf 96768634470564)) (node (lf 48933972254741) (lf 1130480481410842632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309863) (lf 1103500669115629636) (lf 3309863) (lf 3309863))) (node (node (lf 1220629) (lf 8456142888) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 954868679756480570) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451415) (lf 1130534357749841932) (lf 69825364451415) (lf 69825364451415)) (node (lf 3285391) (lf 91268592222216) (lf 3285391) (lf 3285391))) (node (node (lf 86871821664394) (lf 94565113954348) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042021443) (lf 1008916280579260480) (lf 55531042021443) (lf 55531042021443)) (node (lf 16108085478) (lf 134702523695130) (lf 16108085478) (lf 16108085478)) (node (lf 100064886734902) (lf 7010483405318030360596) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 1089541) (lf 774704906270769180) (lf 101166210596902) (lf 1089541)) (node (lf 125355869642914) (lf 954868679756480564) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 116556689129556) (lf 44535388921925) (lf 44535388921925)) (node (lf 3285391) (lf 1130512369530224682) (lf 3285391) (lf 3285391))) (node (node (lf 253969) (lf 123155772031004) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 8456585268) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 1130500272620437512) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244351) (lf 1130522267282505802) (lf 3244351) (lf 3244351))) (node (node (lf 10671546515) (lf 105560230330408) (lf 10671546515) (lf 10671546515)) (node (lf 434221) (lf 1117002666804314170) (lf 434221) (lf 434221)) (node (lf 15504023779) (lf 1103486372243030036) (lf 15504023779) (lf 15504023779)) (node (lf 3187075) (lf 891787499318853640) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 1026915279751823404) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7822338331541218279556) (lf 8412679173491640680512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811091) (lf 1103473178908606496) (lf 811091) (lf 811091)) (node (lf 15032860683) (lf 130851816718356) (lf 15032860683) (lf 15032860683)))) (node (node (node (lf 13221601413) (lf 7084369465202851627036) (lf 909835988728627270) (lf 13221601413)) (node (lf 1035927981061849222) (lf 1080973869248479284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 15033253978) (lf 5436465227) (lf 5436465227)) (node (lf 3293453) (lf 1130522265537675312) (lf 3293453) (lf 3293453))) (node (node (lf 927828394321723526) (lf 1080949679992946716) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 131953275011216) (lf 864791190053584950) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526426882133) (lf 16442785800) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391821) (lf 1130534362850115672) (lf 3391821) (lf 3391821))) (node (node (lf 14564139159) (lf 123159664312360) (lf 14564139159) (lf 14564139159)) (node (lf 12886466718) (lf 117654858416186) (lf 12886466718) (lf 12886466718)) (node (lf 13208400242012121219142) (lf 1103469879702585366) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 123155772399644) (lf 7010456379322219577356) (lf 123155772399644) (lf 123155772399644))) (node (node (lf 12819112095) (lf 900814491930394668) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 1008918480139419720) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859763) (lf 1130522264463933472) (lf 1859763) (lf 1859763)) (node (lf 123158725189704) (lf 111060741341206) (lf 123158725189704) (lf 123158725189704)))) (node (node (node (lf 9740205138888510980100) (lf 123155771768860) (lf 108864402407486) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 1035944469373550644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716465226540220488) (lf 1117024664016584816) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 3293463) (lf 16845832286) (lf 3293463) (lf 3293463))) (node (node (lf 11879456905) (lf 1080958476085461032) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 1008923976489680950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 1103478675124649996) (lf 136903762026697) (lf 136903762026697)) (node (lf 3318163) (lf 7969660047360073564168) (lf 3318163) (lf 3318163))) (node (node (lf 972878685320413320) (lf 1117019159478976552) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115221553312) (lf 1080989262411497530) (lf 106115221553312) (lf 106115221553312)) (node (lf 1630361895557480490) (lf 134700241387542) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94567328989228) (lf 107761535320076) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 10805813393) (lf 9150611975841031946284) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453641) (lf 8855473093253559795784) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986667575) (lf 1130514568150859812) (lf 7986667575) (lf 7986667575)) (node (lf 126452897726554) (lf 10335420442) (lf 126452897726554) (lf 126452897726554)))))) (node (node (node (node (node (lf 286725) (lf 9329164378) (lf 107762877497376) (lf 286725)) (node (lf 123708011454621) (lf 94566456573996) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852041) (lf 1080973870188331080) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781943) (lf 134701181026340) (lf 16577781943) (lf 16577781943))) (node (node (lf 13490004101) (lf 1116978477548388380) (lf 108864805060676) (lf 13490004101)) (node (lf 26941055131685) (lf 123159664312372) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226405969936) (lf 1080989262411546724) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3277083) (lf 1130512370872401982) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 105557411659816) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 100064014581814) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 1130511268005314572) (lf 16711950553) (lf 16711950553)) (node (lf 3424613) (lf 828747002958528520) (lf 3424613) (lf 3424613))) (node (node (lf 50031738740763) (lf 819749693805723692) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 126452293746746) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574823) (lf 16442900502) (lf 69826572574823) (lf 69826572574823)) (node (lf 105557411659787) (lf 118756651761676) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 1138823) (lf 6715389547731715719196) (lf 96768029491236) (lf 1138823)) (node (lf 12013887651) (lf 117653516009524) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 1117009263874228308) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438225983) (lf 1130522264866586662) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81000834017453136398098442) (lf 9150485866255372320796) (lf 15972810832) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 15033417780) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 1103466580228128776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244331) (lf 1130514570432561222) (lf 3244331) (lf 3244331))) (node (node (lf 14295408787) (lf 6040272936) (lf 14295408787) (lf 14295408787)) (node (lf 4228341803) (lf 1035933474257109050) (lf 4228341803) (lf 4228341803)) (node (lf 105785658223678075989245982) (lf 1103469879568367636) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359091) (lf 909828288926007304) (lf 3359091) (lf 3359091))) (node (node (lf 15944730714125) (lf 7084369473998944649260) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 1008918479602548800) (lf 112713432342723) (lf 112713432342723)) (node (lf 202317723713616) (lf 1130512368456482842) (lf 202317723713616) (lf 202317723713616)) (node (lf 100064886997046) (lf 12349243412) (lf 100064886997046) (lf 100064886997046)))) (node (node (node (lf 1409392645) (lf 918820090991247388) (lf 828759099868315690) (lf 1409392645)) (node (lf 30239724216359) (lf 1035933474257109044) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495237412451287052) (lf 1080981565830021206) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3547567) (lf 138000118562858) (lf 3547567) (lf 3547567))) (node (node (lf 647215) (lf 85770363420700) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 900819985864540214) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441649815) (lf 1103489669972656136) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211591) (lf 134704670638160) (lf 3211591) (lf 3211591))) (node (node (lf 14429905047) (lf 1026930672914726952) (lf 14429905047) (lf 14429905047)) (node (lf 69823350956091) (lf 1035940071326974010) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 1130512368053829652) (lf 1876069) (lf 1876069)) (node (lf 3408255) (lf 9127460872) (lf 3408255) (lf 3408255))) (node (node (lf 2214846487) (lf 94566456180780) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 105561572720704) (lf 1630279) (lf 1630279)) (node (lf 2007267) (lf 134702523744288) (lf 2007267) (lf 2007267)) (node (lf 7114014731) (lf 93468555034646) (lf 7114014731) (lf 7114014731)))) (node (node (node (lf 73735) (lf 1008906382558543900) (lf 13557497930) (lf 73735)) (node (lf 26940786663433) (lf 112156226453556) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 1080990361923141722) (lf 6375989323) (lf 6375989323)) (node (lf 3260687) (lf 134702926594110) (lf 3260687) (lf 3260687))) (node (node (lf 5435957261) (lf 819749693805658152) (lf 5435957261) (lf 5435957261)) (node (lf 3691405331) (lf 1008916279908171830) (lf 3691405331) (lf 3691405331)) (node (lf 123709622509781) (lf 1103464381473275916) (lf 123709622509781) (lf 123709622509781)) (node (lf 3342673) (lf 16846274670) (lf 3342673) (lf 3342673))) (node (node (lf 14563844233) (lf 7114276904) (lf 14563844233) (lf 14563844233)) (node (lf 4362592289) (lf 7114276922) (lf 4362592289) (lf 4362592289)) (node (lf 131407143297191) (lf 1130494776001740822) (lf 131407143297191) (lf 131407143297191)) (node (lf 112155286634503) (lf 7305631306099873546252) (lf 112155286634503) (lf 112155286634503))) (node (node (lf 1318945) (lf 8412670155297269645356) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 1008923977697640520) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007253) (lf 1130534359092019232) (lf 2007253) (lf 2007253)) (node (lf 123159530496084) (lf 6125039693076896153626) (lf 123159530496084) (lf 123159530496084))))) (node (node (node (node (lf 155659) (lf 774704900767809564) (lf 118757993938976) (lf 155659)) (node (lf 8265006124671624773776) (lf 918834384642424884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119310502125765) (lf 1008923977966075980) (lf 119310502125765) (lf 119310502125765)) (node (lf 25233924214) (lf 1130534359360454692) (lf 25233924214) (lf 25233924214))) (node (node (lf 221195) (lf 7822284264148849655836) (lf 13153992772) (lf 221195)) (node (lf 24741897609229) (lf 1080981565829988404) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 126452293779558) (lf 6107586579) (lf 6107586579)) (node (lf 3244321) (lf 1130522266477199422) (lf 3244321) (lf 3244321))) (node (node (lf 14161191059) (lf 6040223784) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 8855473083357955145782) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 134699570298892) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408231) (lf 87970057289736) (lf 3408231) (lf 3408231))) (node (node (lf 85232590957989897477251082) (lf 918828887084269612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 1117024657037197370) (lf 13624729795) (lf 13624729795)) (node (lf 61030076833871) (lf 1130491477735243802) (lf 61030076833871) (lf 61030076833871)) (node (lf 15033524276) (lf 6051225691885624573972) (lf 15033524276) (lf 15033524276)))) (node (node (node (lf 1204363) (lf 7527046286976412385308) (lf 891802891542118436) (lf 1204363)) (node (lf 29140078370853) (lf 126450682773556) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 1080987070099226708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3162371) (lf 16845684774) (lf 3162371) (lf 3162371))) (node (node (lf 112711552835717) (lf 918820094346887196) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 125352782102580) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 1103472077786349576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211569) (lf 138001997611078) (lf 3211569) (lf 3211569))) (node (node (lf 954848892909928580) (lf 131948912001064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532539) (lf 105561572507706) (lf 532539) (lf 532539)) (node (lf 15101296800) (lf 1103473178103300116) (lf 15101296800) (lf 15101296800)) (node (lf 3375481) (lf 12349145096) (lf 3375481) (lf 3375481))) (node (node (lf 88521223397517) (lf 819749698637578284) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840344261) (lf 918839885556187200) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175186096) (lf 1103500666297057306) (lf 16175186096) (lf 16175186096)) (node (lf 105557411708939) (lf 7969885233938512265236) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 4630814725) (lf 123155771719708) (lf 891806190077001770) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 105561572507700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 123159664476246) (lf 121509793800333) (lf 121509793800333)) (node (lf 3260681) (lf 138001058758704) (lf 3260681) (lf 3260681))) (node (node (lf 1302673) (lf 1117015863360159772) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645356941328) (lf 100061598400566) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 972895731106496662) (lf 1130514566271811592) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3342663) (lf 2007120) (lf 3342663) (lf 3342663))) (node (node (lf 12416376981) (lf 112157300195368) (lf 12416376981) (lf 12416376981)) (node (lf 96111964126363120197550110) (lf 1035944469373550650) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909316706469) (lf 137998642053140) (lf 125909316706469) (lf 125909316706469)) (node (lf 85765396856839) (lf 6124985642184786214924) (lf 85765396856839) (lf 85765396856839))) (node (node (lf 4228112411) (lf 8412580083304722071596) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 1026926276613275712) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023651) (lf 1103489671583268896) (lf 2023651) (lf 2023651)) (node (lf 8456192011) (lf 12349259798) (lf 8456192011) (lf 8456192011)))) (node (node (node (lf 1122439) (lf 819740902544556060) (lf 118759604600920) (lf 1122439)) (node (lf 1400875) (lf 112157300195380) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 131949851967578) (lf 7449862223) (lf 7449862223)) (node (lf 3195157) (lf 138001998348358) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 954857684640038952) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 918834385582129206) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 1103469879031496716) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490133) (lf 7305541231908302716936) (lf 3490133) (lf 3490133))) (node (node (lf 14564139169) (lf 15033253928) (lf 14564139169) (lf 14564139169)) (node (lf 106115691389089) (lf 125359358771258) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108012517094375590) (lf 138001058545686) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 126450682626059) (lf 828755799320117260) (lf 126450682626059) (lf 126450682626059))) (node (node (lf 1297071879269629968) (lf 123156845772844) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 8486466157489772093574) (lf 109959619231816) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8121147479) (lf 134702523777060) (lf 8121147479) (lf 8121147479)) (node (lf 123159664312331) (lf 891813891624452122) (lf 123159664312331) (lf 123159664312331))))) (node (node (node (node (lf 548883) (lf 900805692213231644) (lf 7305658340891777351716) (lf 548883)) (node (lf 2886000675) (lf 1035927976698888244) (lf 2886000675) (lf 2886000675)) (node (lf 118760746303684) (lf 1117015866581385292) (lf 118760746303684) (lf 118760746303684)) (node (lf 136905708437720) (lf 138001058676774) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1269899) (lf 8486367050803601473564) (lf 972886377069412422) (lf 1269899)) (node (lf 95119232770189) (lf 131948912263220) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 136347898544234) (lf 14430134467) (lf 14430134467)) (node (lf 3211559) (lf 1130534361105285182) (lf 3211559) (lf 3211559))) (node (node (lf 12013756563) (lf 7113965608) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 1080963974583681078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 137998105296908) (lf 14832804045) (lf 14832804045)) (node (lf 3391851) (lf 828753600028393480) (lf 3391851) (lf 3391851))) (node (node (lf 711654513434574986) (lf 123156845461548) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8338874188302428700867) (lf 7822320312737077985344) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 110621361578709332567638062) (lf 1130494776270176282) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 136347495333899) (lf 84672327663636) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 1597587) (lf 8412490002516081475612) (lf 7969786164642314584102) (lf 1597587)) (node (lf 125905692565667) (lf 8456192052) (lf 125905692565667) (lf 125905692565667)) (node (lf 112163810721930) (lf 8855473099850629562452) (lf 112163810721930) (lf 112163810721930)) (node (lf 3227907) (lf 138001058709546) (lf 3227907) (lf 3227907))) (node (node (lf 7527046280383705464964) (lf 954848891365916700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 126452293746740) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 1103475376321282056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3391797) (lf 134703731048522) (lf 3391797) (lf 3391797))) (node (node (lf 10256777044238822162438) (lf 954868679756480552) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 532533) (lf 1026930672914726970) (lf 532533) (lf 532533)) (node (lf 6913040483) (lf 1130500273425743892) (lf 6913040483) (lf 6913040483)) (node (lf 3473785) (lf 107761266884616) (lf 3473785) (lf 3473785))) (node (node (lf 121506572181645) (lf 954857684640153644) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311429) (lf 8855392024062220468288) (lf 125907840311429) (lf 125907840311429)) (node (lf 974947) (lf 1130534358689366042) (lf 974947) (lf 974947)) (node (lf 9328869434) (lf 9932767252) (lf 9328869434) (lf 9328869434)))) (node (node (node (lf 13221568645) (lf 1080949679992504348) (lf 12752191550) (lf 13221568645)) (node (lf 127005875298467) (lf 123158724673588) (lf 127005875298467) (lf 127005875298467)) (node (lf 990904631520952460) (lf 1035945570495938646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3195149) (lf 1130514568956166192) (lf 3195149) (lf 3195149))) (node (node (lf 1302663) (lf 8855473069064303984668) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 100064014319670) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108003719927611542) (lf 1130522262853320712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260747) (lf 138003205570648) (lf 3260747) (lf 3260747))) (node (node (lf 14563942551) (lf 116555346772008) (lf 14563942551) (lf 14563942551)) (node (lf 106115691372703) (lf 117653784674362) (lf 106115691372703) (lf 106115691372703)) (node (lf 134155788124324) (lf 16845537300) (lf 134155788124324) (lf 134155788124324)) (node (lf 954848891969896476) (lf 82472767504396) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 6375858207) (lf 7527172396562072010796) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1116998268758081600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056403) (lf 134700912476192) (lf 2056403) (lf 2056403)) (node (lf 123158188318784) (lf 107762206408726) (lf 123158188318784) (lf 123158188318784)))) (node (node (node (lf 1122313) (lf 954848888547131420) (lf 891817185193279550) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 116554273030196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130855776895174) (lf 126458870612070) (lf 130855776895174) (lf 130855776895174)) (node (lf 3211543) (lf 16845832272) (lf 3211543) (lf 3211543))) (node (node (lf 10805715085) (lf 1026915279751708712) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 918834387998048310) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 1103473177566429196) (lf 16711885015) (lf 16711885015)) (node (lf 3473755) (lf 5903624711100845686792) (lf 3473755) (lf 3473755))) (node (node (lf 972878685320429716) (lf 125352782102568) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115624272048) (lf 136354475212858) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630363545429098570) (lf 1103490770423824406) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 94564040146951) (lf 7969786150348663422988) (lf 94564040146951) (lf 94564040146951))) (node (node (lf 12953329823) (lf 1080987067414872108) (lf 12953329823) (lf 12953329823)) (node (lf 48933166964805) (lf 1117015866312949832) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523800631) (lf 1130511269615927332) (lf 8523800631) (lf 8523800631)) (node (lf 1117010364392734806) (lf 882790194729222170) (lf 1117010364392734806) (lf 1117010364392734806))))) (node (node (node (node (lf 1138821) (lf 85769020833820) (lf 7969759141945038684196) (lf 1138821)) (node (lf 15235063971) (lf 105557411708980) (lf 15235063971) (lf 15235063971)) (node (lf 118760746287240) (lf 1035940072937799756) (lf 118760746287240) (lf 118760746287240)) (node (lf 136905573990584) (lf 1130514568285077542) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 42334217805837) (lf 7822320292945868685340) (lf 13556645962) (lf 42334217805837)) (node (lf 96768634470540) (lf 126458870415412) (lf 96768634470540) (lf 96768634470540)) (node (lf 1531272257522516036) (lf 1103463281693196296) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3408169) (lf 134703328510020) (lf 3408169) (lf 3408169))) (node (node (lf 46732801187861) (lf 100059450884136) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184567) (lf 963875879145439290) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451407) (lf 1103464382010146836) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309935) (lf 828759097586614280) (lf 3309935) (lf 3309935))) (node (node (lf 1286173) (lf 1080958476085526572) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 8412616123096857378880) (lf 46734412161093) (lf 46734412161093)) (node (lf 16108085454) (lf 138001058578458) (lf 16108085454) (lf 16108085454)) (node (lf 864791193073483830) (lf 7305631310497920057364) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 872488965) (lf 819740897712701468) (lf 12349390886) (lf 872488965)) (node (lf 125355399856260) (lf 963875879145439284) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 1080980467258097748) (lf 44535388921869) (lf 44535388921869)) (node (lf 3318163) (lf 1130514568553513002) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 1035913683048022044) (lf 385041) (lf 385041)) (node (lf 62125695672361) (lf 1117024657037197364) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 134702523547656) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277119) (lf 138002266046538) (lf 3277119) (lf 3277119))) (node (node (lf 12282159251) (lf 1080969471201902632) (lf 12282159251) (lf 12282159251)) (node (lf 434205) (lf 109959619084346) (lf 434205) (lf 434205)) (node (lf 15369789635) (lf 1130507970007253012) (lf 15369789635) (lf 15369789635)) (node (lf 3219847) (lf 108860778528776) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 1035922479140782124) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412634141899923931268) (lf 8855401031261475225664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811059) (lf 1130494776672829472) (lf 811059) (lf 811059)) (node (lf 15033524282) (lf 7010456384819777716246) (lf 15033524282) (lf 15033524282)))) (node (node (node (lf 11074183301) (lf 7527091322972686172188) (lf 108863999836230) (lf 11074183301)) (node (lf 126456052375686) (lf 1117002666804314164) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436465223) (lf 131956428636250) (lf 5436465223) (lf 5436465223)) (node (lf 3326221) (lf 138000521216048) (lf 3326221) (lf 3326221))) (node (node (lf 1187857) (lf 1116978477548781596) (lf 1187857) (lf 1187857)) (node (lf 131954281685136) (lf 1008911881861595190) (lf 131954281685136) (lf 131954281685136)) (node (lf 66526426882121) (lf 16845438984) (lf 66526426882121) (lf 66526426882121)) (node (lf 3457357) (lf 2007134) (lf 3457357) (lf 3457357))) (node (node (lf 10805747849) (lf 1117010363385823272) (lf 10805747849) (lf 10805747849)) (node (lf 105565935550622) (lf 117656200593466) (lf 105565935550622) (lf 105565935550622)) (node (lf 13208400242012121219110) (lf 1130491477466808342) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 85771235967004) (lf 7305604284502109274124) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 10671579287) (lf 7822338316140471222316) (lf 10671579287) (lf 10671579287)) (node (lf 118211393167559) (lf 9150503904843137646664) (lf 118211393167559) (lf 118211393167559)) (node (lf 1728691) (lf 134700912590880) (lf 1728691) (lf 1728691)) (node (lf 1117002667811340360) (lf 10066984982) (lf 1117002667811340360) (lf 1117002667811340360)))) (node (node (node (lf 79791760605864921497911300) (lf 1026906483658801180) (lf 972881979425620030) (lf 79791760605864921497911300)) (node (lf 11544125578) (lf 116555346772020) (lf 11544125578) (lf 11544125578)) (node (lf 12396576851988690042896) (lf 136354475262072) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326231) (lf 2007224) (lf 3326231) (lf 3326231))) (node (node (lf 11879587985) (lf 1116987273641295912) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 963870384271835190) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368585) (lf 1130500272888872972) (lf 14564368585) (lf 14564368585)) (node (lf 3342687) (lf 81372987424776) (lf 3342687) (lf 3342687))) (node (node (lf 1269787) (lf 126452293746728) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 125352782102586) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 137998776270870) (lf 1957999) (lf 1957999)) (node (lf 94567329153068) (lf 891789697402585100) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 12953329821) (lf 1026915281496997932) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964745) (lf 1035937873914544200) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130791) (lf 134701180911652) (lf 16712130791) (lf 16712130791)) (node (lf 126453166162010) (lf 118757591285786) (lf 126453166162010) (lf 126453166162010)))))))
set_option maxRecDepth 524288 in
private def p36367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35a46bc86a321ca09e42ba8d7aa33b023c0488d988eef03cc0758cd287bb02548c780731dce0f741ae836106c60c14187911506fa03748bd8777233a38dc6b78e4f1b3e0ac40e6808f08b601a489880f31ced4676727919d1be1467e04a81b3224946761438e36a2c71cf433a477786c20c148d08051233d0f763bb8095231e0a740398ee70c4217542e680cf0386078c0f081dd22c6024415891ad2346096412d8305233a014404480b30376049401d83dd0ad546b66f68d631b2636ec70480ef08de46bc04a819f034202cc02c8d2ca3473b9c04a918f0eee458c158809103ba078c0e180cf053a468c6e28d6b1cbe11bc8d68cbd00a202cc0cf91af01e2396a8d7c06922a146b6034804301d246ae03d80c9225b44b432451a39dce02548c7877722c607740f181c300e60a1c8c891a3235303bc0798dd8a34f130409d51a3856202448d186ad0c6219848d2cd6f1cfa01a423780c8a3470ac4164919b8b4a39da8c9c07323230c1412c516380e609641828e368eef02548c7829d1dce18840118035007244dc3bb91a1019e036c0e181dd016e02cc21c81bb0876067c8b181e32325458e01a91370422463c14e80910562466c03491912346366c72f8e57020e11bc2868575085a458c0c651a384d20a1c4f88e7302ca333a4f8c2b1012211a42ba89f104f21a9431a8663019203bc6c7850d1bc146466f68d931b7638246fe810701de46428d0c095231e0a741ae8361060a44541be81ff0165467e6f8919d9c9e09a4660519ba31e0a748cc8361060a0c3c6b75199806a44dc01c80db03c610e46b58d631ab635ec6c282870aea14344f85193a32635a23bbc095231e0a747738777060a095c8ca9199232e38da88ac0cf01ee44528ccc9791306161c2d889809bef37dc65883f91bf5465e13989310b1a24aa8cac8fb1202163447c4777806a44dc01c8023012a463c14e835b22360d841b180b70166036c0e181e303ba10ec0cf8439232a35ac6b48d5f1b0a358c6ad8d7b05560244077846f0a1a0a1c3bb9130a32b0a740349193232a0ac40488e571bfa375475f828701de11bc89851958aea23ec199892ca327370c7198d991c8e38fc07782ab011e041c8c8c46f0a1a00328c7c221050546362ac83d6a3170d8c0f45189846631328c3c36d060a0d6a8c2c2f306c645da894d1291bcd460e34d863d8c7a19ec0995181854e01ac06491310cca0d8c31c835b0d320bcc126517f86c60bcc1ad5143a2861a528bec1cd026545ee0d7915aa2f3448c7715177858e438412651758e7a1a528b9c73f0d0545c6083850d031945be14f82a322db026410d8282a2d710ec872844d1d6a3a9476983f522ce3b8a8b4c73d0d89459e22f806d03a21b5e06486610c621b8423f46878e7e198a006c18d0d061a1c31a863d0cc61b5c064800d085545960ee837106b9458e343871d0dad1d7e3108095012e06f43af82730ea545861ae80dd06c6116c8afc1e901924576896868aa2b7025c0cc5127a24e068c04a8d1ca2b317642e6807100e60c5c88f5157819e0b628aac6310c9201ea8a9c1dd06de0d728a8c0c9229f1984318914d8d1607aa8a5c05b012a188407a823b016600d40b281bb226f0784888447984ce03bc89b806b03d21a2c34786910c6218e431e86610c9a1acc0648083059a11e476951498cf61c7434d5147826601ec8a2c67522871cf4324466f8d1a1cfc33751418e8a1c9a89fc09904fd44f631f869ca277439426b513982d6338238bc7410e2d44ae8958ed284831a74064863f0cd108f611e8023048144de0e181c5038e36dc6c59133812e44ca060c0c3018244d610b824ca26704440ce5131858e44be06486ad225b1cf4330512b81e60b1c35686310cc2032422e845f224144a60788ed2a24f067c0d081a31ab23474892c0590165448e235846722433ad48728ec4a23f035c1b0511da232383a478c5d70b9a2404479851d11e223d427884d0a237033c1b0511984320962391c74b0b52190e3218722a22f03f488ac37d06b9444e01c823aa223025c0ce50b78bd642da887c5d70b9a13441f6510d8b42036c1ae46bb8c120c740a382e90629191e32386ba8447088c11285e0a217178c27e8616a2131bbc30886458c8a1ce2883c147062d441608e8174a20717ac31646b78e821ada880c6030bc60c7c30d50ff937a0cc44cc50fd8bd6184210ec21d007543ee3a286b8a1f304b40dd50f78bce12442768519025a12c287ac837067e2662395c72b0b8143ce07f82d8a1e3178c30b46f18e8a1bc2877c2d701b943b62f28550a1d7136c874c489093d439e0108037077910c61c78430a1cb026c238838f0871438e16490e18d2a1cf435650df87f63cfa000c009000a000422f83fb097e0f4486ec13521b71b2c86cc71d0cf5087e06a80d90075087610e821f0bc1435e03a847107d143562898454a1a7173c2ed84d08c3b17fc30e50d188ba120a867c51308b1187e281861ea19b178c30f50cb80de03f404450c981fe0dcc16f50c78d8a431639e86e08863026c238843089ab17342688b5c899f13542e884cea187333c2868cdaa183175c2e490bf8a36189285ec60f0a9642ee39887058e821c1285cc5130c4942de307862b216b1cbc859c7450e85065e08c819698a330bc26e8c50a16317c430850af8926125401d50ad8442098260bc47b182d) (ReplayFast.packedGroup 6 0x280c153824300d644fc01a802f006e1d9406780db0b42167c21c85590b4648240f080b3233a08ec916919911e623ec897842723e54826017803701b610e401a82a7048601ac0c9919d047648b447988fb225e109c9044765806e00bc01a863522a646e450182a7048601ac89f835d06c608ec91688f311f61d94898845b084e16842cf84390ab2168c904d1f31c7d280e0e186a386c20c741ae46358d4605ac15c86350d4648240e1913323523b9c121913f0baa17343b18575247a160c2c6922f21ca15c42d88a02a45f37540e38d7aa41305ac0ac9194a3532704198899c8d471a8c47d89f784ce337a351c63503863b9c153824300d644fc2ea85cd22a61d8c2ba89f7232a444401a8021047648b43515195a412356c0e28d5e93ef3b9c89f863522a61d8c2ba81c3226627dc8a5c1d1038a37824fbc2430baa17346548da904ce43942b891948ec7070c6e181c5038e36648998d688d47465448085590ae2160c87291f28c6b3b9c153806b227e48a491e86a30ec6099c31a816b02c2329465c8ca10122085c08181330cf61c743bb85948c6b1d8c1338ee7048644fc8d4914b197227dc31a514b8ec6098c8d486a3247a3b9c91482a700d644fc0b2914b1bd6358c6968091042e040c31ec63d0b29452e89f922f012202348a58cfaa45f46a43518ee724520a9c035913f245e35a472781330cf61c7433380c908d211b48cb522f80aa18840b291a90d4648f47739229054e01ac10b914b0476070401880350336165438e867b1b12482e0998107020634922cac06b0cce1a6c064859504a91d8e91e8ee7054e090c03585d50b9a465447d87650ae2160c2c890e5225e48bc90580ef02d648fa351d23d1dce0a9c12185d50b9a0bcc1ad836306de1a8c8ca88fb0eca1d8c2b8920b01de439491fc5751ba91a8e179835b06de0d8c89f8263048a48fc72582a700d6024435185830b1609e4343c0c90d0e1a92351c091054e01ac8c882cb0b221ab413c873d0d4548fe07291b901de33c48a58dbaa47b271c915c3311345481e915920719f52816236846908c618e69068eb88c6b01ac77382ab0122032433286390d32198c31a86a5042e17542e682790aea333c91190e50ab615c450282550b060bcc8c8836306b5465e71f90e51c7918c603582ab0192199431c86990cc218c43568217239a44d48c0855905e6465c1ad898306c6161c166523b813209fc14182850422460291cc2170ab6095291bd1b5226948d63968698a46704cc6b4523181d6039464e522f81d6482c2ba8ccea45b098c1338cb0a4570a441458deaa453078c1838360a44f1a3c912c72d0c99488e66790e5199948160358267240948861068e2ea43f067c0f4521d8c72469290dce1f21ca387290cc4631c45485e03480c9236e04ea90ac16b1969484e2608e2aa42303cc064520f8ab63aca906d0e51d5546e607780eb19592f465e891b90b0e2f62905d13f01de03ac6e1816b197148260e381cd1b1d481e1438cf496272c54589858716194816020807aa40717642e681dd22a60c5c1b052019c3e156c75351ff8e7e195a897d12f059147f61799134a283365c6d4855b21ca369a381c5c122821c0a8fdc5870b0231b28fcc05b016547968f291eca3ef1cfc35251b5a36a1a628fac58318d147ce70f8ccf239a03ac87151f1838a068c06480a323df198439e8654a3db025402880b2a3d7160c46d51e9970e160c5c051e798ce2e0c0c288d6a3cb18840a991e3829a06ea8f0c62100a2014c0df51df940a160c50151a388d211b475346418d9e0324320866a8c7f1a5434e86310c7e192436691a2a3bb18e48edc665019147663bb82ab233a366471e8e41197211b42d28c671706061c8ebc0c90cc2199431886390c921b248d1d1a300fd475639686c8a3a71a7437e86cca3a301ac0368e1ca39f084414151cd842e093a8e5c38509820f5a8e4c0350505471e035824d226a08441418e32a38b45ec6e251c388d211b48e0ce5721ca39524f8c575070a143421743dda1ca3aba106c3dd22de44fc77389f1041a38da8d2c6790265393e0808107226e3662106cee707ba27c40488e4f041a0df41ad835d05e60c3c0e181e1234946fe6d390e51b5108367278ee707ba27c48b781dd06ba0d84187820d1a0546c64c08273125d466e03d8005026546468d880c8841b08346b7476391f624043b18591226108360399191039a08324fbc46319a5083603480e505160d8c1588091237e083406e845b0192198431886ad23360b2a106c20d0b6239dc2d289f6a37f026c3be85751ce546466cf81ff22b5393e77383dd1c9e27c68b7913f00e61884182915306c2096406980db0386078401c8211043206f421c919113e237146cd8cff1bda38cc72f8e5703461434147883293e301a48ce9199237e27c4143828b19e946fe1558dd51a1a36a475f80ef034611bc8d751998c4206f467d8deb1b32370c71f8e470522068c2868832a323078c069913f233235a21eec07307ba08648c88e80a37b46dc06451b3a36603228ddc72d0cf146e65ed8bd50b1a2f4a4a0c4c11add24fe49e89410b0624fa8d2c2ab1ade37246cf8069020e03bc09991a5236f19e48dac72d0cc946ce31e8666a36319a416586b58c7e1ad28d6c1cd03a236128d1c00907a546862b5825a80170aac16391310d5a002c034806d0c62)) (q (ReplayFast.packedGroup 6 0x28a8c5d1331b0a4b8c0f08d71056607646af80e90386019c97280c90cc21cf43458649248e3484020807b04ca358c8c59286a5cb02440468d69259233a2971c46708d635ec8728d78a5c3067c0cd52df88ce032296ec46708c211ac92952719ca20bdc6b5518b833e076489981c31ac6357c8c59270a5b7070c06782a11b76462c16c5179855a085c04886670d36032412a85590b1e16848bc52d9820e0734048832d05ee062c95492d7a3761a1296acae3165145b637e86aa9bdb37b48b68e32a5a70c1c93d52cfa59e36da959c21b25654b4621c8dfca59f0cb472652cd8872395a965c6c30d9d4b2604a829504fd4b1e1988872a58b47bc06452c380b60a5c10d823aa5831cfc95fc663019143160648485218a1982905d20b0266025c080819aa57b070c8ad9194a57738cc1968e50a57302648c752b781f20b6295ac19f03464a1c68152b381320a4c14052b1a44e07a2957c2192325496e2ea85cd24b534b603380e1255d339601f80411a5a33949438d36a55f028403e92aba44a1962954c10702654a9e1968276a54729841988b3e925b03fc49652a180e6446294fc1e106b924b60ec9111005200d489980970bb217348b2892d06352f5e245849e940f024413b426b89aa36d4503826b254e2f5c03b929b063a23c64788337065e28c2478c8f116512f5e89980970bb217340ec911122f600a493483150636463c14f80ff06e624b616f80dd04b61a862cd85ac84d7281c6da809704d60764888917b006a4a8a135d29f1b6a44cc50392a1012e135449680770bb217345eb929b0bd64abc18d8243231e0a8414e9247057205d426c86110e6e1c94350826a940f4a7c6da84d500ee4aa4955929b063a281c957c1e10d45281e9288deb1be6281c0cc82891bd9066604b862105b2033c07c8199255b444408581c0a55736d494f92a924a2025c49684d503b206648bd8df103fe07f49558df3140e481c16c8deca55745941828ded04ce37a2954cdb509aa4a9411d92a7a26617642e68035043244dc18d52a5812e1884010805f00b6066c0ce81d903814a8655e833117194a7e6da84d500ee4a9494f929b063a4a8451852a5925a4a94117833314614a966da8097045a07648bd9111006a4a8c8d449c186622702951c28305414a861978a4897af13546da807725360c8418e8bd7065e2e2a94fc4d51b6a01dc94d831d06620cdc594529d865e2f6294dd1330bb217340b990e306294a6603380e9038e07a40999297a3761a3a627c6210b9a175c62752958dce197e361865ea5271aac32ec6fd0cb94a466c9928f81f20a6416c528d82b232a2441c899065e220a945c85525130cc44415287812a03e414c91f8a50b45946cd528383fe06ea940d13301b6167c93ecd850c4e362a93cc3fd225b0324896807ca4df008402881c10335135693e927924fa13541a5926ea4ff057c0b28378a4fb1354571925d16e6082c310852e8d73082c29946458c8a1bba31ac2691b25135635c863509aa49aa3e2c2010a6513560988b67171a175c26a8e908c6b1ae4518835b125a1f243e28635249e18842e285d71b3e34941b781bb1106047c5a884b109f62dca31ad0e31b3e49ec6cd927d1b2608bc13186351b2e463c14e527da1c649ec6cd91191b2e099c0b28ca8a4e3188406781d924e20b6293dc36d06b5135628e8b5d09aa13c45b946b98d7249e61988a18a4ef17ac307527583ba459489b917b006a00848b7823aa4e7025c0ce81990c4200d4010810b24e208ea627c4bd09a214b4627527185320702478c33114911ae6198926f0d722aec2e285cd1d2a23c430c46b98bee0b8c49685d50b9a0cc485b860f0afe1cbc3a286b905f6090c124856d156149be1988abc8e671cd4399526d8cd20322935cda1226635c2934d16522dd499e6b79265a266367a375c7410dd5498e278852c925b24b41988916a4c310e47445259850638e2571c36315c649645c6525f8b4a2e22503c9c1140e0d1c4e8525d95c62ca258ac36d1b3d2b8e571834506962f62571cb15068e2b8a92dc56d0ade11d42cf525986922b5292bc20706f549562d1859ca4a748347445251812e09fa927c1e106c149361088280a49707648bd513383be44ca923c097248d492604b803f0082341469f9247821606c40cd510381ee467a3a1c7450e86440a922cd990aea36a2740c6351d01445e06780fb222d430e8618ca8a48716d42cf51a7854a0a9c7084e4f80d2391c71e8e4f03aa469a920c3850035486e2358467243548fe28e8d84a47b09a46f450e3821644da31ac63522a6188435181e121c606ec0b4852d11ea059491e826919bd48f671786a301ae0c1412c82191c19482610c823aa1c7438c4129199866220a2871c0db019e034c87191251a3636d40d18de4a24b033c0699124a1c718843b289f7816602e4012805d087211423b2c76513ee33940d08cec93ef06a40d18d248ecb34a46c781a719e118d61a186210c6a15fc8a9876502ca23c435181e1037627dc2bf834321c60cd44e250e3a16e280e19a89c693ef20f485b883a91e30c8c190835a8ecb44fc3b28021226e467431a8a0322a623c23b2d13f0c6a280c8a98765226e4674478c6a3237227dc0f1913f21c623c472351818b3a16842d1845b2321438e153806b042e460422d85a10b3e15642d190e323991d9631a91532372) (ReplayFast.packedGroup 6 0x4a961b192a505e60d6c970525981a6084410b9258a5c3079c098842303c94a961b182511c5d4a4601f9290a31b486c7154251884636d40e186a9231a03a4033808f255219d433d873d0e3a1924333869b04a233fc8e1803f04ca01ea354c0e904ce0a9c8a3425180ce070c954867b0e3a1a6c33a873d0c9203a406d86a9254a451c03d82b5000e010c8d2825125b715642d052a584ca4bca948c1a30141469672692b31c1d1aa603381c3255219ec38e86a9011e03a406d80cf042e0ab416c828522f209e28c6c0e90386019c8c6808f255219d433d873d0e3a1924333869b234a099c13291c3251e38328e1c1c301b637b410b82ad019209548e185590b4239928d2c0e90386036c033914700f60a9c15682b5000e010c6f68251259215642d08e4ca31b03a421181c3231a451c15382ad1b364b246cc518d8846099c13292911b351e862868e2a8847108c3d081d92266036c95c930d0fde4bf48c647ef8c4217342eb8091012638fc8cb90e50982135c29787eea31b4c3495c918d0f4207640f091330386019c9528e391b8603a497080c90cca4b6c396800523494b8695c80db0c4217342eb82b71c9a16842b3852f09ae38f42608c55069a2d6296dc7a103b24ae46e180e903c238e48c681c3019e034c03386610cca1cf439686550d1619e409992e102020d8c1b4819b1c66067c16c9311050a0282952d2db231a1e840f081c300ce4a94002924902660abc8de52a5a5b64c348c687a103c2070c06d80d701a6019c952819b006a00dc0808439026619ec38e86670d96032415782b104b63a2474b85590ace472c74352a583b201dc95292f703c24a9498a819f03b2070c03380c90cc24c4439e930f0d160a2c0f58dc4a62b0abc1528e50a54b067c98687a102fe09ac0ec81e12266070c06d80670c4217342eb92a525b64c4406482af056209d474b85a10ace14bc26b8e87262713045ac5311a31a1e840ec81c300ce1984332873d0e5a1a2c33c8133020607ac67892471a514b6e0ec92eaa54b067c95c817f04d607640e18067013a0384987828504e20a3c06486610e7a1a2c96d8219254a08ea987c0e1261a46343d081e10386036c06b8067014234b432c865707e61cb439f86790cc604e406484b909820abc1588e871d2e159c1f7530da57246343d081d903c2070c06780d300ce3a446f08e4701d20244157930d01921984332873d0e5a1954345867925c204cc1b18369020200140818e5f0336354c16c819f248e0a140508d16a61b4c2475f90e51d5e4c2e22f8ecca613036c23284691d5e3b8c983c5670b4146368c68ee0a60b15d475f518da31a108a981c2692261108e2118e2ea5ff00fc0208cf9248e34c28c6c0db231a4bf6237846108d6448c97ac5a10ace3aaa8c6c1e11d2a4ae48c68e4aa5d30adc726518da31a1b24396866503b2070c0338091055e4bac06452e581da3762971c369059937de06d80d300ce01dc6fe90e5087237ec1bf8389098237dc1e851cfa5724a046f5518da39e4b8a130c0db01ae034c74490e508723a1c01c837f0982463413052e385e6036c06b80d304b200e421c8ec2a39f4ae40bf826b239e15d4725528181ae44628e7c2f3239e1e8288ec2f301ae44728e7c0d700ce097c2ac91cb1dce159c759518b87f20f4a8c1c55904b51e868998d88884705fc13581d903c244cc0e180db01a6019c2ec85cd04860c6c97491831abe35c46c280e905664b8c3d092e52316032467486610cc6199401f873d0e7e1cb432a86330d32473c1328d63256635a410b842304aa066c2ac819f0b4202846c582730c4e2b5a8e7c0d3226a09348e78d688f4344cc0f091831ae20acc0ec8d5f01d24ba42ec85cd04860c6c0bf826b00ce0dec6b5826706d21e84940518383b201dc8c192f525ef03a48dc8dc4a5eb460c974817f04d607640e180db00ce4bd413382651b8a37b48bc871d25ed4bd697481c325ea0acc8a3519b81a644d412691cf1b85451e033919b0dfa1a741268015000e451a8c1d2e90386034c03392ff25ea0acc8c192fd23361bf434e9135049a473c723519b80ce194433e919aa3074bfc97a82b325d207640e1806701d203846789247259234a46e18103230644d297ed2ff25ea0acc97481c301b6019c97e871d0cce1a6c12682530022156406485a1260311bc89152fda5d24bf28dad1b504a54bd697481e103b2070c069806724923734074807b0c92193439e872d0cea1a3c97a52ff83b2099497592e902fe09ac0e180db00ce4bcc8bc871d25fb076497b8de4a5f72c1c1a38acea5f337548728dd0a5ef1a4433d81c301a6019c97ac1330202066c0cf81eaa5e73834978d2b31c954bbe06483530cce1c7435f52ed9b864acc6dd52eb81d23792970c1c301a6019c09981e902024b82974c1e125d20bdc74a515d819245740f752e982fe09ac0ec81e12266019c6af8d7101d20acc974837b24e2099c1b492810f5e0d2c3ed5281a26607646af81e11ae20da46c292e3038603248988661050a1cf492886ad1ad20b3413985a325022cba974d133231633a401f8d8525c607846b882b303b2357c07481c300ce4b9406486630e7e18cc330873d0d16192432a817f04d6033c069807b048a108c0cd819f03d20284973c363050a0b62211d13303b2357c06d80d3006e04040858439003634846bd84230352))) (q (q (ReplayFast.packedGroup 6 0x1bec332872d0d32198439e86ad03c6076c1bd86a9049a156c179921b0c4e466c5e88dd50a1a1a6a90dc55908de070c06d80d701a63a247438e391ca21434141827f00720a141f882c90972161c293519b8c4e2f441b4919b0d352f46047846f178e2f448cdc50d1cad1f6e00181e303b60dec23784230386034c6cb8da11b1e366c6cc862704ce0da414187db04222f421b3c00303c6076c572837b08de108c0e1809106ce365c6d08d8f1b36085c133836917a12b96237885d0846070c06d80d300ce2b941358d97233646746cc9245019215d487284390cca45046d3837f07121cb46d186c92315466e21181c301b6035c069806705064b249598039042233b46c9808d007e099406486a90cc215642ad873d1b4e44ae324921a95cb11bc42e800303b6070c033808f0192198439e864906ce2b946df92f725d92b96237885d0386019c04780c90cca1cb436483670cba199c38e86fb0cc21cf432a800303c6034c895862715ca143471f827f25920a149488d0ca257023c0698e3904fe4b2414292911a092b960e1852495bf0ca45b6465d81b6034c0338421087200e41bf8389050638ec708865d232d0d9e42e83668cbb156c8c543678006076c310852f01a6036c0f1846f0386019c04780c90cce1c7435f8367086a10ec87286610e7a1b8432e8627065a2de232ece8b1d0e0ff423f436783861acc1b3865d1d110d9e313832d06ce0d42359c6b31b99247e2ba8b6690bb000c0ed92ea8d67375419685750a1a2d9a354c241049d000e0018d888cbb14342cac57506562d9a122cd8b0baa173413e8b810d4a15c439f90e50cc635ec23480c883f7034c1088217050635a2001c5d90b9a04c400182450d664a941a1831b0b2a217448f8adf01c20bdc1a181310846079432e810705ee0acc06d80d300ce1aa419681fb04a609342ac8211042616841418ded1bd6393467d8627250e07cc57241fb83861a7434c86fd0e5a19f435e813b06a614742c481fb16012b7e0e182f7056616548a3465d8686108c0f28e7d1cbe0dcc2c4865d1589247e00182450d664a9417b81310bb217341a1831b0b2a2174159806701d62b7c8958ee3011e0acc8cd8e47065a247a8cdc1c301b6034c141827f00720a1421c913108d23afa895c06705660bdc2ca80eb15be217404784230386034c8cd86a92256189c23792eea25744ac967828504fd2b7e06d85a10b3e15642d192cd04a521762118db48b2b108c6da826504ce0bdc15981c301b6019c047885d1b8a4bac9768217065a2b5c1a786bd0d7e1cb438e86990b2a095496d8de690bb099413382f70d520cb46f692e106e616240c2885d03ea2b7a970ce37256637c25e8c2b500ce03ac06486610cca1cf439686ad0d320b3412785a30b0215645e852cda1c20b3295ac2831b851ace35992a5800604c474a92031bc9486e1f583f300fd47e619d818c8e531d0439485c0a337019c0e1919b0d3a1bf433e92a88d67091409885d90b9a0d0c18d86b28cbb023c15980d300ce0cb40c28e47050609fc9648211050a345c12680e1007e028432e869ca277085c1968add850a09da437c72d0cf24aa2359c2f7084636d41a181310846079497d86a9068e06140f8886e8d5307e45684245800604c421180db01a617642e685d71b2e36fc901831b1c3238ac122869b0a1a387c87284391c3a135c01c84c1050638441968acd06922d7a34dd2fb04a30d141a48b6c848b000c6df8e2b243604c49018e190bb2173418d84231b2e023c0e180db01a6019c1228e310b3e168c1288e11050609fc01c82850872387c286858905a6384c07582a92321162656e8bc706962c82128c0031b7e38ac09892031c32108c6cb85cd0bae0cb41288b2f1642143428e8e1f22762c7a128c131000636fc9018e19055e036c1228e310b3e168c715921b03e60944709847986e6385a128c4231b2e023c0e180cf01a6019c0759191050a0a2c1438cf923f237a2122c0031b7e38ac09892031c32108c6cb8627048a384419681f7165d09160018dbf1c5604c49018e190c4e0adc90d84231b2e023c0e180db01a6019c141827f0072086c14284391bd2387c2868bc71c2e0dcc70980eb2605000e95292e10006091412882f324f6385a128d2a525c2000c2118d9701d2070c03392a9048f19d439e868b03dd091697092a50006036c9219220800703a421181c301b6034c03382510d361aa4979868f0d221cb438e86370c9a19e434c86670d66000c03d8267048e09146cd8e5f011e041c064801b08ce0dfc966400381d2070c0338003000a04d423c8267048e397c06484c108c2119c9068e5688f312e407480db01ae019c04183f308f237b472f82ad239a13042ac83ef1ca911e601f8007000600f407481c301b6019c15392b5059a0324127819f0b4616242cf8478a5e703a40e181eea56b070c06d80cf01a60a9c16382cd0192093c14285a30b1202cc2cf8d1c8d5303a40e186a8a3870a14892469b84a20bcc07481c324f639f434d8df10d534bdc326872d0d1e07ba34dc4231b3e023c07481c300ce4acc95a8e37229e0ab4064846108ce11ac9068e7284a3108c0e186a90d36366c6cf836d04a11a6e0e186a901d2019c047810725524a6433a867b033e068c39e871d04a21924333869b25ee470c1b692f2a5ef019c132804300f54bce68192871be1) (ReplayFast.packedGroup 6 0x4ae48ce91d70386019c5ec925d0192199c38e86bf0cca1cb4364800b019e035c1e9855925db097c16c82f306c60d3a973c0670192199c38e86bf0cca1cb436486630e7e1a941fc838107a6156412d825f04220bcc13b92e7069d4bae1b182d8a5d3008c12d52e59b0a354c68b8107034e062a968c4c11af54b3600192b908464ad613592451b6d4a962ba842ea503189c28688c6a4c3070c0ed8d691c8e1304313850d0a4d497615792e8a4a7199439686c906fe00e403383f923060f4a8fcc2f304b1475e5ec846d08be3b4a5eccbd9239f11ac9854bd981b6167c2d185a10ab2000c21192b9233a070c069806717b2392c76882af07fa03248d8866509021cb421d86c9086a0f4c1c28ec2a3631b94373872d0d861b2433583d301920dfc1c282af224710e471f511da33a36646d682af21892f66005800308462f646d091871b3d2f6606d85a10ab2070c74a8ed103c60ff46c48bd91dc1436e74881dd1bc12f6e8c38e7c97b3041c5024bd5a30e35ba5e8d2250dc9281603384c1026a436c1ea486f8aea09f413d80150682062a3edc2af065a005c00c8191085209f2005c00b1cc518d601c825886cb13043138b5e8017036c921800a8583019c8eb400b8582108c00192b9233a070c033820d06ce002c6e68da11d2e38e474881db140a35c406481070cc6098439f850d0d060cac0c8400b86ca000c95c820d06ce0b04211919d0386019c5e88a050192002c3328d8f1b860dec396832d165e2ca436485750fb5002e001820d25720d9c1b28bd1084646740e1806701921984333873d0e3a1ab435f800b0c4e36c4723832d069e0bcc940886f1c11002e21180032572467410683670386019c06486670e3a1afc1b2835305e60d44330873d0c92076c5e8800b239e010c134807a8017108c00192b9233a070c196826b04e64a0431a800a97a3108c00192b9233a070c0338e4d259e3b8c89180c90cc2199c39e871d0d5a1afc1a7911d10df09a414382c686cb019c21180030582083495c836706ca21ba3edcbd10c4e163406d80d300ce3afc87284391d5e0dfc1c487da97a311bc5e8493fa1ca3afa437d2b9233a070c6e68da11d22076c96e8d710192041c331873f0d06098428691f884c3070c96e80c90cca1cb43648e8904c243941798e8710bb130490b458b80064ae471c8423233a036c06980670086085400d827906fe15d493042c18006036c2da859f041a0b041b48e94858316d400180db0b3e08340f3837b17aa0b0495c8367084621742c58db71c9a2b9414e821900064ae421192cf1b6e070c06b806704b23a0c1798309069e362c43786bc8b17108c00192b9233a070c06d80d701a6019c2c5913104d224fc12c91cf24ba00e410c857525a124fe2118003257246740e180670b160324333871d0d7e198439e868b05e60d4c1a785831b6a2f0c0c281e890bb108c00192b9233a070c0338da11d2e162c064885d2261162e2c2858b17b10b0606d859f05820afc5ed893f1d2d2f6e15f82c112460afc16080db0b3e108c00192b9127e4b3a5eac1e70006036c2da859f041a0dec95c925323622f6c5958bd504e6393471c92918c4e391a8d8d2b906d20af48d88e38a4a7000c95c80db0b6a167c106836703ce0dec21181c300ce494c8ce919117b62cac5ea8591259e3a5a929c3691d2e4a44231846908da494a948c3690846368400192b9233a070c033912f0192217613486651be6217439692811ae219e417992a8a347468c75a84651d8946ae33080c895cb0da419689b090bb37cc734830925010d9e98a82a91c71000e7178ee110ba036c1b385a10ab2000c0ed84230386034c0338ae52356363c07491bf24360a0c01c821108721aa40498da8a43746746cc82170d5146fe233846b237d46ae572885d01b60d9c2d085590006076c0e18067011e46ac90d92e50d52119c23592f8a437034c1088217256946ae0478ae510ba036c1b385a10ab2070c06980670baa1734074856f078e439490d8211000e085c141919708ce46aa8aad1550cc1486e35484612337119c75c4ae595ca0d9c00181db0846099c1328db51cc6036c2d086210baa17342b78e0d0a5e43949598ec31c96462e2868ea1865a2d82572c00303c63a5242ec00303c638bc1598e9486cf000c0f183670cbb197415a82b71c31197671882b31d2d0d9e42e800303b6078c21181c301a6019c1b38e311b6e379c74b8ee32246023c06486610e7a192432e8e4d0506086c97b8e0e8cbb108c6db808f0386019c89180c90cc61cfc352868301b6033c069832d042e09dc1429127031e143476290e5086a10e475a843b07123a941fc91671da50d9e42e800303c6108c1b38e2b1d2236c432e8e47065a2b942348bd188da0f761ee8ebe95cb19747238217084636c404781c301b6034c03380c90cc6199439f872d0d4a1b2413e85751d7e439421c8eaf06fe0e242ad87dba3163a8232ec4231b62023c0e180db01ae034c03382830072084410d84391c123afc132804308d21aa406485590ab61984757873d22550d9e42e800303b6078c0e1806708de2b941bd83670fb6023c06486650e5a1b2432e8bd11b7e386470f8e130c4e466a5e8d21b17a2099c1328deca437078c0ed837b01a608441099259050637b43138dc31c7e466e1b4850d178d2f4623781c300ce023c06486670e3a)) (q (ReplayFast.packedGroup 6 0x70c3108d7925fa14746ddc52f16f135d60058003084607948c3818101b64c1c73746b38006060449f92b9034a108c8ce81c300ce078c2c5832d055e032435986630e7e1a0c3528bd90316005413b827d050a35d47578ee321ca4c126bac42300064ae48ce81c300ce0324333871d0d7e060400580cf0a1a448431392eb06a124fe06d8d3b26023abc984893e9a774c1c75784611d551ace0cf8003257206040d281e30b160abc1968423233a070c03380c90cc61cfc3528bd90d663abc7718d079bc243940d081a31d7e354c68b8575224a0a1413d46b38b160cb428691210c4e341c6e890e50d65341e31081a116f214b40ae81511a752f660c0800301b627c69838eb28b173a1c74890e50a1a3a220d2d1970a1a391a0c0c42300064ae48ce81c300ce2f648eb81811b6e36646dd82b1019106060d281810b162d9c5b68bd9078e17542e68ee70b1a15ac5b2458b93e2475c5ec842300064ae48ce81c300ce3b9c2c580c9056238ec5eac1071ad1162e2c581a51ae9162e0d289f123ae2f640c18e3b1a0d06964f881a517b20f1c00192b90b9a175c0f381dd21b638e474b858b1ae2135c2608e890aea14346224181830227c48eb8bd90846000c95c919d0386019c9298bd501920f1c2e685d709ae470c7734bd593e20694005842300064ae48ce81c30cc61cfc341818d020e2f546b85253830227c48eb8bd90846000c95c919d0386019c0c48d751c7603228bfce3905623a5a71dc0032572070c06d80d300ce3b9c1588d691c8e130428692fd1c7e19ec21c871d06fe0e2436583d107f238ea6bac6650e5a19e4330873d0d1627c400580030846070c03381e5230e37246ba8e8583d245fc9544d7593e2475c00180db01ae034c6c2850d1af610e492983891ae927c60d291d717b2108c00192b9233a070c03381e31d2238e474b82b10192198c39f86d50b1627c4744458b8846000c95c919d23ae070c03381a517b23a5c71c82b10192036c06b80d304c310e492983891d0906060d28bd9078e108c00192b9233a019c2e685d7030a06042c581e703b6077486d8d7109ae38e474b84c1056231142ba82608b172f642c58ee703c60f1c00192b90b9a175c26b8d0723870ac46b48e47098231142c98c4a9a0f162c0f1800b0006461c8eb8423257246740e180670192199439686791ade4bf42608e7c8b17067c0d291d717b2002c2118003257246740e180671c723a5c6e682b10342068c0648d3f1a0a198c94391250e7e37cc14286330d4a162a0d2d1d717b2108c00192b9233a070c06b80670686497406486630cca199c39f872d0e3a1a0c35286c90df636ec0d281db1d92341c930818b25de0054082810704ee348414291c32206358c1478ce8a4c3076c00192b90846036c0698067259e0cb49308e411ad2391c71f83fd098210e41bf83d09d9346747648b6d0322041c93e4ec9a59e0cb46b48e470c4e13042934d07833e108c00192b9233a475c0e1806717b249740648dbb034a076c333871d0d7e199439686c90cc61cfc35286830016035c0c292ef1a0e3b2497392e513ee0a1413b8df7042a358a4fbc0db019e034c31089f6a5cb175c2e683c709ae4b9468e836519d14b9e95c925d250e44649728d1d05e6189c1aa4ec98bae17341e384d7013a069c9728d5906ca3482683c0d7019e070c00184232572467400591d717b2497403380c91b7606940ed92ef25ce199439686c90cc61cfc352834301b6034c31091c31d924be498192fb1bee0a148928d0725e611526fbc42300064ae48ce827704f608547078e090aea37da764c00317b2108c95c919d23ae070c033925d019236ec0d2803f26160ffc1fe81631d914c2e2118003257246748eb81c300ce2f6492e912ca5df175c2e683c709ae39346b483651c8d470e2ec85cd2232058418a4dbba3ae2f64001842301b6035c06992cd0872494c1c48da2834b108c00192b9233a475c0e1806717b2497406486670e3a1bec0d28e4d1b76391c292c6270a4906960d2842300064ae48ce91d70386019c5ec925d0192198c39f86a50d060cb40c58017002a041c13b828525de0ffc1fe8ec91afe05440828d4e9b77108c00192b9233a475c0e1806717b2497406486610e7a1b8406d80d31c820ff4723850d1c7e11fc6a1c43b086906962118003257246748eb81c300ce2f6492e80c90cc61cfc35286830016033c06b80d3033e06946dd876523420cb49738191002a041413b8d43050a017405951a19b86068469a4dbb834a067c2118003257246748eb81c300ce2f6492e80c90cc61cfc3528683019e034c8e1832d234206446dd8017002a4be413b828501664bbc1fe8d10a387067c2118003257246748eb81c300ce2f6492e80c90cc21cf4324800b1c82370c1fe81a319f64a1c6f5804300f906960cf842300064ae48ce91d70386019c5ec925d0192198c39f86a500160ae40c291a11b760694003804319ca37ac67a91c304ed06962118003257246748eb81c300ce2f6492e80c90cc21cf432481a51bb20ff403e53039ad233a46b1912515bb085456e52fd80ce04d26ddc1a31b8636ec10a828f04ed4bee06d80cf01a610d405a8d0d0a1a345a97cc00325722f6492e91d70016108c8ce81c3019e035c030805919f64b9c68352f3871210e28d0c003078e035c2ea85cd04324682977c4230006) (q (ReplayFast.packedGroup 6 0x463c1418e2b04360acc49f8e08a2cf03ac0708cfe85130a2413b442d886a10ec8b34189885a03220c3c6e1090102e613386a8804f000c31081890b3e009c04d8435030e10e2013c1890b3e009c05c850d00061884744835d0b6a45945ec852f0f7d2f66877836d22b1062601380b9031214340e8808f000618842e685d708b611d42398ea71d12494c75c836109ae449407682f3020e130490b8b59054a14bc8b28e56831314340e8808f000606242cf8bd90136475c21c8e39005a0d7487785b497b3000c7448eb91c7e0d7407684610132463c13f8e1f05a6395c133923a8313023c0bf862101aa116c2398e891d7238fc076918f0506387c10d8dfd04ca48ec72b92c922ca34346ea81bd0346204a05cc0030c4202e404d8473086a10e42cf8187805a0e2493080dc8173061c15792410a1a0744013808f00ce449475c810701da118406486610cc6199439e873f0e5a1b8434186a50d921a640c580b90b3e16842d1855923863a9c9838e1f05ee085c12a40b99d72118407680d501b2034423a8ea707fa2f6405c8276830f14340e8808f030e062404d8473005a10e2572c28b15c9490603880030c42490404d8473086a10e406e859f071249869308458a483143476151c388c203b48c1c3fd0909454e002807c97b3019c1088019042e0f4c8c18e1e8173067c310828517b202cc05c805d08a12f6675c84611a1a027c23f41898a1a0744047818723ae2f648cb41879d7238fc2308099231e0a0c5ea82110436470a013c187030a062496680271b0a000c9208e9106c20d741798363253237848a98e7ca5cb168c166527d805a0372013c027235f026c23984350c4210e41c48459005a49f2891c2871d0128168cb8e411ad211ac1fe8a04804f009c28692cd0312061400191251d120d841ae82f306c64a646ea91531ce5009e286832d235e00ac013802d01b20a0c89152cd8312061c96692411d2248a473e5241811e0cb47238099231e475c1418e2b1d7e084410d82b31c1209940218ecd00ce03b422e86a90192156433185a10e7e11d431992411d5d4b3603891af0a1a494c04d8473086a188421c838908b201c493ec0030b3e0374930c0f90b69494e74492291ce546be2868187011e0cb48d781a50132463c14182110436470c8ebc099050600e42398438a387019c7538eb91c3e37f423a80ed08c20acc13285a10ab21aa28d7c32d030e2f665ec846b0a1a023c001862117aa026c239843508720e2422c80f701b92f560338e3f1d7202648c780ed17a9449e2b785a097b311ac286808f000618845ec809b08e610d421c843b00720e2422c912722ce0a0c7205167811e03b41fe9166a24f0aa406e828301f238ca5ecc0671baa38fc75c80e90132463c5eac28307fa387c10d82b31bfa24fe0648265008610b6332922500fd108e95c8e4083073b8c2608d8a830313045ab40038006002e0768ed08007000c21180db0302002c6d390e5260e4b32005c1810846000c95c919d0386036c03381830016076c0ee8df7127e0324331873f0d061a9436a917f260e10b40c68bd917a910b68bf90e523863a5c8d7842c9d2f362c8938e96a38735a48d7c107066a06428bfcd791c7a3a1c893c107065a06425ecc18d031e041c1968d708d67002403e442d9ae235ec3ed92a48017000c95c842d17b2036c0c08df71dce0ac400591871c6d10b65ec80030016060449f818308464ae48ce81c300ce0324216918703c63b9c2118003257246740e180670192198c39f86d503061acc89390e522fe005c08392a51af545fe89386b321ca108c00192b9233a070c03380c90cca1cb433c86630e7e1b54330873d0c92060c6b792fd097245fc9528e72a2ff036c06b806706fe00241f483f300f9449e0c08e6e8d67000c31ad2b91c6d10b6333871d0df6198c39f86d50d4a1a0c8ce81c3085a063c0c6801704f60cb47438e9721ca4a94744427b8cce1c7437d827a885b070c06780d3033e09ec31a86b31d0e373487281a103463a2469f8d050aea0164216843b01691ace19686b316da2d9c8728627260918d66f38e97224e0cb41428191002a09da13dce391c8e149472641838302108c00192b9233a070c06d80d701a6019c0c181db03ba162c6fb81a5127e0cb406486630cce1cfc38e86830d4a1afc5ec863521ca3a14892827b020e062a13dc32d04f63afc313833b06a109ee1968575068209ea892cd850a1a35ea742cee30a1a448231ad2b9034a0cb475a8eaf0a1a189c753835508720bcc31a4e3b9b1611a46bd4df79bee0abc1588e87260e3a5a6fbd2b91c7238f4983925c9aeb11747694d078e5a18da56ed25d22fd1ace0cf8dd10342068c6a38d0b250e449456e8dfa830706042118003257246740e18067034a24fc35981e51aea3b9c15880c90cc2199439e872d0d1619e40c18d071b0a3a146f04d078306000c95c8181034a108c3598d751dce0ac449f919d0386143468390e51baa46bc6bd4d078302108c00192b9233a070c6e891af1af1060e2118003257246740c0893f0386019c0d286b31aea3b9c15880c90cc61cfc352819f030a060c6838eae830706140cf842300064ae48ce800b030224fc0e18067034a1acc6ba8ee705620324332872d0cf21b24331873f0d4a14340c190e51baa35ec0d081a31a9634349439125050a37da0c1c183030a) (ReplayFast.packedGroup 6 0x3aaa3e8c46508be3ae2318c2a90566384a2ccc0671c3a38f472a80990506099c108824e85b7041c17b921685833b8c16d82b108da023c03382170582156c35482671cbd165e7158ee30baa1734757857106ab156c5c042db9c562f6c10642c1800649041ae40279dc2009c3e882c10c620b6c1aa80e901da3a2c5ae820c86ab0b0401387d10c620b6c77382b12602074404780670192198433286690e7a1cb437e86e10d921c7c1aa820d1ca2162c74585938b2616942cc859686ab009c980808f03a20b043e8863105b63b9c15880670192199439686c90cc21cf4370832b06aa4394310927d171a36ec2ccc3fd083210b62c0848488330ff404d842c86ab3a2c1a8d1871ced0b6e0e8808f065a439416d80ed1da6189c1a880ed01c2026c0398d1101d2376487280770ab2096c498803900f210dc59f844d083205bc73b43518baa17342b58b8685b70abc137930100ce032433086650cce1cf4396871d0dc21b2435f82db0b32189c1a88b910b620d5472d4b91971a439404d93010b622e442c085a51caa0ff4216c42d2599166698082af00ce0324333871d0d7e199439686c90cc21cf437090e51d6a399476985930b620d441aacb91058624c216dd30100ce032433486fd0e3e199c38e86bf00e6460c313835506a20bcc1b191e700e616642d182df01f2446415082daa3074c0403380c90cce1c7435f86650e5a1b24330873d0dc201cc8728eb51da6164c1aa835105e60d8c8c191e78ab2097a8c1c0670192199439686c90cc21cf4370809b259a470c1bf85a30872238e06882de8c63238c31880e901d603b47458e5b16bb45946ec46318582009c4718ee7056217343e890e50baa15c498081d1011e019c06486610cca1cf439686e1230618c45ae8ee723ce156c1958b86a3cf488470c4b5d8d321b242c98b5c8c633b9c7438e1d0c6239528c1c0272602023c0e882c111c63b9c15880670192199439686990d92198439e86e10b9a1f4487285d50ae218848f3927d06562e1c5c68581230636ee74391651b7549f687280030b263a1c1ae836d1cdd479e7558b5d8562000c0338e231d16085c2ad836105e60952471c0270b9a1f4487285d50ae20b040e8808f065a0abc5ae8627170e238c07692f891c7189c980806701921984333873d0e3a1b8435f88e306a947761c480f908b1238e31385cd21ca17542b88b872602238c2ad91dd1c45238e4718e1ca3bb2e342c0918296bb2d740768ed296bb38c415785cd21ca17542b8930100ce032433086650cce1cf4396871d0dc21b2435f90e51d6a4c045ae85931da5383e93e84388b27019c1fe859296bb2e1c1aa88e3849224c22c9c09b0a3a0f44216c47f06fe10ec21b42c18fa24394013930103a2023c00185cd0bae10b477382c12572069471c836106ba083470782f3061e0d8c8b28d6909ae370c08384c12532485c0c28b5d0b262d7a160d1dd004e3b9c3e880031c1e0b0432e82ab056a0d74709836d1c2d0b0604d8283007210dc21d821b04fe0a142e690e50baa15c498081d1011e019c06486610e7a1954370916b0582113496480b10b62238c97991e709064be6711855b1d554bce2c1858723d2061446a51dd885a1f4487280272602074404780671c9a384471c82b51c1e477433c800306c20bcc7278d69245238da471c62108b216c405888e3030a2e345c38581172133d60338e311d6a39947528267008a0fe403f442d8fa2009c7078cf52572069495c925d0136390497380d108594b9e95c8e412602023c0e8806724ba0324333871d0d7e3934313832923ae16c49798e32a3af4ae492e835106c645562d682de9c1f03ac07080ed1c82396c9648d1099eb009c1a1865d0b9a1f4487285d50ae2026c98081d1011e019c06486610e7a1954707862722aa09fc14182850072086c21b843b19ea06145c68b870b022e442d892c9058245ae01f80a499eb10ec14280670192198439e86550b9a17542b880a705824b2405885b111c7238c470858111b50b066888cf91a1633d41fe855b04ca0b028aac627004e17343e890e50baa15c40d28e110ab60ca45c34e0f8136023c726827f05060a1401c821b086e383c21d916b0086029468e512b9d8a17542e6912a8c63099c318512b8ae248045c347d18a1a3ae407680271d8a4c040e8808f0006019c8aa912b1c7e0ac406486630cca199c39f872d0e3a1a9433c86990d7e4b9c03987d11d120d8417991d68fa33ae4762832d0c4e1f4406e92ef01fe16c472b92f38b4a2e42977c6211b754b9e15880031c3e4b9c744836106ba0bcc97552e79c3e085c15881d1011e0cb4313827706720d42895c0670132463c1418e1f005600e4108821b056a37f4064826500861984354873d0ab244ac90051558a1a3ae407680271d8a4c040e8808f0006019c0688477078e455471f82b101921994333872d0e3a1a6435f92e70b160d841ae82f325d6387c1828e72a5d7019c89a82671ce60db472b52e78a1a3b141588eb903a20cb4313835106c616b45c885a505be395a972c1551ce5455606a80270a1a3b1498081d1011e019c8c782831c3e086c15a8dfd019209940219154a1c3099c16690e12269009e0138ee0a4c31174033838524c14b36033926187fa0f4a34ad1350d2a18fc929c73d0ab21ab4972859ca4830db473e51d7861e4aa4892493f80ce))))) (q (q (q (ReplayFast.packedGroup 6 0x6412a47fd9dce38642ea85cd078e156c2b887fd0ffe037268dc45b224e2fbe872919b1d992f6e169827e900b068c94043cf879e3b42359c09901b9149e04d8434879f0f3c32f85271d29197e230845d07b9149e0e7865f079e009c047800300ce2fbc32e80c90cce1c7437d88050a4e38ac2928e308a4f439404781cf00ce0324331873f0daa009c35984070a4e346c1968b6d23f6073c04780270cc61cfc3418e271d2e055c76e452787e601d404781cf00ce0324333871d0df6198c39f8683004e0dfc00b801907d60fa40c8855909720cb435482db17b6099429392e11dae05746c246b38cc61cfc34186610e7a19240e78027011e019c3598dfb25e30cb48a9d153032147ee9528ec89bf7439468dc6670e3a1bec331873f0daa073c013808f1bf62f6a402c5d50b9a3abc75a85710c4e31a45b68c6d100a16041968c6f1c1a38f25f7c003224e167c2d0807521ca15647068bef1c5e073c013808f0006019c15980c90cc61cfc36a8ec31c9610ac21f832d1a361edc07c80dca277019c06486610e7a192403f80070d512fbe5f78e2e9c1b026413f8d3185aa03725f7c019039e023c03382b301921aa433182650e7e3b0c70686830d4a1f6c978465f879e009c047806708b6197c7488e8703a2439423a8e890cba3b9c06486630e7e1a0c36a8bef002e064419a818c97df4a942158e39087e4b24682465f88b60f3c013808f00ce073c32f865d0192198c333873f0e3a1b5437d8d3121ca3a645f78dfb065a4a945b68ec98c4e3afa6fdc5251d7e391c21592c9087e345a5f7c3cf00ce009c32f845b011e073c32e80c91d3234c400186630e7e1a0c333871d0df637ec5f7840707e61994396869901b218841bf8017003206441968ec909720fb42ac824f04aa0994179834b068a4b842c483730a5e3182764c1cf08b60b6c2938d851dae131c0ab931a9d33198c39f86a50d06073c047912117b61f6c74c4dfb9c5638c456fc62715bd2fbe87286630e7e1b5401386b31d3237ec3138c6d17de0f8463485810b5a31ba6fdc1cf08b60354013808f1bf53a66331873f0daa1a0c0e7845b01a20354013808f22422f6c215832d087610f421f818f1d4a34740cf805d016937ee49f8ebf254a391a293c6270a4d1ace330873d0c921aca698c0271d5e387475a862716da0cb471e92b31bf609944b5465f839e116c06a808f08e611d47538e1d0566032433086630e7a1cfc32a86830d4a1b5432f842b00121f6c71e92c904fe342c14280a48cbf0acc06880d5011e10ec21e843f1d32342c964805d1c7a44ec05b43cf804e023c03385d50b9a0f1c22f83fd0cbe449c32e8571079e3a4470c8ee703a2156c0648c6918ca19842c1873d085b1b8424243cf878e197c893865d07fa117c047800300ce073c06486650e5a1b24698842d01fe0f3c707c09b1c1d0f3e332872d0d92198c39f86d50b9a0f1c2ea857108be009c04783cf259a3b9c900855b08564a9421f842f9c224b2467c43cf870a0f3c75f8ec50c4e31a2216c45f07fa0f1c89386650e5a1b24331873f0daa198439e86e10c92009c713842d013610d421c843b06fe12048fd92cc885b0ff422f83c7004e023c35992cd240210b42174e278c4214bc0138ea117b534c61e383d107aa0dfc1c290c724023b1232fc65f1d29339636386c90e7e1cb436a86650856032421f82ad17ab34149648e388cbf0ff422f82b9011e019c0e7865f0cba032433086630cca1cf439f872d0c921a0c3648bd50972389c672814b00fa002402092cd1ab2156c6984ce581b2009c0bf800300ce18842ec85cd26320524189814f00fa06ec0218ce49c4f023c0e780670192199c38e86fb0cc61cfc34180d5004e05fc7648183127e4acc14184c11ac608446dd8d6697ab199439686c90cc21cf432483fd08be2e6e033930e8cbf073c22f808f00ce2e6c32f8bd501920acc71584c10976359c0ab8e2697ab11cc1fe845f0cc2198c332873d0e7e1cb437086830d924c5c96686cf8ab216742d184848cbf11cc0e780d507fa117c04780672642032415782b317aa38441c292c904fe0f4467c82850d9e10fc32f916aa643019c33186650e7e1cb434186c9262e0f425cdc473039e117c013808f00ce18842978b9b01920abc1598bd51c224b2422a8cf9263f10fc6084b9b88e603641fe845f078e009c001806700ee17642e686630cca1cfc39686830d924c5c1e884b9263a4c6498d8149083a0c4c18e8b3317de0d1c5cd531d9dc213046c4531b81b217642e69319029205741895319839e03540478035020204241418191031a0cb48d05317839e009c0478017070a06441968bd4a62303248db8134a61f01f400483d0a61b05fc0e291951b9a4c2e18783609707117c2cf85a10b4615645c15305a2ca3a2a863c09b08712e0e1ea90c7090926062d18b8d0b0e2e0a4bdc97b130216344c24b83a3d22e0a981c2ab056a384a8ecc06700ee38cc70882670ab647625a3c621013a10fc22a8b49169616345a352f980e6037293ecd1125923902920ce4d25923472893c5d50b9a449a437c6830d4a21ba8f3c463248644828c1c40308fd0b6e0e7808f05b5451e1a082768d67019c359486f865a0abc0e7808f10dd36ee033855b04ca1aa25edc6610e7a19247268099231e38c497b91a49723099c17b91468fa31f447538b5d88ba) (ReplayFast.packedGroup 6 0x10dc21d844d0902169467a46c5878e17342ea85710b62476472646959c2637b473282131b7506261fe80190006019c0c480c303a24c3c7158e5f06ba0d84133836305e60b3c34a8e46859f0354141827f04220a148bb41898032023c001806703120d8417982cf1c56397c13382a7019248dc49f42cf80320b3c13786c50d9f469c1568e128d8b0b3c001818906c20bcc1ae8473011e019c06486650e5a1a6435892eb1c3d1ac604780670c9b0324332872d0d92198439e86e107fa1b3c93042cf800606241ae836308e603541fe8019011e019c3bc828304fe084410d8285127e27c41538e1f1bd2010c134807f0c92193439e872d0d8a1ac493082cf1a37156492a49f18032023c0338e131cae37b41c2804304ca01fc324873d0d8a18bc1e8801b098212ec0828d6b1cba054469b493f81aa0ff4001835d06c61de413f828508e6019c06486650e5a1b2434c893f230244c42ac826724c2387a49fc00306c20bcc06a8e131bda09948e3477980ce38cc70882a704ce032489d92530cc1062606a83fd0032009c04781891c56397c7488267127e391c130c32d124d062623980d507fa006404780670ef20984141821b13e238647288df3054e099c021818893e3006404780670c62201e0648d1b0ab220062da859c8ef311cc1fe8019011e019c98a91b50191098623980d10032009c047800300ce38cc71c8e110552099c064913b0cc2198c99085590e7a1cfc25c84c10976167432486ad0d0635a472285a300fe0b2498d803f00820a1467d919f1a69006600c826108b60f3c8e792f51d2d0b062358ecc84c3006400182610582073c982930c8c6b0cb43138b6c8b2b3b4c1a8c4751d550b06130801906a2098400c92b9004e019c0478e8b228e3902130c019000609840e7930d22ca4c3a130c2610c6a00640018361061e0bcc1ae918722ca0b0495c80270c4247ec2978ee716c2167c5ec82d3100209cc3bc4261858200641308595100e3a4495c8027123f3abc7238ee321ca0cb448f8ebe900f4c1c7574595811e019c160801904c237dc06492b9004e27c4403859493e30b044f8801884c33b841608019257201cc013808f00ce3a6456e80c90cc61cfc36a88071c723b9c9528e8901360982403c2c100324ae4039802702fe000c71380ff01ba1edc4038627259d389e333871d0df6009c2928e269d330ff41608019257201cc013808f0006019c310859f0b463a648628dcd01fe037404a809b1a0a115474487e1887e1f82862d28121893a6600c82c10b4215642cf85a3257201cc013808f0006019c74c80ff01ba026c3db88071a360d340644e9987fa009c04780670c4214bc24287fb23610b0600c92b900063a641a1916506c2461c98682f3061e0b044a08ee723f7023c0338e3705620324332872d0cf24aa46b7494188ea39ba160ce990032000c1b0830f068645949869187257247ec773894105814a961c292a482770f4400b8385027635ea31ac019230e18d2160c2c11c8d25061fe83c7004e023c03385cd0bae310426b82b10192199439686c912824bc28fdce990032461c73e8e990032000c1b0830f22ca18842978343261a4ae4013808f00ce31048fd80c916c209d462e51fb88e63a6400c800306c20c3c1a19165261a019c332872d0cf247ec6bd810725cf130409a51fb8cca1cb436486630e7e1b541fe8e990032000c1b0830f06ba034406a8073004e023c033838524c20f442158559098210ec21f859d25d233a416980b69883175c2e683c709ae18842978d690982310274cd30f25ce006495c91fb004e3a642cace391d0e3b9c87285951d113a6600c92b923f62b74047806701924b9c0138e9915be391c1968b6716da160c2d68b68a5cf4c3c00c92b923f62b749738e9100324ae48fd8add011e019c06486670e3a1afc332872d0d92198c39f86a50d064b9c0688073004e4c5c1968191002e005496682770ab20a149765317a572391a973c3fd23f60064013808f0006019c06486650e5a1b249738ee726324c5c7345319878e17342eb84d71ae21304978cc4507aa163462552e7811e019c06486630e7e1a0c330873d0c920ff4068802725e24b9c00c531780e60c2412c825f006a15640a484b907a947ee00c92b9004e023c0338475261e47ec7438e3d228f0cb415780c90cc61cfc34186a5031e064400a9146a61f073c0e88e90a50318840f3852f250147ee23980192572023c03391fb0192392c1578e94a5c337341578dc2a5032d846308c5d04ea0d3471c51fb87fa46d6330873d0dc21b3c68dc6650e5a1b24331873f0d06498496693171d11006600c83cf1a363a5e9808ecc879f117c32f401980320f3c001835d22ca009c310852f18c231743fd8bd90b3e317c2c18ee680330f3c8b2914b079e0064773800306ba0db470b919b00060d741b18e96a337000c1ae836d22ca372274bc08f00ce0ad48ae4dfb8c4214bc6308c5d0b1a316a00cc003079e0d741b680191ced340e8da80c880330f3c8b2914b08ea000c1ae836d1cde0f3c001835d06da006470b47ff855a44d200cc3cf08e60354001835d06da023c00c82ad1a0639cc1c287ff24c1340e2ac859d05a609fc72547ff80060d741b68027011e1b1c39f86d5085610fc71b92c91a0500661fe800306c20bcc03380c90cc2199439e872d0dc21b2434c86cf259a)) (q (ReplayFast.packedGroup 6 0x156c632407982aa0c6a013c00901da038407580271cb63a2c93e832d124e0024013862100f22ccc5b085050a55062603390e080330da45904009803200240c48bef1d55062600c8009058104ee34d85888177116c92140198032009c05d818906a23b9c10686c504a204ec03380770baa1734493896b12ce163413985750b0625948f990e50ae10b3e0338267059d0d460c480bb00120064001836104a20a9421182f3011e388c18792431afe0d447668107039a2172211c0bb04a20a94001818906c20bcc004808f00ce099c89a869d0dfa19a406481d11d9909460c480bb0012000c1b082f306ba0d8c0338e410132463c89f82831c460a141088267054e45da0c4c0091d16062412880090032009c1968b6d16ce16c44038ed28313062495c80091c8109460048251011e019c05d801903124ae41b380c90cc61cfc352868308463a2c0048019004e023c19687b70322063c00a8105033e09dc142828b050e353c6888e012486017c06880b285b717542e6856c859b026406486610e7a1ab468186a905e6084434d8281050a0b1a144c281050a44ba128c1cf1d15062612880bb0012009c71181891d15094605d80091c46390474582b301320a0c13f81cf04220a141284009879e0022130c32d05ee2b3a0c4c26704c1002600c8027051216c40048ee7017616944b4813b84ce488205dc0191cc5002600c82890b6204ec01385250d624c3c144865d0a4a00642d8813b004e023c03380091dce38644f885a51c9e099c04c8559225e1aa4142924c80130a2432e808f00ce0324330873d0d5a149400c85b1004e00242d2869518de2da41a382cd04ce38aa004c18901320a2432e808f00ce0324330873d0c92009c09d80190b6214942cc8075128244847188267001201fc1f9840708063b74752838707d212e426382db1b15002604780670192198c39f86d50d06009c01e8009000a001c01f842b031a094468e843b033e0a1405d4189851219740c485249283149400c82890b6204ec01389410d634ae456e89f1039e1ac24f8cee71d0e38e42d290e51b751ac604780670192198c39f86d50d4a1a0c330873d0c924ae400c82890b6204ec013817f123e2b7c8908e4d259e1f6c3588cf492834c3c013813b051200642d885250b32439432e80d5011e019c4a08ee71c323a242d2826718d644bc2ba828504fe38e24a0c027051200642d880d503120a0c13f8211050a094471886951c5509460478067019219943968699004e099c89882510499062604780670192198c39f86d50d4a1a0c330873d0c92006414485b10276009c0bf891f0d2a448472692cf0fb60624358cb6908f610aa34ac5a50c4e31ba2ccc5d50b9a3ad42b88e4e8a4b00641448e511cca397c0e7808f00ce0adc06486670e3a1bec0138524851304ec00c800305120d842cc9243060a25022ccc0190d2a490c001836105e6023c03384751c3a3abc13382a703a248ec06492371c790a2609d8019004e023c03386b10b324ae4921836708ea4c3c7438e3d01920cb4331873f0d061a940c880150511166600c85b50b31200e394870e8b3304ec358859f0032009c047806701aa11d49878e1d1d0e0acc13380c90cc2199439e872d0d5a1a642cc85590b3a168c89782cd050a1a6c13f82f3226a38f22ccce1d00ce47342cc46b180321a5672a8475248504ee00c80270baa17341e38ded0b6204ec1068ee70ae2393c3bc8e130ab647d4632413ba61e37b435892b915ba009c00c85b113e204ec1fe808f00ce032433086630e7a1cfc37086d50d2a3b9c71c85a5254a200c2408d431d111a566f686b125722b7404780670192198c39f86a50d06198439e8649004e00642d889f107fa1a541968cf48d6300646f685b1078e009c04780670baa173432e85710d6203240e78ee71c9e3942358c3c70b9a17542b885b107fa198439e86491c4e1ac4727c5a50ef11ac603386b11c61389e1e385cd0baa15c47288e131cca397c6fbc6270ab631a26f6c0190276490a358c26701050626013808f00ce454a09dc019031204ec106930f0d6136ee744857518d51ac6013801903124ae409d820d0b6227c456e83fd011e019c06486610cc61cf439f86490d061a94358832b19eb009c047806703222da4002801500fe0afc13b49f1a57639945b38b6d100f160c5b446b18b6238e471986959c9a16949488c6e82770624001813b261e4c2c8d6413b88e6062495c83fd078e0064013800300ce17342eb869506c20bcc182830f09ae201c09d82a5127e311413a8b5682770ff404780670192199439686c90cf204ec73e86b125a124fe72f84c11ad5201e1e38e471c7e35a41c28e4f098219fc96583d08d2b11cc00c808f00ce1a5498a88068d2b11cc0c492b90032023c0338e391c660aa44034189878e006401385d50b9a06242d885710d2a074477387790b4a397a3bccc6f18d61634633469580320624362808f0006019c06486950cca1cb434c877906c23b9c179923924411de600c81890d8a1a5413783fd004e1de44f8893f1c5527c61e385cd0baa15c470992bb1cca156c5b2477980321b140138779127e386431a8e30927f023c133913b0ab63b9a3bcce510c6a3992362d3031dcd1a5600c80d502fe0ff40c486c504fe0a0c10d82a300720f1c04780670192198439e86490dc21a5423b83fd078e) (q (ReplayFast.packedGroup 6 0x19741a680030b2a03b41e391a3001236dc6cb8da90ab6009a2cac6210b31162600492b4869b0024135834d0b124ae456f85951c8215d431c4adf81b20b044f880d50006067401a825b0baa17341e3856a940b35a494c8dc293e300246d6458980120d341a880d50582000c32e85891b5a44cc0ce803502020a0c906800b13e116262e682c10baa0f1c2b8834d0012175c7698dad1c463b342ad91330c4e35fc26b84c118ad14962e685d5078e15c472386d50b110d3622d80d901aa0b04004800300ce03b41a68351140a4ae492e85252266067401a810115be108487291971af202440648b3384b21994179921c95bf4ae4004826b1c963b9c2ba8ec2940b00241a6835105821974076845b01aa000c03385252266067401a8101050627c421090e5232e38746bc809105ee46ca4f8c45b001209ac033896701220324332872d0cf225a42ba8e1f0cbe35ea4b4c0671b16197c718496788b6035403384c71c2235a404982f7019246dc919452581da116c06a800904d6019c6d38db721ca49146d492b3259209fc0498d9319da0a140648043087e47bc052447787fa03b422d80d500ce009c2638d4b01220104896434d8582149431e80d901aa000c0ce803504b615641e3847700120d4406a80030a4a067401a828324ba03b422d8067069a03540018525033a00d4141925d01da116c0048351004e44cc0808a051c8d21760e98d8b1af6201e2ba8d688cbf0bdc099463da26617642e6831b078e0354001819d006a0a0c080803701da116c004835108ee10dc21d865f0c791b5e6f3917b1a3918f60048351078e17342ea857124ba019c7718e471c563614048855b042e0bdc31e8b108cbf49741fe80ed00ce197c36a80910dad1b56726855b1c21197e1e385cd0baa15c492e80ed00ce16241a6c091069916267268e111ad2189c17b8b108a4b03b422d80d10012019c6db82b708324ae48ce8d9906a236c406486270cce1c7435f832723ad10660048db71b2e156c1e385cd0baa15c415b80ed08b6019c1a884771b62189c406834d81921984332873d0e5a1b84364841885830024001862100160b046d08e8b012e456c0ce802902161494004926b1b424924033845b08e611d47448e911d0e0e1436a42c18012000c310834d0cbe0d341608009100e162442e859f0012000c039930725f243bc6d380ff05aa066242ec34d0b3e0b0400480030bb21734893807521de04ec18d91331b6916262cf83c708be0ff42c49126900f188404b8095013633b422a87e11b5116260048351257201cc2d1800b0006019c97c90ef01fe0b540cc911c869b0b040058009000617342eb80d508b611cc23a83510b12201c6d68ecd1d7244cc0ce80931afe135c08084c118962d5c1a6885c8b1300241a8847508b6036406a800b0006019c2c48da701220abc899819d019235e408086650e5a19e4099896905ee3872403c00906a211d4239845b01aa0b0400580030b9a175c40384c71b523afc04882af226606746bd84d7020213046258b5710bb0d2c90b4807900e4ae4004835108b6036406a800b0006019c2149133033a00d4080825b0ab2498401386cb055e1c747238d690cf64b9a403c00906a211cc22d80d50016000c4038e1f098e36a475f82b301222172403c00906a2116c06a8003085244cc0ce80350506201c157896585663842403c38501260ff400580670192199439686c9263a0f42214c0091b690b060058009000618841608da11d16025c8ad819d0052042c292800924d63684924826b00ce116c23984751d123a444038e868583002c00480030c4210a4160865f9b5a166604b915b033a00a4085852592ca0372160c00b085200240018621058214949838da7012e456c0ce92f902162592292c00b0852449c87282c10b3e149415780910012019c1a8865f0192198439e86e11d86168c005800904d6109486842c1801610a42cf85a30a4a0abc048800900ce117c1fe835101920b04330873d0dc2470c2408db11d7e10ec04b8434885300241a8847508e6116c06c80d50a4a0abc048800300ce0324332872d0cf210a44b489671b5a3b34899819d0b3235fa4b4c0090006019c6d39133033a35e401a810123f204ca4b3c0090006019c1608da91d7e44cc0ce8d7b0b33040497344298a4a0244157800906a2116c03380c90cc61cfc319847508e6035421489410b323ae2214c091001209ac00180671b4e3874753819d042e10a4080810b003601046a3494180120d44239845b01aa000c1608da91d7e387c42ed133033a35ec080864185ee2172292c009000618843208525257239046cc83cf012e456c0ce810b12824be44b2c0f901fe07024a0c0091b3244cc6b48097000606740858d35008209ac033847308ea131c7238589100f10a436ac3fd098201f41e886b1a2d21922211c0090006368471c8097084514960018525224e167c03a8e0d1c951496320800901aa11cc23a85250b12131c1a882b30b31190607080ed24f9166622d82c11da1162600480031b4e108c71e45258012000c6cb84231c21131e00480031b5238fc211d1c903390b06004826b084a0b021a8c1d303ae36148998db08583024c1fe8067004e03242ac86610b3a1cf42d18186804f019c049864124c1002600480eb01da396c013800901d2466a128ce191dce17542e685711d0e) (ReplayFast.packedGroup 6 0x119c7484007804e0024003801125720d9c05c835121ca026c21080090006019c14491212382369c8cb80eb033a024401b8439086e116c21d80c91d5619842d2873d0dc2120a144d0e50136000c03385cd0bae0d34144915b033a10d401b8101021610e421b845b0876135c1b2841908ee0324048808d1ad2391c67d917b0fdd11de03386610cca1cf439686e10cf211dc6bf92e71d9911de1fe85a5090110660338e4d1ab23b4c048804124f10d960cf800904d6397c6b5893f1a6e38cc7328e5b0c4e0d94020809107fa09cc69689ed016233fa144c00900ce0a221a6c00900ce44cc144cd9b233a36dc075846d0192198433286690e7a1cb437e86e10d921c7c0048db708da366c0758dad0b6236c42c98694817311cc921401180120d440138631000e43942108009002247046d38e1d01d644cc4064011804e001c8d790e50136000c2ec85cd0bae0044899819d063600dc21c863d1afe388c7698ecd09ae0bdc31384c115fd004631891af084200240338db71b36365c8a0846d01d6099c05c90c70712368c1fc913b0c7e004412740b9801210646d64007801209ac1a6800725721624899885d069a001c95c8589012e000c0ce8101006a009c21a913324ba02e403382891af638fc04884770192116c8f38eb888ef01cc164c06716650a261a680072572162404b8003033a040401a8027086a44cc92e806701260a2414b80c88513002413592b900e6019c332872d0cf23b9c2ba91f92465001e0048351004e0d3405c865d051210d489980070c9a4702003c34d0cba009c05c8289226617642e6831b08ee001c14bc4691ae9001e92882850126025c001819d0202456c0cf84352266019c06486610cca1cf439686550c9219e44b48599000e4bfc0508cf900f60a5c91e40078126019c06486650e5a1a64330873d0d5a1954142800904d6099c16491310b021a6c3548253084a001c10982f7014a358c14b8ce88b33019c6b5865f1c2511de4c28ee6851300246db85891b3636a46d38d97012611a41a8826701d60264004826b00ce032433086650e7a1cb4324869908ee356c17b8d03049a1604108828888ef099c075800908ee04249028d2488ef01d404c800900ce4bdc03d8d93007a011410d803b070e368a05cc34d004e002413580b925721624899843510ba49742c48097000606740809133078e468c004826b00ce11dc04980c90cca1cb433c85250b3215d40c181348b33019c9738e468a4b201c6c5447780ce38fc6bd8ebf01221304988442d9cae38cc2ba8e64817300241a8834d0cba009c4a08097226610d4001819d02020f1c8d180670b320324332872d0cf211dc1a680270cba25048998599012e000c0ce81010bb2173418d8435078e468c05c842d24a20a1429245998bae17341e384d70baa15c40498ec51af63afc90084c10fe9149613383c70b9a17542b880670c7244c4897855b23d20d14681442d9cae49c46b5893f0126485a05cc941226610d41e391a300ce10b429285991cae024410b9201017125061e385cd0baa15c40048db71b2e156c0048d9b04ce36c4313897e901b2e446bc434d869a009c921464d9c3e2e446bd4435800603a407591c522cd10b61c28465012618c404b8003033a040489980670192198433186650e7a1cfc39686490c6619e434c842d086a11de6b39213026910d604b8003033a042c080913300ce085c00d80411a6e348413382f7226910b604b8003033a042c7198d35240a38421a6c0270012000c03380d501b2116c23a800b06a20d34899819d006a0404085828306ce10b472a8ea71af2351c04980c90cc2199439e872d0c9219e4902813323f23872216c02701aa000c1a6819d006a0a0c1b3810b00120d4406c842d04b6156421a4367a62a0d9c719443588ee3b42216c0d50006009c1a6819d006a0a0c0858101226600241a8800b08b6019c318896701220324330873d0c9210d42168e571c3e48146a544358016388c6a792051cb510b61c2845b004e18c400483510016019c06a8003069a067401a828322660404085896701220324332872d0d9217642e6831b22b609ac1fe847712820f442ac869b027624fc8c0837b04e6081c5b0434d80120d44005847508b6019c6cd8da91b5a369c15480930c990b0639e85a30859009e004826b0006019c16080271b4249ac7738097033a492401b834d01220ac42ba8e8921ca10e4743845b00163a2c74883fd03aa44b21a6c423004f0b040018621069a009c95c85950b12026c21a843923ba4be2013c34d0012000c013880d0136439421c8da7006e0672406c027058219741a680030b2a20324c2c097000606740809133001209ac033809308d215d47088d6905ee04cc33d871d0cce032407480e11b8645ec67d459980120d4404b8003033a040489980671c9a3b8c4b48091260219ec38e86670b320322406c00904d6000c0338da71b6e365c6d4858900ea024c23492b3259238346c98ced06a236c4109826501c2189c354858113091b5e2ba8e40804f173416085d5078e15c432e834d0012000c0338351004e108404d8439006e0dfc1c491111b4636dc6d8914107f211b431383d3101a1b24396866500160322013c34d0006009c2ca89f08c73025c001819d020244cc00483511b16060c71882f7242e166607480e10dad009e160800906a2)))) (q (q (ReplayFast.packedGroup 6 0x391c260850d15f5001e00880071b6a0b3c0a98011000e36d42148423078e00241648e890b16120e773857507bb18842978c5c85930f1c6da919d065a120c164843907b90b2619684690aea1f0c5b3850d10de378439f866305920322241c3c71d0a18842414423859e054c2e685d50ae20b3c07e862108463a2470c8e871dce1ff42ad8575170206148f188d488470cb42118ec51d9244aa211c32d084615d45c686270b2d108e771850d0845120e2978ea08853001c00882cf02a610a223bc981171110a6003919d002210a47448ebf1d8a0cb421cc62725dd10a6310852f08b600242148e911c563b8c6f08ecd00d610d607892c110dd10a62868ee70aea3172211c6351dcd0b3e0018cc5199e3384196857521862d9a003c00700060b3c0a98ca8859f001c00192e5059e054c66d42cf800e00440a9850d00061884662832d16c2055c29540079b6a004400382cf224d0d360018cdb02b239f2167c6210a5e0f1c0388003059e430c2c580fd065a1efc06e42cf8c4214bc038800316c20cb466280fd0ff60372003c0110012001c062828904f63784164c0f11d990a2675c80f11ba909ee196862104e314bc101c50d16c106260ad84cc818b3a2c0788dcc8183000c65680f119a500460018cb902a638fc0088e4d08d238440358d99001246746e180c11c9a11a4723850d04f5030606480f11c8100460018cb902a639040018cb901fa366471f8071001218846e180f1000e03742978e470a1a1fea004c009055e0ab470c400992ca38e2003c47523a2116c8ce80c9000e002400840b99ce6009e2868e7c802336d422d847523a20324331873f0d4a1a0c06882d9050a00441968e94802309dc00a821703221e8470f40098c4214bc0018379251a000c0048003065a0564005d0c316c100260ac8cc4800f199c38e86fb0cc61cfc341845b1c7238fc6cc8e3d1c8e143429184b909764c6c7224003800e00240018361060a0d7495c842900220df48bd916f00163a0493a920680170024003801100060d84187800b1ad6075472f40118852001c001836105e60d741b191650171002600380030182009c04d8011001602f406180070012000c6cb8d9b018a36641ae836105060d8c1798039059e10e2062c0110012366c6cb8267004e43946d384210016031405e80c300ce06247739141239a18fc1fe8dac8313002c05e80c3000e000c239835d06c2167c1b182f30b460622013c203004d09ae38e86728407001c00180c1a2660d741b0920306c60bcc05cc09700060674080915b033e44cc00580b9253207546f040b99abe072c6c240278022002c05e80c3000e002400180671b2e366c1338027013244fc141828506ba0d841089184804f099c0048da9001602f40618007000616246cc835d06c20d8c17981890182168c34e859f0b3a1bf423a85590d9a36b49308da68017001c013800b040609ac05c820c84d7001c013800b0406000c1b0830f05e60d741b192b901364594135915b033a0b242ca819f020211cc50282b11dcd09ae001800700160d34101c0270136000c0088203033a00dc21c845b08e61b141444203804e004487280070012019c2ea85cd1b2e369c6cd8267054e46bc773857108da156c90d876f2475009e0058007004e000c1b0830f060a0d7495c820304d6456c138841983fe0df2138c26b0006001c1b0807722ca4a6a135c00700060d74004826b0b123664152827504e2366c8b284190b3e2f6416987728833356c31085cd0bae11d46d884d70a5e4c4c6d34203800e009c0018361060a0d7403980670832025c8ad819d02020b241be820301ba116c21180c90122024c2634423800e000c1b082f300ce199439686790266001c0018361060a002493342c9812e000c0ce8101006a456c0cf800706c20c3c179835d06c64ae4039806722ca165450280d108b602448b080c90592357a20cc007004e000c1a6c361060a00246cf4027800e17642e68027069a44cc21a8365a53e493c1b68316869b03ac074800700124a146c74027800e000c2ec85cd004e0d741b0836305e60d3404b913322b606749018317033e00d4080836d05061b3c502434d800e000c1ae80091b2e0a9c58a8d9a804f000c0138097033a00d4141834d00220024135806700ee0d94773842d08da11a490c858f0b0a16448cb8267126209cc8f94365869a116c0089242869b009c144c09700060674080803522b6067c899800700ce0d741b0920305060d8c1798a050122032433086650e7a1cb4345867903d204cc6af4027802200246cd8da91b2e009c22e8dac804f099c0048da90126001c0018067019248ec3328d990e5a1a648fe83608023001c00480030bb217341ae836106da499418b40078012000c0338027000e3684728926b012e44cc0ce8435006a00dc08080111d12439421c84371d0e116c239843b08460a0c56e8ee71d2202440ea847701910046004800724d6368404b8003033a04040148035004e10d413580930022386495c8e3906ce15d47738289069a0754748434d80ce0b24064428988b611949838e868023024c004800724d6368404b8003033a042c69f915b033e009c21a92491ca24814325873f0cae00440e38dcd1d1645ec682843f0145004601380071ca200246d08097000606740858d3f086a4814324873d0cc20a9c04980670192) (ReplayFast.packedGroup 6 0x9fc169835483e70f5c05a41a58a0a14ca0c4c5d90b9a004418d8183078e001c06d80d7000618842eb81e5031207cc09d90c3034a131c196842f08a210441c3816d09a20fa20f9c0db0b3e07cc16989f68313188421a8455069a0cb421784c705ee06221a6ce411c2233ec0d2843f05ee2bba008c00701b6167c06985d90b9a076c1a692b3259209fc169801102b20c4c1aac13b0a1a3b82008c08f000632d464e8cdb19a632b40608cb100d60acc233843f00210d36003862103b614bc0c183c706aa15c41968203069915c6310852f034a2c04630834b16c111e668b8de11d9a068c21f8874801718842978003001510be56a8acf084a2b221aac143000d0946310852f1c8233ec0d2931e8307023c00381c301b6474489391a30cba060c7448e191dce3a1c92c83850ab609446b8810706aa15d471c8bd5256637cc024801b0c661cfc33186c70192472c07190da86ab036c893835484c305940dd42519c32036c8938ee71d0e156c2e685d50ae218840ed8e911b9a143412885751c722f5496481a3037a22fa0c1c5cd000e036c89385d50ae2034c2ec81831c3e3b14900826101b6449c76292010b9a17542b8862103b63afc313912b18d20cb40c28e3f11b64b240de41838bb21734217831b000e036c89381e50306131c0fb813a885f173400380db224e17640ed858b02b20c4c1bc82c9804e04ea130c31b1af60bdc5698b0d16220cb41a385831c7e2b845ed8b0e831311e409d4011809247c2003cdb51d2a023c008800701320a0c015802304fe0a1496492b304de17642e681cf03120f1c13080fd0592037418d842f1d860f762d6862108aa10d41ee858905ee38ba2c4c591162616342c08b1687bb38c417b83dc885f03f41f0808887bb3b4c9208e85087e2bba130c00304c2333a164c00701320a0c0158189006a008c2ec85cd01fa056406e831302920f7c0444261800633842348cb500d60b220c4c0110cba001c2ec85d50b9a15c40c4831b07ba387c6bd8ec524020bdc13043dd8c424b2422a8099256609fc1428283011e073c1ee85cd0baa15c48d191d1042209bc2c485930b2a10bc7118de9087e039c0248e1723e205ac6df45958c42115417b8d7f19d235e421f8b470ab60d2c60f4593a59209bc2c88595085e164c71145918b222c122cac55b1d56342c2c9c43f15ea163457b4591961a10945794589811e362c7699241234a3ad40838588830717342ea85711c5e175c2e684d70b222c1457d920f03063ad22c8c50d1dc6483c13043dda34647441ee41898022001c04c82830312162e2e685d50ae2000c65a8ce1199a430c6fb8cda8023001c04c82832592000c31085d90b9a175c22a858b08ea00446d88da71b4236a46548d971b5a33b40c4843f0636356c26b82f709822bb2008c0070b1611d431092c908aa0264141826f000617342eb8011198a3a247458bd51d223a1c0c4843f0a1a35c426b84c11819162e04c8283005638342cf4011811e0044003809904fe0a1414192c9256647443e883dd0312162c70f8d7b1d4e3ae46868ebf05660bdc083858f8982039c90b458b8b9a176418d91d1011e4b2404c8283042209fc14292b30baa10d4083858b0a1a04ec169856f0b39162e7668eaf1c12345c2c4c385009210fc07380a50036341c32c44358c4211548928d7f19d210fc5a18c1506962bba1eec0030592333a0c4c035005617642e685d702b20c4c0c481488593000c65a8cd3196232741598049087e039c122d2c50149001e0038011a61e0d446d040078006001c0088db50592091421a8cc51d123b9c2ba8e6902d60f1c2c583dc886b17642e6831b065a10d470f8d7b1d8a0bdc7648ad6886b0cb42ec85cd063610d42c48b670a4a15d417b8e308b13131c21a4585898e247c09d863506e63a0a263c50d224a0bdc7154435865a2b3c56a84298a1a108e2ba8ee2848b0b240088db5048a3a24773857506ab09442868e90848b173400885d50ae20b246da85d9000e0c6c19682451c3e35ec762920105ee2b4a122c2c9002236d42ec85cd000e0c6c004919d065a091421185cd0baa15c41aa8e310aea2b8c70b837316510d5617b8d791b1614941aa4245865a468c8e88423048a38c471184351b7d09168e8821705ee35e46af8d7f1b1614942ad80f10489108e56a85751dcd0b260088db50bb21734003831b1c7238446b48e4d05ee0b241e3832887af114420880888653391c0d282cf8c4e2c1a164c5d50b9a38f42b886d504c30ca456940119b6a001c00882c900ea0f1c23a85d90b9a0c6c310826101fa037404a8455059e3a242c58e8b0fc23412167c32d0f3a1edc3e487b5224a109417b8e1e859317642e6831b001246742eb91d1224e116c26b826105923a2470c8e871d2235c474583850982143457d8e6912b609241eb8c4319ca166c86480c48593175c2e684d7224e0cb41648423224a0b3c70f8ea71d7e0bdc2608acc884704ec1058b60859f175c2e684d7224a14347158eaf05ee2b3425f816d1dad0b2622d91d10c4214bc5b091250592041c70f8ea71d7e0a2432042c988b614348928e2b1bc23b3408382f701e246ca130c5d90b9a0c6c0018cb5194a33148618260802317642e6831b0006188465c8e391c7e38446b4806f01fa0bdc008847501ba02543d587a708aa10943d140119ad217342eb8e3d09ae)) (q (ReplayFast.packedGroup 6 0x373495c8329018a3a1c940806d0192199c38e86fb0a46130425d8d7102b63a3a005c0072572002c75f8e3f065a01e421c8ec480f3000c6678ebf0c4217342eb83290a5e4bbc5b0851d16b213340ad84d68017001c005835501fa455498792b9233a0de403c820303123784078845d0321080e766827b1c810646310852f24ba080c0c48ee31c8e0cb42ba82150f861a1c13e41898c4214bc286827b03123932005d30f000e4ae48ce800b01fa0ca41eb842f08d209dc16c8285085239dc0c880f11b91064606486630e7e1a943418e7d0a1a06447254429a57211a41eb86210a5e4c3c21480c90cc61cfc34184c683230cb495380150321131e770930f2572143409d830922fe2d841968c4084ef4ae4234842f06520f5c214827688d30abc9708e470a1a4a02217c45b08ca34ea214c6210a5e4ae42148ecd23163902214d2b901e2370c8c58de087af1884297806d1c7a0cb43dc432988ea4c1a13bc37900f24c3c95c919d0baa17142a980c90cc61cfc35286210a5e4ae41018ee10a1a25842868e4b065a085413b823116c5080e6f5918b1c1101e6039831d2231002e001800b1971001e00380791b3e000c0b58ca8800f001c03c8da11b2e18c46cd8d8f01de36a404981c900d636c48df80c90cc21cf434583691b1e03bc0f7407980f20ca4101436b800605ac662420380f2001c1018e88859f01bc02a8088840737347288e910a1a0dec310852f06d62f020c1c42f068e2bda05dc32d030502ce0018cb919a60cb42ba925e80f3080c03c8003059901e60598203000e000c03c859319b501e62ec85cd0a1a161403c813a8167080c003800306ee02cc0b58cce8167001c1bb82030176000c059921507ae10a41b1806b059e05ac00190c319b6189c4b592c324590b3e23484290c62073c047816b059d0d4e2c08c68859f000c66d92310c4e0324333871d0d7e0d4c1798155059d10a6001816b19790f5e001913884ff2c842148b288407001c1bd80bb0c62080c70f8e571baa01ac1b480ef1d7e375476281cf011e4c0431380c9178e2cbc33081850e7a1a2c0f44203800e09fc003837b0176080c0018ce1195a430c66d83690c4e2f1a101c37b04063b8213fc37b0006162c65e42038bb2173410140bb80060f5c13f80bb059b1664667427f800e131a05dc0070b2e026413f828304360a8c1eb80f7005618c40e7808f0176037423a91d10b120b340b580270b090b3604c8283043609fc1428003196a430c3bb922d059a346c89743d78b2e0264141821b04fe0a140038631039e023c1eb8e1f1cae37f46ea806b04c60da407780bb22610f5e003859707ae131e06d924287af026413f828304360a8c108802b050a02ec1bd8631039e023c31086350c7203d406e84750a5e47442638dbf07ae38aa263c08f039e18c42b886650e5a1a641bd85d90b9a18f418d813b0a1a131c7048263049918f604781cf0c6215c4332872d0d32198439e86ad0c7a15642ce85a30c7e14340ac85848c7f378470480ef04c64b8a31ec24f04c605646f84639800632d465691b9245a01ac1b491308c6b188472f850d0a5e2f045b0834718c1165e00380030166333c2cb859982d639ca2cbce3f065a395c1bd8dd506d216565908b2f0c423afc28e8b1f24c62c8a2c9c16b1cf916460b583768b13000c65e85891cbd162e2ec85cd1cbe080e28685850276056418d418f8c420a7c0de818f065a080c2c5850d1bc22b9468b458b964226e41b4828b19e1080e6e28cff1cbe068c286887a831f38cc67d8dc31c8e068c1b4850d112100660018cb9197a32b4861832d003102ce00380b3031e080c0b58e168407063c708832d000e384c1bd8dbf06d21e84590418f800e02cc101818e886b1174908420380d618c40e78203086a0cb410b85891d9a117407d808f1cbe03cc06486630e7e1a0c3528277050a47b4881819f1aa604140c544358b12391a101c621053e1154101832d0b1610d472d8ecd051614344dc458b9a2e1626286816b0b0b17642e6831306ee04ea21ac43f136a2d0c145850d1cbd080e2ec85cd19f6391c720850d087e2d0c60a834b02d60c4c577418f800e02cc318837b040603d403581cf011e0f7419682170ae2198c39f86830d4a09dc14291ed086a067c0c7818b020e44922b8c4791cb6376476680ef25bd11e622e80c901e603c46e2443581ea47921eec6210a5e38cc6e18e4707af0da42868bc08407001c1bd862108aa06f4310852f07ae0cb4101847887af18842978e3319f6370c720843f06d22e9a059c631039e023c0018cb519a632e465e806b01e6117419682170192198c39f86830d4a09dc142828b050e3274658809500b6002c88180f7194202cc082819f0315002e196800a800f001c6da434d887e36b20f9c051019e035c069862103e50ca600181e5998a05ac73440079d2a001c76141838aea4b52008c06b25b1001e2ec85cd069a0c6c0088183078e001c0f2832904de4b241eb42cf800632d46528ce12186336c17b82ce87af0f1c2ea85cd0ada0f72194c329065a16141eb43299c9a38446b482f706510f5e56a8acf0aea3a121aac0030c4233848618cdb195a18d465c92c9037a201464e434d800e076c00880cf069a05641bc9154869b1884297800319c2430c66d81898c4e3182008cec3000e036c2cf80d30bb21734008831b0312) (q (ReplayFast.packedGroup 6 0x1b2433c83d30266040c6a3432b80d20ca40c880b5241610ec33a867b0e7a1c7437086cb08fa0b3603485a10ab20ca40c892f523963b32005cd7f1abe03c400542bd812e456c0ce80b103cb00dc1e14019a26618840e0827722b6036c0058069237a482a005cd7f1b0636146bc806d09762e0a004c007012e002c0ec819d006a0a0c003800b226617642e6831b000600240f2809703b20674080915b01fe45ec0bf84d5226600640ff81ab057a02e43108455059a38fc7628d7b1d72343404881d30266118c07391bc857b025c0ce8101005205fc26a91330c42037422a845b08ea0d4413f8e3f1af63ae46868ebf1d4e02442c7427f857a04ea0d5c27f1add060e0018cc080330dcc0b5813b0006188465a8ccf194a0bdc21284550305002e003800b1d12000c66280970c4200649648283006a066c0e081651cd100660498dcd02fe49ac0e391330172002474580c508ba0324330873d0d1639a40e38003198a059469f81ab03d5005600c813a8017001c89985d90b9a0c6c03c836b0016197407e806f02fe135404b862101120fcc195925125920a0c14280350336070493f816505be168c00a8e728657001c89985d90b9a0c6c005865d06560de41ee436b80a60daa1eec07907af03f48aa436b812e188493742cd8276149421282cd03050cae03c817f09aa0594899832a86ab114405b432b9d8614940e98e4b0aea356489481030172024c292829701921994396867902660b3617b8e110aea38c205dc6690cfa032409981031a5203c46a7400b800e44cc2ec85cd063601e40bf84d5012e188400592c90506115401a819b038249fc0b2813b1ce600662128d6f04fe060a00ac0930175002e00391330bb2173418d807901fa01bc05c817f09aa18842ea85d70012002c0488015045600641bc82d902760a84923805102ee022420a8413072e11441a89127043e116c0808d8904fe04cc33d871d0cce032414482bd884a060a13fc2f71c2d060e0c18ada803301e42e285cd02e20064123c6170649006603c8165226602e41b180191c3e48bc6ea82891af6352c17b80b38206091c099401986c601e42ea85d9045603f4005809100de44cc05c817f09aa025c310801900a202241f9827f05ba02dc2d1843b08a210441d391270322087c1a881011b1202cc15e82f71b7e03c471142bd8b9a175c26b80b9026619e439686bd069e09cc4d4931d1d6509fe169925b0b39060611990bc8033188403c81710a66059407e800b012201bc89980b902fe135404b85cd0bae0a8422a827703820b740cd92bd0b46008408084d101120fcc00c827316c2109c21280b3169648fc5a04019803227cc4dc834b1355005600391330bb2173418d807901fa0024005809102fe135402a90cb07e600541bc82df05b24a3c2d182851ce602ee13b813b0172109c2128d6f03a603240598661000a1cf412286e10902344200ac0790b9a05c400a90f10649006605c8427084a006205cc06900d6359a00cc2770c42070495e80190167032433086650e7a1cb43708679090204cc17b8e22803318840e092bd1afe33a46af8d2101e2011c122401580aa432c2e285d524e6036c893859f08220b4c2a8823c801744cc71f8e111b861d8c6b48e41012601ac17b845d01e20324332872d0cf21a64099806b02020054888825501b64b6a003cdb5000e39a4003836b0015001e0058007003205ac0a985d90b9a0c5405c813a8033002c00380bb0b21001e00c832d0176001c95c8003197a02cc13f82c9124e2c8415e89b919820a7410c81808593000c861427f800e09fc1bb40b3800632f46678ce10b6202ca13fd2b9000632f40c0821919620a7414390c3137106060018329199a01cc2e685d704b20c2465290c319b6135c0c040bb801617642e682c9003209fc0a9816b062a3a0c16680bb1ce50b36164800b04fe05ac739800700e6002c16492b9003209fc2ec85cd06560b34150805102a603fc0b5831504b2084412f8089012a07fc0fb80b525f210ec22d83e107b90b3607f82dd059a0b6213fc0ff04fe4552195c16b06550b361b980ff00e617642e68153062a07dc12c825f00621a8497c42c98016000c16680070652002c07f80730bb217340c8801900f20f5c028815302d60d5418a843b04b2084416483dd801605ac15781cf000e4ae48ce81ff23da0a1495386ab0dfa1a2436c802722fe0e1421543d78c4211540b580ff257201cc2ec85cd06560a8416e83550046007c12c825b062a1a840ed80dc86ab17542e2832b0aa60ca407f80730c4217642e685d702a6022418a816d02be0964258841700720f0a195c0730bb2173488c8153062909fe001837319810066003800b00064ae465c816b1c6d002e0058e89000e4ae471c86210a5e3a44286832b16c1002e005837b000e4ae400c8e571baa38fc1b4832d0b2909ee10c823e831f04fc08d4019800e002c1bd92b900320f7413d832d1cbe37841b4827e8033001c194800b06f600640e792b906ce467492180d1031e0f741eb80510ae2198c332873f0e5a1a0c35286c90fb6200495c832907ae01cc2ac835507e602221aac19107a63aca00cd2b9003109f61f184d284ef080c6ec80e719e1080e07880e31a2106462328b5c83134ae472540798006337a005c00725724674987800b1d1238e4748850d09063a442338003198a) (ReplayFast.packedGroup 6 0x1c1b6835d22ca4b4c8ca80790012036c0498343002a15d47739127016609dc00c8d8f21b637646788165020e119c286843f0eca0032059c00706da0d748b2862104c207ca00cc0db232a02e431081bd04060594905867b0e3a199c8bc918d019100563108d991c8e14340b881650a5a06ec8d088bc8013001c1b6835d01b6459496991950172359c6ad8d5f03f636148928467002a00245e1832f16cd005600392d306da356c89291651abe188496481bd19d2068c448832f10f500260498d690a4a0ab42d08d7f0ab203c41208254800f00647398007003239a2003c0072266006400a81d90bb2173418a8009012e067401480ee8013001c0bf85d90b9a44cc00c831509aa00241bb801503b245ec31081ab08aa09fa00ac007001200640c1817f0bb21734899831509aa0ddc0598e69002a02ec95c83668177001c0048019030602cc1b5806f02fe17642e69133062a13541bb80970c4204ec213801525720664888819b019e096410c829d016e07040b380bb018a37220ccc06f01df00d412c40b3800e0dac03780192266188407780cf0112062492380b302ed0626310845481df001c1b5806f003244cc04b862122b6067408581c102ee03d404480b3882a114200cc009000e000c00c816b199e331404981d922b606b40cf917b2266000c65e8ca52462327465082a900d2074c02380b30142195c39f8663086a334a059c003050a0a2c9288cb880330024003817f0006006495c8367033249ac6628e891b9a394403481c702ca024c0778d3f020605c474780b31d220a5c0c440b3800e05fc9358dcd0012394474481c700d24ae41b380b322b50666004837b000e44cc00186210b9a175c0cc8ccf1cae37546bd836902e23af475f852d09a212f45dd41998012006495c836706f6001c0cc816502e202ec03481d3048e0a5c0628d291bba378408184bd057903162e691330bae1344310852d03a60a24077836901890a5e2339308818b01a40498097018a066c0cf915e8513397472f84bd17762d641a38c54818b01a403980350202096417980c50265091e003800925720d9c0cc80bb03a601a404b862122b606740e0810101ea0a241238297057b031409a42979bba12f46f0428980e6116c06e4247800e456c0cf800925720d9c05d81d300d2024c12380ef06d2457a123c007012e0674080803500d2024c00492b906ce44cc0bf8d37048e10b426a82f30016031633d871d0cce0312123c0730652096472a82f3127e396c07892168177024c00492b906ce0dec00391331abe35ac1b482470176119471d83291af1091e95c806d0fb235e419485248333024c8998003197a46e46528cad00d2074c1b48cdb08ce457200cc009000e44cc0bf8003017200649358cc51d1238646e68e51038e059404980ef054e34fc08181711d1e3a4496e8189897a4c42059c19f1d1603bc049914f086900660039133017200240018019199e387c72b922f1baa35ec0b282f701de0da40598d4a8033001c00491330bb2173418d837b003205c42e28246818b024c23c80c91cb603bc6ec40bba266357c6b581c901de0da48ae4019827605fc26a8427012618c489980b9012e000c65a8cbd2372329465682f703a60da406486610cca1cf4396868b0cf2002c650810b243e066a005c103026500260048073000e44cc04b85d90b9a002c0ec819d006a096418a83731259002e004800700163a24734817f24d6000c662836b00e603f40b28d3f020602241f98dcd038e01a495c8e391d16031422e801909aa09642ba80351dce444419480db1d0e3a442608b82803301a4179831d02660b7c16086748017002495c8073000e44cc2ec85cd00160de418a81992232096412f82a100f2008c01a8559248e03e4044911102ee0b7c1f980db0386104c2d18e7302fe135409d80970126109c00c80691b9239dc73780f12362121200cd133012e35fc6af8d7901e2121403691b08017001c00480730032096401a91110b9a44cc2eb817f09aa01e401180cf02e213440b281c301b6025c0cd825f0ab200e488c86210a5e002c6bd8ebd1d7e12f457e8b5906963152005c19f257244cc0058add0a4a01a42d682df06c60af414b80930176457a005c0930c4207042e691330bae13442e284b100e602241f9819f2572025c2ea8329085e167c00584170aa6168c03483c3031210ec05882af051237847578ecd01e246c4240428980d2024c310852f05120b346ee84bd16b209cc4f542cd81e24542144c06925ea353c16684c10206437200cc0092572001c89982f300f2059400c922f1c7e35ec6a582af00d2040c099867b0e3a199c8998d7b00d24ae471f8091245e0a2475c83cf01910af66e185751bcd006603c80fd063a0b7c00c85ac8323108c72340bba25203c436b401980f2001c1b5800900e603f40b8862101260c740cc828502ca17142eb84b101120fcc179913302fe17541948191082e0d441ee801906564a3c2a982bd01b6002c03480bb03121bf43558279042a38246278e0487bb002495c82af1c950cae31085330b9a44cc2eb832909a6064404982df0b4617142588199012e175400c928f0aa60af406d85a10ab2002c034832b01620f0c1bf83dd0e5a199437286f9019210a46ee8dd91bc212f4291842508f910a6194819101e24bd476684c10a46109460743dd80d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x415230ec38d0779186e0a98fca8c3303fc1b882d88c2f084c97b9143049917168b1914c8b830fa40f44599a3fe1a322cbd22703d5165622180a280f700fc03d4593870e0ef22c8c5e30c49163e25e81eb252e04d22c5c13522c619b20c3c435030d162624e81228b0b04d496b818c803709ac00d4571a44a01fa2abc475070e0d4a1acc107038a196432d91bb07d204cc0f482f306c60d622aac387078109e6050929304f106d60da8624871b0e341c585e08aa745141bb431989160e7c24f43118622174c18c425384a6474c1e94245811a09122a8c091254d1496076918289ab118424244c7811a34b225bc075221d002e0e3800a896b071c97e44b388be4b32258c08d22d512be02f823a8907101c86f447d8bc6187a03fc06700fd01ee033807a8103019c040407d80ce01f2041c0670105062e047818a849b01ac12640a5811a029213cc09104f10636047818c87a701b41e940a1811a02821e8c06d07a10f5603683d4849f01ac127425380d6094a09ac069026904de0348136827301a409c413380d204ca051c08d0145029e04680a688f31cd439544778e6a1c42234c7350e0d10e63a086dc87b31cb41ec44378e5a19c221ac73d23550e9e39e83a688671c04377442f8e021b4a216c7250e3510ae392871288531c9436f44278e4a1b42211c7250e110f763a283dc87e31d1438643ef8d861bfa1f6c6c30de90fae36186e687d31c7434843cf8e7e0f3a1eec7270b81006e31d801a87b318dc00d43cf8c66006a1d3c62f00350326074806701910e5e03587fe86ef041c034917c86d7178c30e40b7812a02da1b4c5e50aa50966039825886cf026c2194365813610da12ec07304b9096e039825a84bf01cc12f428181320a021aac5e709610d4e03a83ea829301c40a440b5812a02d21a8c5e50aad0d362f285548657179c25b43298bce12ca16dc5e7095d0b362f384b4811301bc04442c18bc6186215ec5e30c35065e04b8196832b025c0ca419b812e066a14bc07507d90a2603a83ee850701d41f440098842002213fc099050509de001922284eb17fc8784271871e435a130c0552195095603990ac84a3000c67042478006336a120c00319ad080e0018cd283f7000c66741f3800633320d6c003199106ae0018cbc833b000c65c4199800632d20c8c003196106260018cac830b000c652417f8006328209dc003195103be0018cc481934ac403d40c581d6481205dc1cf01664a5c0f440b3839e01ac17b92a8804f01d41f840198dfa1b02006d03b05ee3f2a004c0070bb21734004913306c9002600391650c4200241b0835b01b60064964913f037a0b4c2cf8ee705b600340628db4801b001c004836101b60d6c00c913f05a6167c16d8ee7001a03ba00cc00900320034003927b0306014488f911b22ca022405d8ee705b637ea006cdb5000e00240064019803236d4003800924f6459431081bd0166009c460876502ce14b462e40b38006430c05940bb80a2001c1b080db01a60d6c88d8621224e167c20882d306a90066003800924f6367c0048621000e459400c927b06c2036c1ad8e370aea3b9c2cf852f05a62d8413989ee8033001c006d27b004d00260039165068618842e285d90b9a002418b81e306ba006400692c9227e06f4169814d0eca056c30d928b0176009c6cf40bb918e230c4628583216d003600c80070b9a1764004831722ca02ec00680c8818b031423b818511c24bcc46e40c98c4206f40a687652515031663687790b0e319205dc0fd000e17342ec831722b2459431080bb23c647b205dc00703c603f404a80dd00a2459431085d90baa175c14c814d011208ac0dd813f007602d41ec83a7072d0036310800722ca06f400c85cd0bb2002418b800d19da11546d6852f087e0314455400d8c42001c8b281bd003217342ec8009062e078c1ae80bb001a03246f0400d8c4206f400680c98a1a1d6c062c14d0ec9003606a8e470322003468b40bb800e45948a5801901fa17342ec8009062e078c8ac809301ba116c05d8dbf1bc2370c678806b055a14342ba8ee708ea09dc6ec8dd1019210fc1c2866b08561b0c36d40bb800e45948a580190b9a1764004831703c6456405d80c481df1de42c18352818b001c2e685d900120c5c0f19159003203f406e862122ca06f40498e370aea3b9c23a827723a205343b2887b04ea458205dc0fd22ca452c049850d1c56391c68b806b055a068c0719160803300240c1400d8b3e068c169875f0e990026179800722ca024c310836d25a64654004800d018a4acc964913f037a0a1405d8018818b0bcc006800706da0d7406780d701a64b4c8b286210bb217542eb8079018a0144947808902ca08ac0dd811b007602d41d38450818b001c1b691650c4206f405dc1650eca220a059c003195a36d431081bd193a068c460400d8012001c1b6835d01a6459496991950172024c1a18621001a4acc964913f050606f41428023003206240b2920b0eca19d433c873d0e5a195434280b31b1e45c486d40b3850a024c05d8ced069a02ca05dc093020e063497d84250167038c0534019800632a465690c31962327408380490346038c050818d002b195439e8680801b001c8b2862100f2003400a82ad04ea365c1388e2a802b001c1b6835d01b645943108d991c220ad47739127078e02cc22a8250801b) (ReplayFast.packedGroup 6 0x20243b688c28fbb10ec1e147d785a60df23d9c78906621eca3eac603063e0b023d4c07500de42741fe8f4a8e070b8438147a584c6099479047038a6e1b5c2fd87028ed71f5c854876b00e23f8a3b6c7a9101209243b6476b8ed612fc03a909c8ed71dac19180710fae01d426787d5066e1e2a3b5c7d700e201d4267807320de418c7e6903d097e0af42ff86030fe61e94124876a8faf1f7419187d7066e1e323eec4f711c20b042ff87ed0fba0f3440447dd8a121f72470c07520c5236e1318f228f771eec198878c918f099c1329022918701d403983cd208522fe03a8073117b14f42b7459580460962082c64f0d960ff45cd401581ce07440d3850d0b2a0054082457188fe15c4372488388ea0d4a437c38906cd041608281a70319217611182588b0b073408381a10b0920a607a8088901b0cdc519480788e60e541b346f7885a15da2dfc42d0ded124e24983be85e316fc17848058746200e29c85489003145429747ff874215223fec59d1dcd1fee1d186ac8feb14f487646bf86d243b403186be8fdf182426643c58b0614e41e285768fc3160429d85768f0702c414f472187520ecc01d41e580420792234c4690e411dce124903e8ee31dc43c187728fb70a447b747d9846215322ccc2490b311d3623d85a689e713cc3a647c98bfe0b023b8c3330ee11f0e105837c8f7f10cc24f47b78a3611523dac4f509a11dc619887708f63025404b8519025a06fa3c1c33d0f051eae2f8860e8f4f3e640d18f4c8f470d2c85b47a18136025422a479d84621de629c854a8eef10942bb476f884a143a275c4eb0c0243c23b2c09501320a823b1c64d05411d6e1508741803e00c411f473b8e76183a39fc73f0e811d462f887508e7f1cfc7ce81a71ec91d063a08fe88ea30bf4308873b8c8e1cea0a5c75b02960cd419887508ebf00fc03e92ab09611d6e0a5874306621e3a3a9c1ff06f11d0e04a80970a2a08040de414b8e861d4c3ad814b012a025c0de85150f7d1d6e3a18753012a025c0dc81ff0f620cdc3c1474d8c020af23a2c60109ee0af23a1c33f0f051d067c981a91eb91cfe0d081a31ea11cf6110825a8e6b4514099472d80ba02da395c95512960e844a2472781220a9493647258432096a38fc0ff06e60b6238ec5f30c551c6e07f81dd01b90a2623a82888e273dec0238fa68e231d0c397470d8a7242f2384c54d0e0f42ec307430180e20c02380c66b0af11bfe2d4863d8c861cda2ddc63d07a10c0603a84ce85f30be42dd83008df74aac0504589809a162237ac0692621062e0e6818b25ae04d2377c06300751b8630385e08da7077c08881488d8711c436146d1838e46f409c45e98a3602c40e041e38c0617a4369833506620ccc37081e3109e1b444cb46e186620cd419785c30b9a210c3678a428da71b8430185e90da628ac0f1c3230a0e082c0bb837903c60d82370c6d30bd2180c19f86e10da21bd2370c33d067e1bec41486df8a0e1b52362c5c30d891b4e369833714561b4c19b833b0dba2102369cb23143e0cfc36e88708d9f145431245e98dbe17a42e185cd0d9e287c19d88410c4a145451546cf8dbe17a42e185cd067e0cdc43886250a2a2c8a2f4c6df0d9e17a419186ef03fe0de41be834305721b4c37082d30df51bf651b833d138d1bee51586f9867a26ea370cb790dc22dd2377c6df0dde0cfc37ac87d0dd30c8c37446ef86461b7c3748a2a8dcf0c8c28090cc8dbf1b7c1918331066a1b9c42786e98a0e4332373c6cf0dbe0c8c19983310bd207fc1bc837d06860ae4369899705a62a9c55186e18b0e1c8c31546df86620cd4197884314861b7628386db8a2a1f1236cc87706762c7236bc5370a951b3e2ff86cf06620cd41978a4710a607fc54f86d38a0e1b4a367c5ff145e0cfc19b8881164e0c8c36b85ff0c022d6c5c3811d0bd207fc0968379169e0d0c24484a10dd242cc367862c8daf17fc26c8a2f16e20cfc19b8881164e1b560ff86d38a2a14ca368c1ff06460de41be82d106c207840f181b902ee05cc055850901111b3e3008b5b170e14745b246cd8a220b6a364c10b03291b1e2c1862a8d8b173431246c3871e0d4a1e2c54908d21c621ddc3bb004a0f12360c05d089a1afe1c483bc8d7b43c42e783688d5b1bac38285490b7a127a355c4890dd6127a354c1470c12135a352c60906291a7624883288d370ec4195438b8bb60da4876806307160ef234cc49106a91a561da834c8d2318240a383148af7160c2bd468b8c12051c27684d08d130ec487646878a8200ea342c7310c211a0e2f28624840b150429f803a83eb08140fa80dc8d0304b41aa467b85a60dea33cc2d30b6919d60b481ba885310a437b467385a616c2338c093012219a2335c7330e3119a629c857c8ccf008411d45999006157a0f4c1e90b320282332c05d0169198e02f823e839f073c0e68662839f073c7df81d51fe5073e0e981cf03ae3f02331c1d1039e3f52330c0ed01c203ac7ba465f808e01a40718657001619768b186548caf06a4050464d8bca08fa320d26d00320d3a31fc515038118f6358807c8c77014405a46398a0a14c231bc0a10b3207aa31ac1d305ee04ca13cc2ad042e09e2319c0e70096110c05246318a521892317c095037d187e132839687271464312439187260e442f0424d8a261142059c2f701664524126400d801a)) (q (ReplayFast.packedGroup 6 0xb400e844f0ed906d600883fd20d903360ea84c10269004603a9065002227b40da401182de004205dd08708064262008c0110175031619d82c6817701d4804401180ea01c42c580110176071c7ed40bb836a0c04074807500e607ac34792250176031482140bb80ea414a008c40b12fe06d420180110b160c040748041023a0fcc0668075005a00741ff8103038e02ec1b681eb0d1e0b6421b85e90246126c1de9086817700440da880b06020ffc081858b01d2010408e807501760d8c2cb849b0a32048c0e0866d04d64a3c8b1864f0c6a4bdc816459787e60c040da858b12fe100c008880b07fe040c05d8363023a033403a802d003a421c1de85e905b10ffe03a80711fb502ee03a929905ee41f2008c58b036a0c04074811d00ea01cc038806f02e605d430a83ff20823f647fc801106c60db405d9076802301c403a8fd90082165c03880751fb201cc82080e901ae033497b902f05b20a6495982851efe413c050801106b241da1ffc4d9036a100c3ae84fb09e2141c3ab87590ec212242f783ff0c19202e03a80732085165e0e380e90b2d162e18080d700ea00a40cf81a10b1606547fc458b8602067c0da84030c2a162a3b6c4a90779185606b80290329162e0d0819f00ea01bc0f980cd003a36944ad8ff5129602d2205c301023a01c40378172836b01bc03a80711e020c04792840b036a3c2c0e38103026a46ec3478f3901e207ac0cf80f100de01d40388f01038e040c09a91bb0d1e035c01481eb032a068478440a38352028a261c091042e0f3a051c0e3014506d603a806f036a05bc79d444b8c120c6a0dac06f00ea0fcc06b80cd005a00740da849b093a138479883bd0986162c2258513041e0c8c405458b80de01c426c910489870fcc0da849b005a007403a806f093a3cc41de851b089701d40378ccb12d106d6037807508963bbc66581f3019a00740da80b50c4a01d4037844f1e72100479841b580de01d4038844b1dde136408e817500de01d466581f30369112e037807500e23c0408184c31e1207342c5844a8987035c0149110881701bc03a8f390816120c79d444b808e069c091442f805a007428889f68817102c27d842e802b013400a442f881601bc03a8ccb03e642e41f9802d003a0ef44a2440b80de01d479280711e02112c79d83f3005a007420586150a020c844a283c1117e1db2205c06f00ea01c4780844b127e130c405840b07322512205c60d085e102a225c4bd09be1dac40543018602112c4f7494580ea01bc79f8f3707ea3d1a3f5c0d901ae01d4038806f005a00a42eb85cd030a431c88884d709820b243f5492d8c7a169a225c945089624b44f9444b889601d44b34a0585220292291c7370c250fbe29183ef0cfd25161fc844b060201d44b381691f55112e225830102d23edc4a2806f07fa3bfa4a2c94513e701d47d84945889624b60b483008ff319143094409885e1022255c1830c49112e180844b09563e9a225c3f3089601bc0c18944895b27c4312444b80de060c1f989f1060212b403a802d003a12a41de8513089624b450289f320ba1fe47f74a0580de060c016801d09520ef44f8892d0896144c7938f070ff314343fc49f387e600b400e830109520ef428d802907fa04bc7d248098bde18421ffc645093d0c06256807510120ffc4f98601060127ce0b0853093db01d44704985848218924b4c1f30c490ffe03a896907fe3ebc2038fac87ff0ffc1fe8fb492d301d403789851df1202603a896913e51806037878d0c020fec7a3478d87fe27b2180c8e1060201d4038806f1e763c0425e87ec8c0301bc7a444ad87e618043c68809159a2b241fe83f907fe2814256908a940b2b3456486010f1a20241ff83fd140a41a2564c6010f1a202456683f300ea2b3c202840721062b2482f4acf80ea0fcc830909708062b24842461784ca185a566c8090f1a18041f9807500de27cc5668f3b1e7210045648f30959b27cc03783f3159a3d141fa8ac91e692b364f9806f07e60fec1fb8f33159312b4502c1610a6512b6016801d095a27de28983bc93e701d40378f251e560fec79449f1805a00742f385e507812026404860100de05a479649eba2460672004c00903f520263008075101205a4831480987fa20224a2c02d003a1a0c1e0480982d241aa3c6c76b101627ac3c684d9128a20241e685ed0fda183439886eb13e60fe426c84ed13e127ce3c689ef93de18024f8c4a70fcd25163c68601128a27be03781691e5d25163b583f300ea00b400e816912ce12ac285894507811e363c6876b101601bc3f384e11e921dac40587e709c227ac4f6c3fd214927ae300878d0ed6202c03a806f0fce13844f5807502d241923c6c601025a1d7419f878c93d73cec470d099080e426a300c0751f6223841fe8fb689df180427790f0935718344d4c3dd0e5d261677e83fb1df5003e36591d521b2476c0078134930314f41b448db91b63c72217c42f0e7125fe03a909892d7145c34c4969a0e20ffc8324967a0b60fe483249658972142a4adc95b1fd6069c7b3495b835206847af494b889e18924a2c605117d25062f58628927f01bc03a8f3c926302c422c492d81ae00a485f8194924f249c77b8ee903463bd2493c9271dda069c782492783520684775491f80de3cba470c06f1dfd230e038806f1e051fce0378f0e8edb) (q (ReplayFast.packedGroup 6 0x293a2b5c5c30b8e15aa61bc5130a5530d61178954982b26441a08848981f08cc480483f868220fa572c339147517fe2ff8ae490a30d044284c0d85b216ca1f8c3f10e5d300617085fb07b91a1e1a88369076e1a1a5ffc33710a12ff619c8a4897f718240a384d097eb18145f7c3e3099920ae19e882a97b7209419c884297b3140c8784bd58bda183a5e3c4dd189912a601c802509512f0e0688bc297370cec5cd4831867a20c24e4c337067a272241bc33d106d274619e89d097870b6450e4b9b8682262a254c395071212a25c8c337109d2e2619f8a4292971ab44a54897866e225a5c3c847067628ea5c1c2330dad16be2bf85ae970308cc40a4b65874a43a25b1c6050ad52bb624580d88c6f18dc19f92c69137226c5764b61806e431a5aec3ff0f5f1ebc19b833116311f7e00187de8fa7000c3e94b2b86622caa5abc03504fd2d1e515832f14852d061988b22965b0cc45964b2f86622cba599c33716430cc45904b2986622db258bca29065e290258ac1ff06f52c4e1d7878c8c77051c31d4b118a361642315c5f7069218aa587c1f101b9213619a884c81b314ec2f680d8845308a410d8368961b214c19d8a468e671ccc3a44b0789c22fca582c4e117e92bf62ed85cf09992bee1d787f495ef0e648764af583be04440ca4af387321fd2577c3990699226e19f833711352bb642c833b14991a7e34f871892ff1cc4309489d913a25fa572c323058118a62f985870c512b8e29c865495c31b5c2d482630abd223e5708c3a90ab223c42a4ae18b0e30d244ec33f066e227256fc5830b1a2ff256ec5830b1a30da559c5830b1a2aca56dc4990bc12b5e356873095ab0cfc44a4ad381e6061a567c53903012b3619281729593009411f4a1d88e616c2502d109094d27de16882a293e727cc1988337163927ce512832f147927be1978a3693db160461c47118e2218424d4c3a321d5226644c87ea886f10dc600485790ae0cec525497f90b60cec52747338e6649da38ec5870e3925a60ec80dc92cf0edc22c4965867e21f2368c0690da1252e39890fc8f13000c3c449458bd642f2405c871101519ae0bb841502e515ee335857a9287291419d885090ab215419d8a48927f28cc19a8856841f0764107491f923e24c619f833110f9247e51588e1866a213a461c8c310ef0cc419f88769187212419a8a2491330cfc9444871866e0cfc1988870911f0cdc19f8898905317ac2f88a1c903b28b419a885090171f9c3f9c33b065e21023f6c3251cf11fae518833510a91f9e4218335143d1ebe51c832f144118de4228335144115c607685708c03038c31b458f8396163a082c0ed02090ace07481ea81670acc05944c581fe1802261c5ef098901260248a0480d701ac26147a989e21ae20c5c1070315195e02386568aa30abc2a844d581e21352263c03f098d028e02380a28f1b146c498400b80d2002a258c0e109611db607c91148ed7066c01b915b01b6431c0f0800683e701bc03a81f30fd6091a3b0c05110511d1619187448ebb14ec2be4757825a0b32393c34324ad1b6619b83310f5d1a8e15c837a8d3f1ccc307466d840e200232ac2330a9513a627482da8c7713d426746358e0a1a7a30ac035004208fa300c373041d17e68a2807c8b2f0154904458b80be04ba2bac6d9065e0cd44474545a0ce41d42ba904c898b137424484c48a0317e42f785f5192512b607f853089071824303829681770ff405d444f886e2ffc2c08c04886f161c2c18bfa885f181c29e856a881703f416f43ff87fe3d1c2418f4887ff1e3447043cb874a0e8c4a143c981ea18ea180c82f106e0e94418426b8bc20e34125c545007507561108280836b06d40ea8825046620da0eac22f046221420dac80f103a08d440841238fce13743f640d99352183a008c51b0381000e00188c30022000c03883fd1fbd01962e485c309ad00761b685b480070ffc18081b5002205bc001843701b20074091807300de01943f98f1d1e8610fc135412387e610dc091842f036a10dc06c844f07e612b2091c011060206d41ff8003086e036400e844f02de040c12584b903aa071c078813523761a3c09141d587e627c40378eed03aa1892125c301002206d41ff8003086e036400e87ed09821ea2091c1ef067607aa00ec16f02060fcc039806f00ca00b400e83c9011a011c7a08f191e1a11941c281c70352038c135843b077a126c27d85010246102c3369163074e092c005426b808e023408181c701c609ac05143c987e601bc77881d5089e12b206cc02d01b2431a135c65923fe46ec1e58135018e0f2413544a984760d32227c0d70d46001a1e5c67707964afa21aca0722da1c9a205c1030dea10d425c866d08150f2e1e58134886f000c4a241e981c607a2205c44f0245000e008840b07e60fe41fe843700061892227c49b0a15102e1808011036a0ffc20583fd02de403400883fd07fe0c0408183f30b1612a40ea844f019a12d43b58964889f00b400e83bd0876010422786768b1700441fe858587f2423a205c3fd07f205bc1f980d901ae00b4014840b0a2610bc28a819506ce40148468ff7211213042868584889f47fc0518f84886f27c474d440b87fa000c767862487ff180400842c78ba2177c18d41b5836a247a135c047011a040c0e380a301c6196432a91bb07b210d4125813283ab) (ReplayFast.packedGroup 6 0x67404885a301de001c1578421095209dc101843b076a01b422f804d035a091c0d983f503ae03040c3413b973606dc09d851b06a201746ba418585a609fc14e413b86c61d840cf85e50c4a17540c18191069a1b04003836d06de06ac0c491b9050206ec09d814f038a061408381ed0d1a45cc164818c859744fc4f542818d82001c89b8da321ce02c414089ea836f2e6c3b085e5036e145436782cb0baa43b20dbc05b17361d840db82cb0a360ef401c83198cf208ea165c6c10bca18940c1801d000d06de3b085e5059606dc0d88625030617342eb81691a0e09042688be685971fd45cd8761009a146c33c8a4e82ff1bac0bf8331118e2a0c530839f14e505fe5aa8b6d167e0c645a5406b9a762a92026d2c300b60d8c2d185e50c4a06b40c1819d02fe01346d2823b050a02c416984a90356001c0fd82a5255e0dbc1c18199037646e489b82cb020201ac3574da5a506368e01c8035222244dc06d8d7ba18e001a527c05b1af602da4f7ca4f066e27ba3abd0af0ead2c265e683491611368612d8d4a9aff06bc0d8817c9ad70c6c1924c27866e28aa0c9c1930376076c08d4b9b9736016c6138d6b047615048764d7b81f235fa613cd7b173735ac1a845438a862e6c6134d9f8c0e366e17485e0801b0d6c0064ac7868e2b1a463ca8317ae2a6a131c2631e22231c80a4b1d947a0cc458e4d9994f20cc45a64d97819e0d726bfcb2d0b6135ae6b592b70b6934de3048ada85d30ba46bf407380e634da6c9c9b7066226426c7c3311375318663086249b0b36141924d8b800e18926c2c13f02e92cb606885a084c7098c5964d83a156420431390a89aff0bac01d4d6b9ad635ee14c85b498c344340034b419682290a006cb0b18c200326bcc0090c4935d61de853f06d135c61978b7698c331ec60c842518c135ae02e80b11ad5098e13482631e2d35ae2f283690baa14fc6b54d6f8bca168413f80db08e600e41ae80071ad70e4c1de4d69864a41c26b3c193024a07c40dc4d638c12126417585e09abf1464857803b02520d52491c923065e0cdc48249239246241a6adc337176535661ff8b3d967a0cc452f4d53838206fc0f89110965f31fc5978c329a9f2ecc19b8c529a9718248834ac397260cc45614bf981621eda354c6a90a152ece5e68bb309c22e72597c4e117f12cb681a88c71e3d29365268337065e28d2526cb2d1499293e5978a4e8b2314542c84d478a320d546a1c16f038107f60fe8088961f07f45874d3f83ba0d720b1c1bd02c606fa4e8c51b08ad1eb688881b88f3f180c4e8479ba0ca3cbc8368f7b07fa131a17bc07120ae40fc7e782f70f361e7c1a387ac9a770cc45bb4d3780e2035c1ae831098af17b462b4cdf8c1e49dc66f494194660cbc52549238662248a399c73312812ec65cb84df176134d6302856c9a5b28e43ffc5390ffd34a613784210af934961c382969a4314e42bb4ccf88e6383a623c48b0912311a31acccf0c6934762c186ff21f9346e19e8a72984b0e843ec454389161234612424b8c0a17842a1824a9a2f1ccc6624c418a723102388c5eb0e21148e291854a923b0aa407991309203247419e89008bef0cf4541447985c217dc23c45238846148a21ac2a5086926ae2f889aa9877183485d8778939b273461d48f3846623ca607c9ff067a2aba5edcc0f067a2f6a607cc0f13453446191875293a30c84160499d93a22672667c337199d18d631a8a4a956f14e42bc49d39566160455b4635867a274a136c63504d9343629d85fb0b02342e124855e9a0f053c0aa81ba8b7f16fc2bb4cf5866e33d2682c3a314a11efe4e887be9a070e440134cff80c608ea34fc5ed0d3e1f8231ec63d0b5533ee2c18cb499f310841cc845099eb0ce44c64cf18a123302676c72121d933a62c1862a99b7018c88983bc8ceb05bc33a4a0788f62fca353c39f21d50b9639b842b0abd048629e8cda80370b9c172801b02411116302844487b308541ec86a7140d339629e834c99b70f8c5b1444587c615ba214c4290889112e0a3844a9393008c01c83bc8dc3179429e86e08e031c0430749679392336a056c51b015a259a15fc2bf19691fe619e89e489471fe42514ce185c217c417d4cdf8bda2ada66dc991067228f2629caa514ae138453c47d38ec205ca3c4c7d30f112f9e66d8be718a5336e6118c3109be2f825f3c4dd09c22f9a3e9c3370fa5314e5fb84db18a52b96572898e99af264c19c8a3e925b11ec4964cd3920e0ce44724ccf933e0ce45254ccd81f20b72317c0970c5d33260fe81c101ea05d2662c5831281330619190cc997b146409684ff065531a60968c68997314744a04cb58dfe49da658c5870b4d32b62b7856d08ea0a0a654c3b521d9273619e833713990dae284836a994b0e241b249d1866e2742650c235046623d264ec235046623fa637c34110b5312628c875691e708d44794bfd8a3a31325edc231123925b685d860c8ce708bc4b6426b8c0e09aa254c52706ca11cc33984a88e0f1c1c40147bf97fa2672385c3a3100a1efc3854b9b89123122415c82b173523ae11a823311d52e6e5cd8bda90570cdc19f882a906f0cfc41b4c6983fe070262acbc30a4d20061008800989f018c1e04c43867a20d261dcc3b148526ae17089aa8d5b0e943564c41846242f261dc339132d30e661c8337067a275261cc9a30672)))) (q (q (ReplayFast.packedGroup 6 0x16842d64163960e30b209dc0a913ed04a609f831681af0f9c2cd8b62816f03d405b40739aea0d42015c347144100768b28006801b17742e783148013007400485190d2a002406b87f5075a1464015801d0bca04a400e813b0056002406b87f50772260411b87b104d60eb429e85190bca04b40e081fd030600340398607215e366a006c13b0f12002428c801d025a07043d880d7001a166c587400d801243dc06b87f50a3200ac00e812d038207f409d83b9130208dc3d8826b037e1b4c0bc84d906b60eb42d992a102c60a04006426b864a04b430385b11a8d08a624a911081af04ec3c4802b003a035c3e8823700121ec411c85190ead04a636781ad24d20d9400340d78012146409d801d045204a401480d700e644442574129827600ac00487b1003a14641d68227077242bc01d8129037e04446a3929f04b60c42114c13b005600243d88227064a0d6c12e82f70056007428c83ad044e0ee401d8129038207f40c185190d05089e2a0823706d100b6114827e801300ac00e8009130208dc3ed80090fea00b41d5851b005604ec00e87b702c7260413085e5013612ac4c0823704720c9430388bf0076359c3508d30805b002429e86bf0fea00ac4c08239077a0e1c01680330716439c11b813b003a1794135827704fe0a7c13084ab1532089c5f3816284d7002429e87f50056260411c83bd070e00b4019838b21ce08dc09d801d0bca188428a87db04c2089c16592a104d610bc186859b161e1aa40bd42cb8ade18141654227864a181c13583030add05fe0ec9110801300742f280090a3605fc10086cf035a433a0bfc01d005600241db82370fb60074004851b08b2002400e813b00560edc1308237047205fc1d5844b0a361f7c1428bf90d8606ac24c879a80130074015916f02fe00ac09d801d0bca00242a787d104c21c9413b90ed0bba14fc113844b8a160a5c6ac42278896352c1138c7e8a9f05fc09d85150a9d1e6e0cf8a990f3500260bf802b0bca27ac39282610fbe08dc873823903560024367813b0a9f35c45e64227864a0d6c584905682ff00ac113817f17f216cc50e85a0844f05fc28d801d08b200ac00e817f076e089c28d85e50a9e08040d686ce8a9f098428d850b17ce26121dbc51b0bca0a8c3e882d5076e022434680350c4a06b40c181611aa5089e0bf802b003a089c11b87db02fe146c00e8459003a04ec015817f044e179411c83ab0a9d1b0628d863f89e214aa2a7c72504c2146c2558325095e112c2a7809700ea0ba22a7c44b0bbe2a62113c51b005604ec00e85e505420a8c3e8873d05aa0edc044868d044e112c255417f803a1794360817f04ef0804367863f037a09dc092913701b6149c003417f803a00ac36089a502fe08dc2f2850b17ce153c14f82611309153e95987da82ff1b040bf820124c505fe00e813b00561b044d2854f21da17742e787250896441c1ad905702fe231c5a0444b864a112c257454f8276007401586c1134a08e42f2854f0d7e293c14f82610e4a35e254cc3250c12051c26981691a85293e9598d6f0b6527ae015801d134b1a344bfc54106d1231e19b832f0692282a3edc27f053d112e94f844a8fa30a841a6854104fd063e092818e82ff2cbc0bf897e8d831b0428a876d865e309a280c50118ad1b0609d851516811a3613f82a08b6322fc8574203865e26220facbb109ba13845cc41f3811205d2015c20313021fd403185e50d1a07cc00e823b005600c436786a103ea06b2101c68d0276007410190cf21aa0eac5e190c6840704ec62a81f30276179463082030b611abe1988b4a8d2b0ed422c42038406362a346c13b1399199e3028ada8483411c3ed901c8357026c0d54163800e090489b816289af135c8248f77051e409226bc4d7050e0a447b844d79ed60a2c80f44b786920d1c4d244af837a05840df44a986622c7a1b6c0cb05b10b2e2858b5c8593142c83842819b0605bc83990750c4e415a13bd2ad037907f602b81fc83e707cc2da41fb868642da0f9c13b0a3614640fd85ad03e6336c3fa42039b2e0b620fdc981027616b40f9cb2d05b107b606882d88277007409d8515040e06f40e081ed21c619ea09dc01d027607cc169804d053e08dc13f41f38a3207fc0f6c5e50c4a17540d681f3069904ee00e85e5027607b431281fb05a645ba0fdc1ff03e706f40e08da3095d07b60ff86790a3604ec0f6812b047600e42a083bd21d907b628d813b003a06e40f69111019e036c16781df02ea142c1c585ad0b421fd43028063077a0e1c26b41ed806a199a0dbc06321d904ee00e85e5027618942ea834d03fe06b60f981bd0382025c6d1810b21c6018400381ab871200ea09dc1ff0275067659a84e1169906361b2853f07120d320c4c33d1b1d061e199922a827700742d689810a360da41a8853f21ce0ef42d080db00c21eb209aca9906622daa060c953049230aa05cc1030269013616982a2803b2e6c2f2813b0a3218942ea801d0d2a12a40038761009a0dbc0c1404d9736179428c8625000e17541a6805d0d2a01343eb876d016d01365cd85e50a3218943b081fb0126001c2ea834d075a06444c083630b460db40d591b905960a1414e81850e7a368c91481990182465405c84b7054e1f448c8401d9736179409d85190c4a1d840c1801d0099030628c8674809b179428c86252586) (ReplayFast.packedGroup 6 0x30473f4123829613642f185c916121d6409187f68183138c098814b0182136408e85c30b920dbc32381db09a60f7c1f64647829603041b7837317090f6e1ef84d281d703b40758e5886df03040b583db0262178c66e8d871cc2010408180eb06dd138e1ed814b0182179c2f18c530c8e138c19f889e8c8f179c2f18c5303fe356a1f6c623098a03fc31783ec86df01f43249163173604dc74982f306de0c921f6c5c30b96178c38d837325f235aa1edc0c11cfe05ac66e84071d9d0bfe08181368297052c0608201041621c217cc8d30466208a0efc3251cfd052e09884d90b86172426880c10402082c51f833b109504c606081551cfd03065f082ff09b204741f681750182051c54340c189b204741f681750296178c0be832501820bfc17c86470bce314c24e80710c46179438a8cdd026207044fb85e90156244454381df04d20f7c1ed83b70786394a38ac4d907da178c17f85e7083a314a323c5e5099b244454e8231132d0be617f811d09b20fb40ba85e50c8e0be4266464789b2188c0a38533150d0be626c86230a660fb42f182ff0bce314c17c84d908390be62f182ff0bce314c08e84d907da05f41928363018212740ba862319ba0104098819f0e2a0702098c2ff09b204741f681750182178c2f38c5314262a942f885e5153a0f1c0a5817d064a01c4098878b117205141ef83e3076e2a7c1bd82490a6e0d0c2b0864705f11c562f285e713ee17a405586d307b60f0c39d42ff823a0fb438a82fe8e7717946fa8e9f1b9e331c14c823f0396394c10c80c904ce386a38ac4d902ea44cc4fb4673994219cc4fa42ff8f521c541f680c110c6047c26c873b05fe2cb440d473b8bc6188c29688ce85ff136408e817505c2047c09885c30b9217c439d82ff04922cb44658bef09c5218e26c86230a661e2a3d4c11d09b20fb40be831d02ea051c3d447f9a31225723d4c62309b214cc5b647158182047c26c811d07da05d40be86230e2a1b4c68388628e2b047426c817d0bc60c9431187a905fb0cc456840c189b22f8406082fc899b08f470542fd8b86179c2e484cd184503065f084d9023a0fb40ba8071026205f42f285e30bce0f1c5d88145028e0c940a58c31185229e457c85f105c203041f3873b05fa0d0c1bd83b70ff1030661580c10a6e158417f86478c8e1c525d8c5e7184512561bd832487db136431185c30b920fb424e8de31cfe3a8c0ac8d870a663b3c24a81c723761a3c3ab819f09c61e2c20884d289c7178c2f38c53023e233c2708bb087db2f845e68de31c1630b41f98e7f02b2361c24a867f07da138a616c5e500aa08fc10d823d0ec2098414f4be189b22cb25e6c5e50bce30a44a9823314f12f0e75180630aa92eee109824f854e093a5d8cbe1023e2282226c44d07852e6e0e980b8970b2a1c5b6c33717752dae076810496c710ec0f24b5d8c4607e42964b4b8b5a2c242e185c901ba11d426645558bca179c2aa41db8b8617240ed84d0965b188c2994b1f8bca2322584c5c30b9201c403a84d2960f16b423a841c956b188c29548b99222047c40d47e5956a0cc45c2478b8bce22e4543811f18451d662f387e50eb2047c3c54ae18c0e0c6a56dc5fb1a151c0629d85810e012ac615c842c8727179c1c943b588f616aa16dc517076a0b6a4a5c39f1295236e55888db1e292ac6558826704ca409a558d01b04d240e20e8c1cd03a23f8a556c99b145e09cc55846638432198a54cc515032902de02880b693c3110414789e0949f26f44c4823311d128766bd8389000d1a2e248868a900b2014270896c8edf12343b74179828e05e2166c519059913a624884e893ef188c0dd49eb835206847ad49d184320c3c12c49ad81c201fa4c2c9851b1a06a46754985834e0684677491d923a3d4a48dc91b1e9d24767cf81a31f29246e7c881a31f3523fe0d481a71fd9231e4ba891b046a23fa45fc22f04622ab23f9c7f3142a08bc4d647f3846608c44c347df808601f2185c25f04b60c2c11147dba58e21123e8c11502911ec619889c28f3713ec299478980aa43b411f475781e207aa3a5c61502911d26433881b0492232a391c22104b11b5e2c3871d05861c8a35fc2b90b551ae610585308c83051c0bd446988f60e842d384690a91075e0eb84610c8115e623081d712390dd60fb835706e9157e215874a88131024306455d863a07fc1ba42178b0617ac29d9277216e1ccc15f87310e6e075c38b842b0c8615e42ae806d064e085a216c539084610b42af854a83f7160c0fd837b057232d2355c063035511de26e84768d471c14375854d05de1292350c1d903291a56232838507a11976051865d00151a06075807e8bf303a400580410bf1048e26c81230caf1464340463d80ea01bc20e4005898200122ddc7050e2e1b5c2afcab7045a09bc14e4477a1fa1aac39844358a6e1d1c3a4874b0e0a11dc3218ae0842f161c2f687e10a7615e46588cb508ce157c10b80f3086916c61d887f48a9f159c12d450b8162274225ac3370fe501260728048895f038c32b42818c060c8414044ab80d246ca007c069001d12560e380b8820b100c022807c800b04141fe90d9096a005c00285ba843b015410e444b89ea10721dbc2d101b90d1e382854c862313e4296430d85860bde31e860e85971a8c2d542818a0e0af213bc061077909ae27d86b883fb)) (q (ReplayFast.packedGroup 6 0xa4c3b1828502360e242218ea2871303b43af411b81da17942f380630235079609e80af05261d8c2f285e7050a07944fa806307e60f0c21d8d0f042703843af41e584fe04f4687828501c21d7c09e8d0f087604f405782930ec6064e1b28eb708823a6a057cdff027a33cc01f827f01c201f432983eb050a1d7c2d184431bea02bc6fc845f090902be09e8cf3007e168c057840f1c06381c2308bc2827b0a64705413780b204ba084c05d0bca179c084411b8fba1d7a088c061025d04261c4844c820b347c2578ce681672454198892a811f179416a8d310d6602543ad40058bca178c16985a30c2a2b84082810902160014192816102d20bcc0478e031ac236446dc83770cfe43641f5864f1bfe03a42f285e7080e234c5b18486811f0414002816115c204442f385e50166079401080370782188c08285e305a600140b481610a660fcc21d832505e6042457081010b46023c3ef8ac70c92194c8b183eb026e121c6be40b395c200140828161022202cc751411181da03a46eb40b385a6178c002832505e604140b4816102122b840808623011e10143ef864922c614cc56381371b0d023e16985e3000a0c94179810502d2042c0848ae11b5e09fc6c085530fbd00a66c383771b650016570800501da39d2002cae10bca18546f78005005200bc698845b006e00842f385a31cea12041e08e6b179a100c38a400581b604140848d6d021636742f286151bde2b8403b8029005e00d4059871b1cf6371c074817b000a39ac5e6808f0c92084c8b18e1506ee0bcc12c400581d200dc01085e50bce0f042078e6d000a39d2047cae1005200bc01a81050212179430a8def02163674059871b1b8e03a46b6808f0086019c0808bcd0c92458c1d380cd070639b48728e70816735b42e185cb062a399c12c8e1504ca084c059410595c201dc2f286150202172c2f185c905a604140e1813d023607640b9832505e604446958d611b72010409980e902834364327827f00f904465708043006a04142e585c9027a046c0f085c305a6178c570807703b205cc192831b05e6070c0a081010c46179c584852f02ae1aa41f9811100fa1cd46be41578a9e16b2088c1050b96172409e811b15c20764311819305aa168c1f984b2820b050457085e50c2a00d4082813f02ae057408882591b8e27dc6ce8def1a7238540d0826505de2042082c1010bca18545708141005200bc6988b09006e00842d18b9b1bfe34ac6b08041020a0fcc5f7807d1bf219248b180cd1c0d041622d85e50bce0f046fa84030e2a04125cdcae1028200a40178d311612116c2d1804317c209fc5cd47158ca60fac242448195c2010c22d8077006e00842f285e70b460fcc5f7807d0ca60fac240843b0e292f865708101028200a40178d31161235f45f0864922c62fbc75480cd1d952fbe23a85ac97c32b845e6c27f0fbd2c2607680e91bae05bc73a414182823b6205ec2f3018602f40e986171d1a0c1471247ed8bc61fb20a0c5c30b921364584814109a12c2657082d505a6136431182850a562c225e1c0ed080e2e6e2428bd100f92c2603b85e30bce2f9c1f98b090bca18542e585c91736046c0aa8bb19bde2e1469c4b9b841e067c0d784c719c633cc5c2cac701812c2626c85e50c2a178c5848ac71b0a37ba5b6cb09158e358425f8df8958f2db42f18ac717992db62f285e3179a1374638823312e52c262f280c1150e1fe46954ae185aa008466e808905a600a401785ad1612166c06e813d038615641f981011d9e077c6c382f3026619fc9658ae10ace3ac422f83d507a612fc1c08ed9082a3a8a570c5c30b961724570831703c2059408d4b0985a6337401a85c30b96096c0ef813f062e361c0b281711dbe355476c8af9897a03023dac1450f692bce2f18325197d2b1e26e8aa48967179430a8ac7008612ca563c0ed00fa194c1f58edf08c200dc01085e50bce1354240843b016a0f0c67784431b9d27c694a848083fb10fc0d48dd2815f17942f382d513e20eec3fb80af078200e401b83890c9a2fe40978555006610ec13f85a303fa34c422d8cdd1d9e03b424086e5244a1f7c03e84b3808234aa0fec37f087609fc66e8ecf1d62036c2d180ed08be120437291d5096615640fe40af8bce17941dd802300c602bc34649f58bca179c1508763189d25b639e87250541077e2f181de8ec700e4012876284ff3b3c13f840108063b6466e895b82e239fa13fc3f304fe1d840a5893b9d46247602e855484ff0fcc31185e50bce3a8c1dd891d08aa0a841c483c1004609fa48ec6230bca179c1dd806308aa0e241e048d381da1f7c0828df48deb1bd40078017802e0f42465d02b207e099479748b98a0e43c2002c461000907e60fc85308e7f1cfc41a489f86922b1a439c90711d624ea431c33b065e21ca411c3fd07ea3cda40dc0fd0fef015c04447f18a2a08040d247e98196025404c82df053d16fe3f484dd0fe1128624484dd0941143e21285bf0a1d1ea657990e88f4f0abc255478b8f4e3e3a3b8cf611fca069c7cc4759834e3d8a39dc95b123907ae0d181ea8e2b0f0c20d42bf8b060afa323c96d10050f1622c8455073210841e244e383fe04b42f444b18c46498a1f6c3a51005052e66e814b1d9d0dbe95584b083b70ff42018bc31d61052e1fe8eb0824700c404c801f012a1d8c3b840c18246) (q (ReplayFast.packedGroup 6 0xbcc1928d39050a002c68084af0cb60fa40d4802915e6079c31185e51cea009c6b6815b0fda14cc0988bb10eae12e40e1874a804f06a402381c70c01002e16985e300020bcc1928d3900522bcc0f3862305321d846f781a5170a256c3f6400183ce00a416982850002009c0058af319a2328c07881c700e205cc64f83050cbe040c6618c9b052a32dc08d846119b101c601382d30052002c5798ca319a20004002807112da095c03a805f0c9901d600082d30052002c579896d04ae1a32038c1c701e2179c09b81b1033e329c2e283768017256c0054027801600a40ad8074801739fc00081e70052001431185e50b86178c2e482d3064a0c24182800b194633540ba8cc30cc632bc013896d04ae14cc0ab8ac709a61fe454340278bce0a1414a8137196e06c410a80bd194d002e0b2800105a6178c1928309001635440f385c30b921344013400b82ca178c1698001064a0c240f382850b4601c46c080af00161d8433f83f307d63b1c26a8ed480e3059416985e3064a0c2406084b9004f188c2f185e70a662f9c043806116da16b423a802680c3179413d40278a9e159c01c8026800300a40008cb300c2389470a816502b234bc6b280c1097a38a2030c1711c290006014800100c201c403ac15d197d01c603882d300522bcc0a1808f08b6051c0f385e30bce0a142d18cd5165a2f9c1f98cd101e2121465f86e3029e47fc64f84af170a326c14c8cae80c300040a681591a72079c00082d3029a056c5968159005239e40f3862305720a145c28def251e0a4c0e08d011c6a038c0d484af008e09e458f8659246a0e5c136877880030a14030807d000201d40b88d6d0cbe059c0b88d3880eb05c4680400180fa01d4030800505a60a142d1813d000202040828d091aee197c6a2410581e201dc37286e3237647fc0828139838e12fc09c40018bce0594029812f033e34046b68e6d1cea071c0008600827b170c2e587ed015e059418b407d80ea018401485c30b960b4c14285a315e6328c6658c9b062e071c071865f193e05a466a84bf027219fc1f58cd100ef117c1fd848480eb00a466e85cb0b860b4c2f1806100ee0c9418d816502e20a1405781e70c4607042f185e70a66020403a8ce71a3e06a406088b109ba233a03ac0f100ea0a142d68475011e078403e40af9a26360432f8d508103343c6a6865f1af901f60f38d550206197c4c2858f1a2901de0f380290c46170c2e582d505a60a1418b8af31a0235b432f8d3900a602240d284111cea1164735844315e101860f385c30b960b4c03080770b96171c14c82950456170c2f182d3064a0c6c2d6802900ea001423a808f03c2337403a80950c4601443b08165082200ec4fb838f08a20f22030c29500520b4c03e8cdd1c92361c7678eb102ca024415681c701e2117c0308d5480fb170c2e58077862e077a030c103095500a603b80e91cfe0b4c2f1832500520c1c18282f300c20a54057800504fe1f7c324916322ea01f413283971c9101f62f38d6500160ddc6978d95036204da03bce7f05a6178c1928029060a02041798061052a02bc0218dc11b7a09941cb91750c9201f2014c0811bc639fc014815d1b0e39fc01481691aaa03a405782d30bc639fc19282f300860504005402980c20a54724806100ee178c1698e7f010202bc14a8325027a062c0ba85e7000a04dc0d882f3050a08540148dcb1aba02f46c6402980c2178c1698e7f010202bc14a8325027a062c0148e92817b02f41bb40298392018403b85e305a639fc04081750bce001409b81b1033e0c9417982b30d1e46ec014418b85e6053c1848d271a6634f469780e9055e185a09ec08105a6178c73f832505e6018414a80af00ee188c08e8175061204f42998b84827b376c7218e2501d20ab430b40819cfe188c0b7852b0101046e04887a6810339fc2f182d302aa05bc0b0832505e6018414a80af05aa0a140408d511a66347c56382150236067c0d78d2306ee062c33e832d227a34f4182861f1a5d046e262820f0386077469181391a7a02f633b91f70aa1020673f85e305a605540b7832505e6018414a80af0086019c16a8285170a390c6c08091042a040c05e81330cee47dc1e78081098a083c0ee8daf0aa23a32040c37f0bca179c05580b107863a741c083831d5a10c475d407d84fe0202030c0af00860b54169827f027a03b403e864922c6018468085e3064a064c1798ce3023605bc0ae8cef0016339a08dc19319c6188c68980c1158e14cc10085e3064a0bcc0aa811b19ce0ddc67541938bc60c94179862302d2053c0b08d1319ce14cc1d38cee80c304f4076827f015e010c03e864b23fe0a143af8633087610fc0c982d305aa09fc14284c7033e04f407680af008601f432591ff0c661d7c3249163000a188c2f185e7064a0bcc0f281fd025e05a40a7816100c214cc6e78e9d1ae60e9e5638389838e04e20fec27f050a04f4076875f087e10ec057804300fa192c8ff86331a8232946a441e5833e10ec0d481a703ca07f46528dce83cb05bc08d8daf01822ad4563411b8236083a0c9ce6b194a39c209ec27f000a179c142813d03ca04bc01280611a3203843af843b032507960cf84c71a1d04f66a6827f05aa0b4c1428d0f098e067c0d481a71bae36ac1078e750237188c0b7852a815f09fc057813d1a3102be0f2813d015e) (ReplayFast.packedGroup 6 0x15410c845f04b615641ea84bf1db6043a007c06f04321aac2bb92a105e6156c20a841107e601542a980970e4a15640079099213e1194083400f817e022c04b81650aee4a84179855b082a1044078800f20c902fe392855901a6025404c80970aee4a84179855b082a10441f980c7020e426405f82850b2d041e08386cb21b204e41bb8ffe820f0f5408d84bf214102fe05f90511f0242547fd82af087e068c83e8359014d003e0e3845f001e12ac0838ffe821f043c370823e8aef05340b28fce8ab7057c0b290028aa71c8411f45518aa209ee02a827a8aa310bc20887f48a9f17b4380405b80b608fa22dcb87066e116a2a4c33506622162299c3cd0e750fee03f83fb00823d52296c9c3066a20e2287caa70a3a2a1a281cbfd18e5140621e857689d342c485a862a89af419c7bd904d20b640ac2a289e089a713844ed44cf965e135c4fd409f9b063e1c4fd88d1013e3062262c33f067a466225bc2310466268a1caca9109ba2a0a082c463020906e689b81b8871f0e541c744818902089c39044b3897612f47e8412f88e621ba086c4f5028e05dc09780350932043413e8da0891b227c59f40fb81f60b3a243c32502ed121645b84e11151120624090ec825f051c0bb864100a604ba240c20504720d4223ec22719d90446873811080f7038403d4245887e0912236c4910d99091622e824488b70cfc446444d867e2372220c93f086b0cc419f8884886710cc5138335109510ce19f833110f110a62f885eb15fd07ae23d8c10838b07140f5427d8c0a09f209bc46b026d003e078800e80ef03c403b42918b8e0a4213fc32104fd109e14a8ccc814303f40504081850a0202206c4f116b91026169829c87f700fc4d64375863a0dd20d9c60b07f502d60d980b4843b01bc10e43fb8bd614021f7c513034902e61f780b887a709c422a40f781ee199215ad0f7032907ae07181ea84a70ad412942918b9e17742ea829087a313fc34d43cf95ae184a1e1c51921f10a061408aa0874f0b5c2da430d8a3213a217dc587086a18a2165c4fb0cad0a4e37f860e85030f4c1408a8d09e20e9a140c281052610a455d429387862ae41408a4907a20fec39b8643079e16aa140c28114322af42fa83d307a20f0c55c820b0a5a069426c850714b62aec30687370c86245c16585f507862ae4306872f21f642cc39b8643084e0d0c3168a3105c61d4417d84c108120a4c206428187a20f0c55c828115760fec39b8643061a2924105831d0d7e0df2186c28115762af42fa83d107860c3448b43fb957a17d41e9852b09b21832186c30d15710f4e28a87ea87a320041e883c3157214bc31c851314b611ec53743d1841621521e1c3fb14de0f0c52d8abd08662aec1e984d909f60f4453f800912962aa21e9c43315760f4c1d3c3a70a5910ce2838cc108531b7442a43fb874e0f2a1e8c3d110a90fae27884ce87a70f0c52d85110a2629fc5378a9509c20e7c5eb84330e7243f455e43d18cda22621e1c505157a0f44295851114fe14c42da85ad01fe2aec29887930f2a07e406e8475082e10741cc8153099e0f0a1e8c50308fa16d429585310a2a0dcc42a43cf8586245a135c51104d50f2e289852e878711dc54643a78416080442a439789c2252a1cac3951922163464a43958b06161c646438f992632642c08c96822f045c350438d8c0a134a129c46d0ab6094a0e5c1cb03921c421c1c3af21d90e0629b827886ff0cc44e243659f4640047b68fc5206240cc21f865c86730cc4497432d96760cc452e4303875e0d42178c2f106062532189c0350072272434383c0861f2944183c3a514a50c0e39582f1073e251a178c3cb0e550b6e863845285ab160c55b42bd863a1d4a159c34506962e82156c7570cde1622149c40304ce16aa05ac0f700b3016405a429187220a5a13ec4f504f90a2e1ca8364850f1c1435b82f10a9509fe2848603057909e61d2854884db2ca454d40bd8606095c9578a1d1a6e02f2115d057209a0cb47f8422587c622f20a1c1431ef23db41438f72842b17442ef8314841f1094214876e83fb124416d41e589da1a620eec5cf0d11070e26e8b64835f1c1c0c9c3990f19062e09285e882c30ccc51541578bba173c18941438286412c147902682870a44145902081530864392823d19fe1fd2022c045080602a2009c72325420a82007c45f038e0fec25f800f00261bd2007c3fb038e12fc00741418aca15a42f0413d84ce1a02007c00f07a104de26083d482630c3c1bc411b870a0f4a082c5a515a503b603780fd01b902f61c686ee815f034404440a981da01fa050c5950111023e05481c0810f0d5432b86c88103009c1998339143d01f603e89a713620d2c4ea407d896e26bc1a289c680eb0cc44da407185d21a92014c48d0a1d009e19b833d066226c2005c039044a0da41e1400581ce10fc22e89f1014100060148001000a32ac005816102de055464f8cd51946030425e8cd8801700a465f8005800a0004005816b02e205646938ddb1aba030425e8dde801700046e3800b02da39e2005c0051a7200046e380c102a635b425e8e7a800b00040b2815f1b8d000601480050bc6179c16a82d30b460004179832515e6002c029814d011204bc0b38d6d07e6067c3f681c71cea03c43ab869307d601dc24284871cda117421d84311ce1002e16985e30002))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0a08cc11906660cc44c6411993660cf4510411781620a8208ac643156216a2089c3310501043e59b833114b1042e0c089248187038430b92f701861cd2083c0b10a3617a40df868d006a05fa080c0ff05bd032e496860c8007000c06587ba81eb17b42c08292817302e47ea40cb8a0a18f2001c0030f6502f629b82e48177144429540af84d23c6a04fc0b91fa5025e41b88511331022e0458f470b0a4262046c5dd0ba617642ef885d0add022e05d88231e7d021628c832a80fb14042d3407788562b6a036c54104320da202ac4f103f1007602a801c80d319cc266401f803e1e2a02ac5670b59012e04b8968803f1dc40d481a11eb1007602a801d0ec201f404280fd08160b740448363050a007c010805300d2056c0b6806d01b611c41bc81b9032a012c03b406f8a1e2a4a036c16d00de0edc1ab837880d30a1402a806f00d20a0c1db814703ee05da034c5690ace007423883e700d204c40bb40698faa054c1b8820b03fe0c5410a81170652073c03b8be700d201b2042c005010a00743b0827108a6159c02a808b03aa135a045c761000a0a8a042c005003a159c02a876107ce021415181d4810b0a6c16d843109ad01b603690a480fb001400e80550ace02843b087230536439422984d680ab05ac0b880550046464c03e80a104ea125203ec0550046464c042876102e205640b581650ace0014179831d011a01f43468c0c80fb1d842b38005003a3394205829b028603d404f84b90d3a01f4045849d1b25027e3b0827106ca14c43398996811b0c743b08567000a07541eb82a280fb3d54046807d1f523ef47c68fa108de0adc07186d081173df4803865f1fad01f67f190111f12197c7dd4071960a30ba02ac17102b215a404480d10506015424c84d080ab00740b881650112034414180fd019e032c3b0815902d615a4002806f00761344110825705061a742b390e50f5a065c1b08055064614c414d814300fa1cfa02ac5b30536114c29884cf00aa027c0a1852d13f2160c0b14055839e114c29880771f7a027c84990a720263e2c47f810305590076002805708220e1c00e808901a205940b8835300e20a0a00ec3870822015c037801d015e015412b8089019604fc01d4055800a015c2088387003a02bc02a855501160a0c0a6815b01b6052408987d106aa18840a0408b8822028400e80af00ae001403783e7011502be20880570aaa0e1c002806f1a4a0d4c26584c901aa05340a3825d0626088c31081e4803b104402b8387000a01bc00e80af04aa34941a986c30aae035406d825d006a0c4c15a8361045641cc82b90750a8a189c5c640af882200740508057000a01bc057808b870e01542b485670aaa0a0c24884ed00e2049c0458223007606ac04c80950536050c2a2877c8117083450e407180aa25ac4c083be80ab26041e0401d80ae104404483870822120c02b806f01960ba488b8314800b01bc02a821900c200140448259019603443928607003a1594045838700760a0c09f80bd222e01c207acfe1201e3e1c32f8fb8803b01540028089003a09840689242803b086402a8259003a1c92025cff120b6400c7bd81cd0096068c0f440f18bde10a2052c45d087e11fc94a80a480db3e1c85590811f72428407382b700d9034e27c8511065502e605c84c1097a41e205cd07b097e41fa054c5811305001600282190e4a022e02a823f0a7a1e2203bcfd71fbe3d5c7e18f8d1fc600547ee406d808e091202cc4dd12b9007610c842f047d003e1058638800b01640028fdf02b241b2002c055043208fc95c801d000a003c06a9242801f0ea400e92a10432096c2b18005001e104402c80d300aa0184037872100da274408a80071b3d01b612d85630ab2117c03683f31b123f747e48fc70116024c08d80f3054a3f0c8ea81d123b5007610c801c801f0864007801d84b208642a8825a801f04bc1d7827a800b086402a8725254208fc2a883a9075e02e402a841500b201dc07a92a1001e086411f83b1075e0ea405482850e4a15442b1827f05321044030806f000a168c20580f106e6082c1b88153003a08547ab8fdd1b3e0e3421f85bf0fc500161f9806f0202054c00e8f8d1eae3f7404580471f86069c002410187e637947d08f692016022c02388ff000903d680781531fc101de950800f00aa086411f83af075202a414287250aa2156414c83f30822105402c80d308be079c07885a30b360d9c07a807709aa42a207ac3f30dca1b8c8ea91ff02363ecc2578f8281e34a84205831d0cd627441bc40d39fb6056483240598432016412c40c782d6419205fc16b20e10166007841508220fcc02a821905e601647db90a5213212fc17f823f0cfe0ebc9658695213e04bc217825a80b3086412d841507e6156402c845f017e19fc965813707aa12fc85440bf8aa2158c179800f082a0154030821900de0ddc11f80bf05fe12fc76d808b1ffd02fe6ab808b1f2d01662a88563001e1054208805500c208640378eb31f6208fc1d483af01163fec05c81cd212a117484d8059097a427205cc47306cd016684a80592139022e1d480970e4204646cf40598a1a02e2007c00f02ca41b2007c00f021604042ad8577038e4a84179841508220fcc10c8055026646ec347808b1ff61d5c0e2819f1f0203d402c83af047d022e08081c705e604cc33f92cb05d6) (ReplayFast.packedGroup 6 0x213a00dc08f010a0bd419b801b1512137453d401b8be2183c39887170e0a14e438390bd0ce20e64027822d07a2137413c8a65003613e466b43d18be214e485e8707009e183c39887170ce2006c1ceca7509be294c3f88345892a29e217ac085011e0bd416789430be2183c39887170a72191c61d8671009e006e2f8860f0e621bac397833b0aea1d3c00d884a85eb0bd417f401b89120e74250801b07b90bd604285f1011e183c3988337187608b432383990e2e14e4197802709f2154a167c337011d0216013808f059e12d426c85f1025a081404283990e0e12f2167c08f059e081425a42cf811e12d425e85f10c1e1cc438b870505ea191c1cc8337197a1542165c5830e9907d6282907083830e641a8408f811e156a09cc2010a2a070405585e9059613ec2498084811f2d042f8860f0e621bac09c81f307a20d140fa84870a2a08040dd81c10c1600240f981f5004e1b4c04e84390be2182c2f4808f059e12745cc8bbf174a0e7c280449d8dd61224874849d15dd0b3e1678acc893b14d42618728890f17c430787310dd604742508a05173228fc1cc839f067a2e943c689ca868b1454100860b0a0a127408e84a106890f4658e81f38a2a080409684fb07a206ec04286d3077233240f941398be2183c3988b410402081429684af090e04e42f48026827307d4375813909ad121e5a085150402081429684af03761b4c3058505090d12be2f8860f0e621c5c3758705023a12bc250853910061de41d28ba5026615da296cb41040a2ed42f8860f0e621c143bc86eb0a5a28f22c2c1cd03a9135e5da8bbd173e1a9c5d441398dd61c142c284d7027116165d187ff172d15e61cc811d010915de51f833d139515a619d8b908acb2e2444944c385c2130a2b1c33d0501158658980088ab721c43f34555866e250a2a9ca25024e288a2a8ca570ffe29a22a7c33f17010c3640183990a7217c42a7830d0aa206045214551926e049c49a454f8a72153c0c08d2d1475153e49a87ff1265151647588730462262a296c23305de24dc25089388a1b109437b86ec8a1715e42d3450396f6049c5a4450188f61122238c471148d130e1718a1e87632b5452240d9891217c406c42f5987614e43238133845a0e6427c40d98a7603641e6856105ea130a07ac54f026603d217dc4fb0da90aae2f982fa83a300c40e8400b8432002a0edc3f303b506b631081ac845314fc1d84051a3c200843b5862100a2014c6a94105855604120e8c02303a1002e011800a810f08a404344d389a627e227cc1171a52142a276c70d050113a65388a3b141e12ac53944d389a6279226bc8050b721c2a26ad277047e1cda267ca8106622d4a266c5050402145424e44cb97ae43a454244c989f21b5225fc4bf1656292a25fc32f101912f619b8a9c85ff0bfc5928331148912be5de84a1176912ae2c184e8893b121c36981ba87df082c1f7445388a6127441244a994fa1374545449f884a29da24ec3331081126619f8830892f0cfc621449589ba2a1a214c33f0852209a248c811066a2412246c33f066221fa241c4f517e91206623849e88ff160c642447d961a0cfc44b4259844e089612c822485370a6c5ff889488e30cc419b8b26811b172c046446f923627ac3ac8fe688db2f1c6144465867a0ccc51643bf867e0cf440742038406203c19e881084070cfc1a088e4830f061c37e4145828a09f2040c3bf145a0ccc4cc4027804e0204101898a88a70d0421fc335131110be1d28bae844b18141124429867a20fa1f5c37707d5105629e8ca887d7267c1998a3287b72f5c54b43d78c16353a1eac907067e20521dfc331067a26f21dbc8f7067a244a1d8c3ab21d906e60dc81c087530cfc46b4395828e0faa1c6c99b066628ba1c3c33d066226fa1bbc33d0f610d9e105882a86cb0ec41a842dd819e0b7219cc3391231016602c895286b30ec465e435589ea0f6a1a9c39518660cc426e8b5e868b12a451f432b8822001445e406d8bba173c03641a186a20eac0d0431784c216d2036c06d062d0c4e27681fc80db01b412d42ff865e0cdc51641a584160692175c50318b10ba61748331067a23a2174c90506662392172c8f3121d0b6e1cc90e8856b009c669429f853a016c14f42b38002455a157c33116dd0ab61f1863a85532abc152c33116fd04a617581288543141436a429b86760cfc522429986ae03720e7c497039d0a0e15c872684ff047416641d78b4e0aa407981d684f70e943834257a1f6338209bc511026d0956273846c826f139c295410b826e1f6c19a810a826f095409b810ba5462cdc59c85390bd6042a12ac66d0f5d092e26c86d4848b02c428d81bc844708b4111423f8b060452115c22b15b208ac1598b18845712341a2889f15d5042e0858a2084470e64384422184e619a20d3c1a7098d08561988924841b03e416f42058a3213ec3e241e7867e2282025c04b067e0d044c6404b908a0cf441640038006012a0f2c00309010756001847c83a3000c18941cf8006092a0e6c0030409071600183b68373000c58741ab800606aa0d1c0031abd06860018686832f000c3904195800634c20a9c00321dd037600180dc8077000c01d41498e1e2b6a0a1c7170e1d0506431888b067e28e209ccb9503862e6209bc33114ad04ce13782b90f0504c62de8278824f1ab4342411b8466)) (q (ReplayFast.packedGroup 6 0x10061ec833f086e0f642f8860f0e620cfc17084011182101624587290a6a0da2200c3d90be2183c19f873708563434198898111010f9610581fa8707183c39b842b116a26041c143d9850212441a683d91302214a1ecc335130228ba1bdc3d1067e0cf45eb883284c7012c27083d083cf2a8c1a68a9e816b0cfc40f40af907e261a042c36507ca202c1ec843f03ce260402682d3015e1364042837b068610142f8860f0e5e43ec2278ce0810b03dc05a8084815f202c1f281e708121c8c026876108020b4c131843f07b202bc0b7837b080a184c39790fb068633844c0844f867e1d220f3c43f07b2079c202c33f10cd079e21f83d903ce0cfc45541e7887e0f640f383d907ca10fc22785f108020bde20282b908f60bda227c33f119910fe1ec8a1307b2100440583e50be2183c398871714d210fc4c08409153e09bc5498281084a1d7221fca6915460fc417b82b9080b0a8c14e87610e46236a200c401080a10de1988812880b0cfc200c3d9122107ae0f5882e87cb10041f2843f1049100619e845287e311ec52b43e587b20cfc41a418383061a0a1ecc26b10150f56262845287a3126460a43b186de20d419e884e86df0d0419f899683d70d0419f898e8197169c06581eb17ae302203dc36f00f50e762708bd687370d345b94391969e2d445a9834d15950b8e1718598870720644598d0d10c10d862818b5082871f840a18d0c869b1eac1f88d0c829314e42dd814886772f5c6054329969a13745ac4313851216b2186c391043e340a181c30315ba223a181cc3f13da30f217acc1717ed0b9e2c0847e80a7014c86542dd8aae0ffa167c3a10746277a0c9c621000e28740c942b18b82196a046c3e50119007e00f892684f70ffc2c98138839f199c0e7803a827304e413d840508023d1a13dcf37080e423a0fac037078107be869834c8273424485284031e91007e00f826508dd04c609c8130815f02bc3d28f1304ce4092057d037015e40620d7c5670511064e22c85268273113c09c40e981d207ba09ccadf180d04de2c091ea826310dc602412b86fa0de416e836081eb1c1438b880319f23482056c12d0271006e00d80ad141a0cc456240ad866e0cbc5054085869a176c194401b803623c2027c1310d45006e00d804f0be203d4307872f2166021200dc0f5003607d43b6404f826e20ac02780ad025504de02780f50256182c2b084b48257009c02780f5096a17c40d782fe81eb009c2ad801b03ea04dc00d804f04f604ac305831301ea2bec5d98d68826f17c400d804f025604dc30787310dd613645e0819317ad04de1898b1c826714e438381330ef103d62f8860f0e5e04dc07a8bca815b182c056427b804e04ac027860b015a156a095c01b009e04ac2788c368257006c02785650be21b04307873117921c140c98802809f013c095882a847714ec2c68ada810b0cdc42b8ce91139013e11d804f0be2183c39790b313de33a425f404f810a08ec027860b060612d2042c23b009e006c04281f50aea116c2f8860f0e621c141f6855480ef2f5429d858d00ee1cda11dc12b010a006c02784f10aea116c11d83b104f60504270860b1ad109ee12c847d0c160c9412f877307a908ee2ba85f104f507d627886da826f2edc5258bc503ea2f4a095c04f0a2a0804931801a810b013c09b801a809f273402785690aca013e3b6804f003643dc3058bb30be208ec30782590e5e0214521812b179508ee2f88bc90c1e14e43988705047609e45d3423b947a2b3c49b41f58a76122c600404f8eda009c027856483e700fc0f4412b8a7630042458bc0809f17c430687310dd61cbc027801b010a130c047848b17ae0f7429d847104b21ebc1cf80d994760cc458d408f96422902042d0f71639013e013801b0be2013c04283b10aea049c22d408585fe17c430687310e0a0c32027c285003643dc22d829b0be2191c1cd8c3b009e183439887170a721cbc047833f066a1e145208425010a123c17383dc811f17c4323839b1876013c30687310e2e14e43aa884311220cc44d58425091e02163388d210cd20ac41ec401b859e021400d808f01b207cc095833b0aea1374425412b81b20e7426e84e10fe2295206cc34501b2295c1ac856881b3137c5434085811e12d4042801b011e182c18180d90c6a12ac61c40d9811e006c17a808501b20b3c305830303ea08042f48743023a049409581cd0476122457b84a284772a3c2558a9083eb2a042558a8281b3021417a801b011e08ec167860b01b20c940fa40d9870617c430787310dd60f4453287a901b10f4619d884b0d4e21121c1c33b109108ee04282f50be2023c30787310dd60b3c11d838319ae33d44b386a715c90e0e2f8860b099a047430787310dd6335c25089668477023c00d82f5010a0b3c1c185f10c1e1cc4375860b09d20f4411d84ab152229843538a8284772a3c11d8a8087a31d0c2668125025616121c1c60b06071fc40044085811e0c0c167808486070f4417a801b004e182c1928b13059108ee3538a5c815b00241c183030a8202b42b0823a81b317c4307872f0de21cdc2158a6314ca294406c8a6c87a3006c04782cf05ea182c1978325144617c430787310dd6121c1cc8ca507a1121e876828b20ce109454943d1a0ce132c24f42f5811e006c17a81f383e612d217ac2cf011e0cbc51540858676) (q (ReplayFast.packedGroup 6 0x49dc3988081001e01b419e80cb067a49dc3988705066208cc2a689b7074a26d2036d2770e621c1403b806d012e242c086890c812f49dc39883330e0a1f6451283a5071901b603b806d24ee1cc40738231054202aa03bc06d24ee1cc4382898f1322239404b82a1021901b693b87310e0a080c03b833d067e01b203bd2770e6201dc412811106dd01de3828076822349dc39886eb0e0a263c4c881c3012e01c44c94081801e43fc007846480970ba40c3800f010217ac025833d18820a02025c04b0312265a086c3a500d21532025c04b001e027448080e7a4ee1cc410183b701960cf4486890b04961ab2065c70511da2394477804f874a013a057c5bd0d45012e02580cb09f61b54057833d18dd02be27d86d5015d032e025800f01ce303c28a810d01961f642fb83a51a3504364d789e313d217c409384e1034a2772073c04b001e303c05780e70bee0e941a088ae81cf003c60780af096e1534065c4230e6e02ce307833d105102ae382833d01561532057ca031079012e025809d85f60f52025c00f24ee1cc4382804b013a119419e87d9054202ae0558d0514c502ae6128306813b012c87f92770e620a8404e40a5874a153204ec705013a025c4eb84e10ff502764c889d904660b3c2a64097874a0e5c2a682331319012e04b820b0095025e93b87310e0a025c19e80778fb20d041e883a5108d012e87a8639009501b60da83010a99012e93b873104c60f443fd804a80b3382c716826519b900d6140823312f1003e4c0803500da01643b281e512fe0da400780770b9e17742ed825b027e063c94f831a80db00d4057800f0c1601b401a800907ae184c39887370dd6190c25f89ef0f5e07042f580cb0606161c2c18bd718c9021e07380a480db058401a4059801e009a01ac80b001f2604007402d863a1062007c035005a0d64007402d80ee003c01a82a100da02ac1a1802d0572021c1a8839900b206cc30687310e6e1cbc3758643216606cc04e8bd721d2120462586c71889021e18e8364805b021c016829c815701dc15e800e80b331441a9832900b20cc414082170951027618185a9099d021e007803505420212036c00f03fe01dc18e803505420fcc17985e506d219e41d3835112fe021c12d806d031a17542ee85cf0a7e1cb41d983570252051c3d68197043e0c340a8814d0b7e168484d88cb21564114850838504a5003e007891e810f0da44bf825b02ad003e007803480e30c74105810c806b027426c80770c16021c05586d500e20b441a887f702f20ee41d689a5012a068c01a81cc80e3027426c80ab0c16002436a8077016e182c0388163165e07fc0fd40ab810e0cec1d8826b0591021e04e84d900ee02ac059851906ea04b40ff8087037502de18e812d03fe097405b817c8157027403b860b033a0a8c08882fd027602ac04481788223067404e80770c160a8c1e484d905fa2f9c088814703dd067604e80770c160b2417e816309a606740bc831d04e602dc89f82408593098c04ec387059201dc04e837b05a20d443fb831d025a07fc1e1913302e507360e6836884bb1464634409d8c160e1c00482c905720dec1a8839913920584346809d04ba2a9c170c33116f1097687e873108721bac1708d1d04b90dee305838700120b2415c83eb030e34740bdc3d9050105de1bd828080a7082c0a3817709e2014c0bd438785920f5419dc2d106a219944d242c9930202cc05782c8816702cc3e1891e859302cc305833b070e0b22036c06d06d10e1e03b80b306cb25fc6d085dd06d10cee03b82fd863a1f0a0bbc20b09e2051c0bb417989b22f9c0ff82fc822313645f38111063a05e217ec31d0c8102ce18e8077816601dc17e8a1284bb0a041c3818586622d22059c01b04ba01dc0c285f106760d44307873108720e64059809d12520cc41b2890a81670a8c15c8981052602cc2c0896e870f281c2244365888e25bc2128960867719e44b842e180e20cec2238c79084a317a042c189010901de0b0807684bb0ba40c2c077030a02be0578392830b06141b28387130201dc2f281850be2097430780af0d9e1cc41708405072109761b2825d09b201dc00d818505c21b544c0838718f2317c5768c7484bb09741a8439198ba0d3462d425d830a0d9412e8387866226041c8425d930206141cc8077070e179405786cf044e09742f8860d0e621bac2538bd705de406c1248c5a86770cec60941cd8a820734055868c88130cc41944401866226e21edc5e50d9d0d9603b860b06ca0e1c33c801a870f26040c283db05c20cf4198838713722bb44db43db830a0f6619e89c083cf0f6c540418580ee06140b082811302079a1c6c98f0666288a1c1c995066628a21bdca8103f62a0a1b2c3650011061600d867913020a0466f8737030e0e34215823a82c3179436780af8baa0da2042c161132d01de1c1880b015e02141e88383101601dc057c04d074e19941a84077815e01dc21440af80ee0e0c4bf880b030a02ba03bc07710160e0c1d383510cca0134229407780ee0e0c40583a706a21994026849680ef021403b880b010a0e0c2f8860d0e621bac1a8867907320dea03bc9811016138419f800f1146205c452807709090e0e220838307b20cfc5078281067e284421289810d3e285a1ecc86b10be219421289810d3e21a21c1c3d9067e021420085f10705) (ReplayFast.packedGroup 6 0x5409785310a2a082410580030222005c017c02f007f14c42958515186e005407b81f900061d94151819508ea031c20e401787e60f1c25d84e50de645a400b8695083a05ac30d402f85b216d200ac53103f214ac28a8003082e082423a83670eca0372001cc37002a04bc0fc8531041600542da84ad0a56145405d928707e643cc1428003083a05ac0af821680070a141f985a308ea104400180dd005e162c01f8f551f063e147c38ef308ba010201fc03f008e3edc7fe81a71e8d011e04390a121463d0c1018bc2807f00fc0238efe842f41b43899067010e3dea00ac5b5095a14ac28a9287186e14c420b841f08ea10c40b5815f00063e9c8398ff120da419c7bd801520b5080e2308467213d01060208bc2817b17b405e8bd4839f08f47058193918e064c45f8c9d1341064e4ba88bf13f902363b0808901a2446c0c94033806602340e741f5845a012a055ca5506622cc2015c02b147100ee11c8237007500362e785dd015600320f9c5ad100e11cc43790ec83df07bc4be8949104214cc4af41ef803e21b441d88591176229c46c822f079a092480b417982f221cc522822f139d07ae19587f483d3279c61a8a7a83cb0cdc119893c83bb01ac05382ea839b220c2d641c986b6001a066c45d087a149200bd16322d2130423580170199070628487d2817312cc05c40cf819e0b7a0dcc02103e906ce3138246831708a40c581a0835713f488041a1844e00ec11c81a0834714443cd405389e21b54029419f8b0e32220cec1ab08a9014e1358052831f0a04119818e832f0b9447982311329063e140823511f506361d18a628313122426d870a830f152451a833f110d05f60be89a1066628d20bec33d06fd05ee17a8c7c82f3151c2a2414f95660a0209fc7610112015c22c40db81b61682085c0a7003503d60b781690bd1038e2c186c701ea1d1a069c51b002206f4092913681672d8488840a7816e034c05384e30165029e05b81ff016e034c05980b10a3606f492780b701a602cc0588285021610ec1b1819f02f2136409f814f20063dec82b81c901c60ac4053414f8a3617a40a790c10d8a13420bcc0b10bd20a141b1819f02f241c480190571ef6059c0e481e9007e3cba0bcc16502d2403c8408f871e9207240f940b3821605ec0bc873124ee02cc4fd41798a8e1c14034877882c701a4705413f88120d12085c0b7040e0f2c069c04b045a02dc08584d902c6034c09f80b7217a43dc078413f8b6e183c39882870af20d1a069c16302f20cc45a2804b045a04fc29c80d318f504fe4a2813e82f3042c26c86d5016d058e025822d105213b2085c04b045a184c39887050ef2058c198854d02f22d241cc80b70a8e0e8465e810a82f3012c11685470c261cc40b185230b6e0cc4382877906c105de01c8ac882c7012c11686130e621c140b0c7790501055e11e804a816f02dc4054151867e0be2056c0ad00ed02de0a880b70159054603b80b791320f5493b8737047e110493b8899016e0f5209fd0bd0be22c2a09dc3a3073904a61a18256805314740144127874a1292088c04b101501c6464833f1539014e03880530f8504360ee910a81cf18bc0dc40ab86160c6a04ec7791131025e246881c80fb0cd4408406d867e10da025c04b00fa0b84036404b81ce025c00780ab0095025e073809d00fa01b43578331012e2d52073c07d00da02b619f83311111027603e806d001e0a9203ec06d001e01f415792770e621c14198892915c62dca03ec07d0096003c04e80ab899202b204ec07d040e02ac93b87310e0a01b4025828506c6039c086804f01390436086895703f62562086c33104661de45a840e780fa081c055806d001e0cc45be81fb16f5034e93b87310bd6013c1988929159e2d42065c331168502ae03e80ab009501f603e891e813b02741988233015f1de45a4409da4ee1cbc85987370c8617ac4a8894f0ed21d9c3638cfb1a2e160c285404f8e0a013a03ec06d001e09ac246807d06620cfc43a407da4ee1cc4382833f066221dc4098655074a02ba036c06d154e01f4036800f14e62abc1028a83012f0e9412583ce80fb01b403bc85b066a28da036c06d009601dc06580970502027453492770e621c1440183990e2e14e439b86430ffe01f465e8a5c813b49dc3988705013a29a204bc0cb009601b403b92770e621c141038515012e034c14087ff03f60c4452e4097809601b403b82070196025c53840d3840e49dc398870505020fb40bb40cb809601b403b80ab85a62c541a185af216d01de93b87370c861cc403b8281019629a43828281100614e405540cba4ee02de03a8736813b0fb453c407585a601d203bc077013a0a02055c717088201f62c1807c813b0f94220407785a649dc39b828100eb16bc216406d809601d40078a9d00da003c10380771556025e0fd828081030c7473f407785a60bf203ac075001e2a7203ac00f14d6012c00785eb00da01d436a85051556244c17b8a5880eb1454103867b0fae493c33a86d480db003c40e404b830e0204025806d012e0cf403a809d067a23d41ea833d24ee1cc43828331046615341d080771365027617d833d03d60efc19e92770e621c1411982870a9a0cfc08e83990742034c416409780da020404b809d122249dc39887050f3a0a0204ec09d00d9025e04e899680ef13fc05b406d8096)))) (q (q (ReplayFast.packedGroup 6 0x2a740148aa514260d3454f853d010a43b41cc8155044e1eac39886eb0bca2d1c01d82590066005c48f403394d20fc41de8ed1006500ee6cc8a87068a43a2014c0291b322d1c549848b1222284c2ff8a9f0a7616042fd82e3001100a60428015153a00a401d8a688053005454e8a93021a295c23d842500de0e64275802880df005454e8a130fea2a7c0a1891080532a4c543850f041d00565098b47014e2a940458a87002a2a9c2fe806f14d214e42c18029152501be28b8aa700120d2c0714015950e36640c48a57168e00544888a9f154e01bc155408b968e029c3a28aa480f31f54552400f8012238455392770e5e42cc39b86430c0e14f42f28aa30f1e00bc534800f050233141658a5703d6075403c8d6300dd01ce004860f0e5e42cc5518a9f154e1c742c3834305260ae419a855d109d002e4bd80ab01510026004807301762ddc05f8b6f001616c46cc400b80e602ec5bb80bf16de1fd41cc8b790a7a002457d808b093611dc5ac82250016111205fc08b024101ce4948b71011628ac0398124811702146138b230cf2053c515808b16ea0d8c17987b90f7a2dcc5bc8cfb24ee160c39b8733216e190c0eb400981c200245ba80bf15a228ac19f887d066e0214591802f063a04a205fca2b05e602ec5bb800916ea03840978928801302ec0708009017d03865b78a2b027202ec5bb891f01c2047404581ff0bd21be2070cb7924ee1cc407082868083010448f41398272053e05d8b7680e70cdc0398b2282732dbc59a8b45074228ac5bc92770e621c14070854c825f022c305812516e22b443d587310dd60cf44dd812f166a1cdc3218931002e2d145bc82cb16e504be2d882590fea36645ac832905b504a65a28b3508f641b2092c08b025204945ba412996ee2b44124808512622f54169872f02522c52092cb7707362b42090ca2b014e022a070c233125102ee03980ba817f2594515403b8a2e00ea05dca2b01170cdc59140738646078c160405d8492097c81f404d93a616a2010c0e10df60fea00fc1f50ef100362c6823b0abe18aa001c139000600342e684fb024a173c87689c902aa007c2f2812e801b049409c800309f6003487681551392007c00181390a0e0024405400d8baa0f6c29e85410272000c2ea800d029e007c27d81250bca177430e84f10522022c0a0401f89f6049418c8072801b00341a882390baa0f6c1ea400d8baa179436780030a0e14f40928063001e1f9402e853f027213ec13b802109e20a442a0814f0242003400f819b0099007e007853d05220a2c2a0801e801b000c283853d024a018c00787e500ba14fc09c84fb04ee13c4148828b0a82053c090800d003f05cc57a825b003e02ea006c12500c6003c02e853f0272000c27d8277004214f4278838b0a0e053c09085e502ba14bc19285d506161f94148828b001a02ec00f81e1153102ee46f88c5115a02fc05d404d809a0c7412d81ee82ab06dc1b4414f8272049409085e5029e0da41a885d50bba173c02b81a30c39053e18b8139824218e206dc0db0b5904be367880a824b0f2c090c5e5000614a4090812f0c4a34fc092412f8242000c2da85290bca0dc4312812583e6001a090c0030b5a16d429481210bca00ec87982070c4a4a1c0928458807700ec3414003800616b2092d165000e11cc50e412182421af42f283690baa18c2090c20b0402048429580b9113504860b6852902de060a06ac0d50b41007e00f873b0fca257c1e68948823f1fcc48188e7046a248207dcbdb12ee27fc1178aae81ef064c6f740418a360102063cac1018e2a0407b811f0afe053c092839908ee03ec54784e102420cb208fcac124ee1cbc8598a33152e1e8c65c8a1b15462a3c08f90e50729049656080f70fea053a08fc0f71582179485b8343000e1b3c22040fb818e43f432281e681ef12fc5518aab01ee2a3c0638a8109ba202439886eb01f626a452e40fb81ee2a3c0638a8109ba2aac40487310dd62d941f78a7081ef2aac55184bf014e014e18e8052818f031c55140cd8e0e0a02063c26b128102fe45d83cd114d02ae055897a8177109484a40b98a26145408840b387be112a055c5870b0625e204fcb6b17a2033204dc43b0775021e9558632808f355c6aa8624808302c41e2403f8b3a41d201dc5d521da0ebc01d876100f100ee03c881b22dd00be2f280b1005e42fc2ea81ad21d900be00b80b10a3607c43c687b70f420eac01781bf020e00ec0598b5708e61e0c2d68100805f1e341d5851b0f4204940d04017802e026c5fc401783fe062a00ac32306d5000e00b85310a56000c28a8c37002a044407d80bb005e018c13d402f8a6230dc2958515002a000c08880fb0271005e29580030a6214541058140802b000c2988015005e03ec01f8531002e16d41b990cc807f09d416e8138802f09d429890f1219a13bc0aa86030626005a017c52b0a2a00fa00ac52b0a2a0054017803f8d72226a017c003186e02ec1dd853104ea16d487890cd09de180c1b9815502d60c4c09c8017815607e41af822b0172027a00ac6bd186e02ec001852b0a2a26042bf85b506a20da41cc881b0aae14d457e83ff0a86297c5ef88a717ca2fb4601811f0a1a1292001c5b5002a000c298820904160b6401f83c7083a05ac83940158a6200541e380bf083900562988209041600ba001cc370a56) (ReplayFast.packedGroup 6 0x1724005814704fa00dc00692b705e6188c01c8dd7080e376c0b480e7105500e62e4800b04fa00342f2823d256e12e42f380391bfe33cc6b0840708060e247018df50cee05a41dd91ff1a5610ec0514039a1e612c42f28068806f179411e80691bdd00d608082f3001612e416f820d0816037c01b8035001a378c767814b1cfe159c18283091dca3a4c6c38463056e049201ac5c9006900de2e48033006b0f8c05440338bca009c14285e7001a3b3c68c8cdd0806076c7518059013601ea00ac5e50bc6073a005c015001600c62f1859d071e3b92005c5e7002a17942ce8ee5060600c49598e0b006600d408580530e621c1438b8381006e0a04119800a806f14dc13786230b1a16042be8803158230842108399046a115c14a8a08806b00e42c68581191500ce2ce8ee50bca00cc01b8c8080674acc705826f0bce167477283030572188c08580530e621c1438b803510060fb43348399007e10842138456806300542f3859d1dca0c0c15c85e51c9200c401982811902323c19e85eb24ee2804398804f067e306c46a811704461e32019c5e5006600de1738c828067179c18185e30216014c39887370e0a190c1f6803f00a200cc026803680a315cc08580530e621c142a5822d10060e6438b84f923be0cf4556403f983e33ec60e403387520cfc09b40318bca00c42c6858119162b0408580530e621c145c183388063179401c8031091600ca01cc19f190d00ce14085ed021614dc029872f07ba0bb485e403198da161c63540158bca000400a8099012a1d047058e491a320a3c06a877d0efe1dec2c68ee4802b005406d803101da2fbc0324031802a056c06d801501fa2d2a011c14d02b2030200ac015000217942f185e7004600c41b1823d0066003466e80591c16010c0c980fb014e39fc4aa89130e3e13846f1833f03960322019c03109ea048c2e185c9160e1ed40a940318046005400085e50bc608f41928af3207e37bc13282b4804700042e580151a960c7495b85e5047a051c17985c917f605a47168cdd1aaa382c68c8d870206030a00ac0010062005412d8023007213d42f285e7001a0f047518cdd039a0fe475840318b86172412d80fd004600c4044825f05b2051c35d835505310056000801504bd00ae6b085f91a55005604985cb0c821864348400d801a034437487ae801b034400685ff0f5d00365f88637002a003408c802b0f5e07fc3eb402b8642034200ac00d0ab24a8c068832d026200cc01f831f00560cdc00680d10ab21674098803f063e046c1908e82801b1564006859d026200540288250802b034458880d10b220214006839317ba156409892a317e62fa429d8015001e366438c848b08f102162ac800d026203443fe859115cd0036068800d0dba2b9a006d2a3021a16340688559023200cc082810f04be09240a4800d010a0b4c08dc591173904362ac8033020a043c12f8ae917d60924042839317c6122c08d828080bb156402e402b947200ac36b40d181a2043431b40d1967a048408580530e621c145308c0501a21de2086c12902422cf408580530e621c140938803073217ac38b81190266043462485d7072504a60908b3d024e14e42f581810065049e14083311671048600b810f024e2cf41408003065a04a40198a610082048451c4129967a0a040a083e514c1049e087863706622ce4001832d0f5e048659e820703f64a8a068c233006502fe2708d9880530bfc01480be8197032c06841058006005a045c08b1515006600c834e81270c74013405381261a2c029812680330064090405380a6184c30785ed24ee182c0824127a4ee27ba082cb2f055a31da048c0910209049604886d08243024493640c1818239e208acbcf085e2ee2086c30f07420632079c0e1070503be54b833116d103965998b1681c72c0c631877312c5038619e84008183030469c409181c2024493b80e2812701cc3094091812203bc398809301c903be077833101c2182c01b8003005103be3e580030011024e38b867101e50246048809301220a02049c3310f8d024607180e1012602442bd927681c3038407740f382261f1a077c6d90f0e0cbc3c040e58f820cc43c840e381c61f3a070c0170dd20382071c3310f3103863cb83310f99034651d832f1445032e1988337163502de28880b70d16139c0fe8255194a072434140b7a1ee226c05b829a8177032c53340ab8bf2361a054c4f50fdd016e10c805a811b09e42de812681170cc45ad408583320146028808c80e7005c039826b00f3005c0398205101501ce039843300e613744614073802e136436d406f8cc203cc0728ef080830b0c67d40118a3606ec00887611afe070427b86d2806f031c55f4007a49649a40bf85d92266173418a816b01de00dc6bd80d103b2001c66781b304a100ee19b854e8067085448440298662003a00bc00f0662002200ac53b0eed003e5a3800f154619e4042400f850202140078a9d154e160c08a8b47002a005c552831f154e160c88084d9001e2a7429c86ed005229a42348a57035613cc6cc8b65150d00a60428aa7001e010454e4017801e2a7404284d5154d003e00a8b47002e1f5455285a3001e021200bc015168e01e454f80150b462d1c2f68072802b24445098029154a1eac39b8643002a2a741a68a9f002e16c420a8a5714d20b2c5534017802a)) (q (ReplayFast.packedGroup 6 0x6d400b866d004d008601380a7063a063c2a3823d2055004e210822112090016014802700aa182c05b8147004213c4304863f0c4202e428a87e90c2a05dc2c58175000a004c1ae82c68043007400b820b101500761008016802b18843468da30379000600090be8027000410e401180021892005c0e50042004c00586e71b31002e008800b00422582008c021003a2c02005c00b002600743a283230f920174045400b80220054006839f093610ec009800b003a1a9c37681ff0646190c1be82b900460eec01282d30f9208f412f80e3032e40a2012c02100220054006905908f6317a011c0110026007400a800d020a1f2412f903f04920ed4633402180261b7c0054011804202ec009800b003a00540ff83231a220044069812b03620912010c01500260414660800b003a07fc19187d70f92097c11e80e3032e00840088b1102ce0642010c0e114cd00560098cf1002a2f04009800b17b217342c8401d8f3e004e00a8013011d005619783371451004e0798013003a0cc400a401d826a09b493b872f216617ac005828119f61b1c141800e802b04d413680130016002410381fb16cd004e33c80ee8017002c198884c801721ec19f8a288003000473f816502e2056431180471db2361c57c8ede8003002c00085b4801700047308021003a004c005801519ba3b3c00080eb03b600042f2823d053e08442ac80830c9245d41278e2c8043002c0188cdd04ce38b200ec0010bca007411e821b25860a1432680630042396465d8cfd0046394a010c021003a086c32680630bca08f414292c3001633741338e2119ee386c011c4430806084a010c01d2586086c326806300be00f42f2823d050a002c000802300de337431184590bca179c0128e211a1e3a6c15382f107e601fc01086510d6a0312012cea3008a192c8ff86331a31008e0008e59197633f47298087008900760008e61002b33740058e2d0026002c02c8e0b008615645dd869722ea47fc324813d07e6052c767801d008a24ea009c00b19ba38b476780011cc2099c19c85a50b3a3b92005c0010bca178c12180130e7a33747308ecf002a002c705829d04d2064c47e88f911ee169405e400b8002179410c800a802b1794142823d0045004e66e80130296009401885e5004e08f47678eb1002a382c22f804b04d2010c21d8570802700c42f2856719ba3b3c77280670b4a0ce41348e7f1c16076c015805b255e004c7518d191d2600cc6c3402599ba009475840338886074c0484025806215640008ecf0296003420d802b0546382c0848043004a3b04358926080630004730402b80c60182012c2690d01007670580011cc217942f182a31a32009c0c9815708760122009c0010bca0864184872300170a7c11e40018002002c00e8025035e00ac00940258056000400585c70b8600c46568cdd004a432a018c01d00560004005828900273ac466e876104c2004a00ec02b00020034005801d19ba03f440d80891d46009414b8eb107ee256c76c401d805600042e385c30ada15ac66e80fd0112009400e402b8016000401882710c4600cc01583d28067002c000803104e217942f383bb1d823b3c04f8ea280633ac4000800d07fa3b3a015c91d08a1008e724828d1c15004e00686230bca179c7678cdd07ea3a8c1dd81b903a2015c0ce400182460fcc0098031000203f407f80f9083a00dc0ef82f300460a1401940238bca178c11e8193004632bc6dc816902ba00aa019c62319ba378c68c8e7f098e05a40d480468003000401886230bc6069403540018062005400082de80630fcc005862300620bcc0408e7f006605c40b7816902ba33746f180ab008d00c600980310036188c0d24031801600c41cc841b12b6105a018c5e701e21794085846d0c221cc437585e70bca36648748c4c80270fcc0058623002601cc73f8ed902de104c207816902ba378c66e8ecf1d46011c6c38b6b0bf2071c32782f307d2077c1b180e88027178c009800102f9004e01a862300620694009403187c200c2009c035006e002c01880dd0b8e170c2cf856d1dca00e41ab80131dbd00e62f181f706f23a4c18e87231c920c9c5c98b8f0b062e2a01bc2d1002900d62f18a4c806701e476c40138bca178c0ee400b8016020400940238bca178c11e80f680171794011823d0026002c2f185e70b9200cc7058193014e07a45fa800d09c23b62019c5e5047a13c40b14023801600cc01a84b90b9209f427a8022806b00cc05980330026048c00585c9028a0712019c03500260b4409180330bca178c0068037038a1034767817b007233740ed8e0b12e6003c1198c708073188c09f4037801a002c2e385c3007d00d600981230016171c2e180a7006a012c01b800d0072071401fc3e70ade02840a540398bca39fc00685e7081a02fc76c80f500e100d600980a7006a00cc00582b90bca171c9508d350afe42dc01c8a15069628b201cc0a70bca0cc465a8b7c806b004c01a80a70bca0aa201bc00b0b92120a01ac5e3158500ce000801305ae048c2e3800b01ae03742f2823d081a058a009c0350072000447187e9006e002c2e480ed041a004c2418032807300dc2f183250bca08f46f78179023e0d7c07d83491ccd00d601a80378566033a01ac5e5006a00040f6823d21e60db407684b1006e01a46574037806a000487981ed0962) (q (ReplayFast.packedGroup 5 0xcc40008009000719b4001400180022932001c1870003005c00080ad000219b44f7400180020014001800b000e2262005c435018d001e1f2880b000b00040018005000e19b43f8800d097e19b447892770e6e190c02082cb01b1001e002800700160afc2b1400b800e000401780050016081c0fd91a8801749dc39790b3001633143df400b8022006c179800b0a42147c4ce804119f61dd44c582c505760cc400c4011a4ee1cbc85985eb0d8e2672003c001000600bc1bb80c68003001c0008096800f000417f866d002d00164918005001e2414336807c800b248c198806d0cda0022000c10b00a61cc43828001000a001c08840058022175c1c980048023042c0008015022200140968013000a000400a81110022014c3988705059a0e6440181e50501005600880530e621c14002822d0a9a0e64624880a8027014c39887050a9a0e64002877900220584143827f10a9004602987310e0a0014000804b045a15341cc8011059a058408e82868023014c39887050002012c003c22d01390016085854700a61cc438286eb000e00440098015003a02340e180a505de0014513401d802a000406540158022014c39886eb0e0a005404683a504f202942db82ef01990056000804b0002014c3988705002608b405740138022001c029872f21661cc438b8001002600542f5801d003e0cbc5d686c7064e0b5200fc32f175500760298731074a013c066401580264a74009800100a61cc4382854710060cbc08a40138226014c39887050002007a008c8c313e619b46cc400780a61cc43828011045a1de400388f08023001c02987310dd60044006800b027627ca008c00102221fc400385470051001e000804b000e004c169802d1185001e116800100a61cc41a383a50e0a1de40c28160800300440038011003a000408580530e621c1400a4007800e0076000810b00a61cdc00980751131004608580010042014c3988705002200745718898803b0004010810b00a61cc438280130a8e02d43bc84d502a100563bc885480230004010810b00a61cc4382833904661de42264007800200ec01040018042042c02987310e0a004c28d80b1066200042f481bf020e08b43bc8011000e2e32000c0130042042c029873101620474143822d003a005400040218216014c39b80130502008403a810b0502004c06384d500a60a0400987310e0a200c1cc8161045a1c5c29c84f900ed008608580530e621c140b0822d0e2e0a04009853910060e6427c880a8027008401380a700a61cc43828779045a200c1cc87170096008c00b833d0f3a004c1264023804e029c02987310e0a1de42a38a4f066a) (ReplayFast.packedGroup 0 0xc00b88b90001000e0f1800180020014001800e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36367 : (runProg 6 (evenMask 217) (s36367,get4 s36367 0) p36367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h76 h84 h87 h90 h93 h104 h109 h111 h116 h117 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36367 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4636 u109 109) u117 117),(R (R Z7409 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R u76 Z797 76),(R Z5303 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1829,(R Z5702 u117 117),Z1829,Z1829⟩,⟨(R u121 Z3047 121),(R Z6384 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4974 u93 93),(R (R Z7792 u52 52) u116 116),(R Z165 u12 12)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5379 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2053,(R Z5853 u117 117),Z2053,Z2053⟩,⟨Z3441,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z387,(R (R Z5072 u84 84) u127 127),Z387,Z387⟩,⟨(R Z1366 u28 28),(R (R Z5481 u48 48) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2284 76),(R Z6062 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3763,Z6757,Z3763,Z3763⟩⟩,⟨⟨Z605,(R (R Z5187 u84 84) u117 117),Z605,Z605⟩,⟨(R u1 Z1663 1),(R (R Z5577 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2826,Z6218,Z2826,Z2826⟩,⟨(R (R Z4259 u90 90) u93 93),(R (R Z7020 u52 52) u116 116),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4919 u84 84),(R (R Z7510 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z5328 u90 90) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z5751 u127 127),Z1871,Z1871⟩,⟨(R u126 Z3198 126),(R Z6430 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z268,(R Z4995 u48 48),(R (R Z7838 u52 52) u116 116),Z268⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5399 u48 48) u90 90) u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5960,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3512,(R Z6620 u111 111),Z3512,Z3512⟩⟩,⟨⟨(R Z461 u12 12),(R Z5096 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5513 u93 93) u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2417,Z6104,Z2417,Z2417⟩,⟨Z3828,Z6835,Z3828,Z3828⟩⟩,⟨⟨Z653,(R Z5206 u90 90),Z653,Z653⟩,⟨Z1724,(R Z5597 u127 127),Z1724,Z1724⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6260,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4319,(R (R Z7080 u52 52) u116 116),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4938 u90 90) u93 93),(R Z7613 u104 104),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5344 u90 90) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5789 u48 48) u109 109),Z1931,Z1931⟩,⟨Z3328,(R Z6476 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z5032 u109 109) u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1197,(R (R Z5416 u90 90) u127 127),Z1197,Z1197⟩,⟨Z2207,(R Z5992 u28 28),Z2207,Z2207⟩,⟨Z3611,(R (R Z6666 u52 52) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5126 u84 84) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5533 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2542 121),Z6138,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3875,(R Z6869 u104 104),Z3875,Z3875⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5231 u93 93) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1762,(R (R Z5625 u48 48) u109 109),Z1762,Z1762⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6302,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4399 u93 93),(R Z7185 u111 111),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4956,(R Z7750 u28 28),(R u65 Z70 65)⟩,⟨(R Z969 u87 87),(R (R Z5362 u90 90) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1986 7),(R (R (R Z5822 u48 48) u109 109) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3382,(R (R Z6526 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5053 u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z5438,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z6028,Z2256,Z2256⟩,⟨Z3689,(R (R (R Z6704 u52 52) u111 111) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5165 u48 48) u84 84) u109 109),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z5559 u48 48) u93 93) u109 109),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2637 u52 52),Z6178,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z4114,Z6932,Z4114,Z4114⟩⟩,⟨⟨(R u71 Z745 71),(R Z5264 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,(R Z5665 u48 48),Z1797,Z1797⟩,⟨(R u121 Z2964 121),(R Z6340 u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4524 u109 109),(R (R Z7288 u52 52) u116 116),(R Z4524 u109 109),(R Z4524 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4654 u48 48),(R (R Z7472 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u76 Z802 76),(R Z5311 u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1839 u52 52),(R Z5710 u48 48),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z3060 121),(R Z6392 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4978 u93 93) u127 127),(R Z7803 u104 104),(R Z190 u84 84)⟩,⟨(R u30 Z1078 30),(R Z5384 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2086 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3447,Z6580,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5076 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5492 u48 48),Z1375,Z1375⟩,⟨(R u76 Z2288 76),Z6074,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3780,Z6772,Z3780,Z3780⟩⟩,⟨⟨Z618,(R (R Z5194 u90 90) u93 93),Z618,Z618⟩,⟨(R u65 Z1692 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2831,(R (R Z6228 u52 52) u116 116),Z2831,Z2831⟩,⟨(R Z4266 u90 90),(R (R (R Z7034 u52 52) u111 111) u116 116),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4923 u93 93),(R Z7523 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R Z5768 u48 48),Z1888,Z1888⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6438 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z287,(R Z5001 u127 127),(R (R (R Z7849 u52 52) u111 111) u116 116),Z287⟩,⟨(R u7 Z1137 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z5968,Z2173,Z2173⟩,⟨Z3522,(R Z6634 u104 104),Z3522,Z3522⟩⟩,⟨⟨Z473,(R (R (R Z5108 u48 48) u84 84) u93 93),Z473,Z473⟩,⟨(R u30 Z1450 30),(R (R Z5517 u93 93) u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2493,Z6112,Z2493,Z2493⟩,⟨Z3835,(R (R Z6843 u28 28) u104 104),Z3835,Z3835⟩⟩,⟨⟨Z663,Z5213,Z663,Z663⟩,⟨Z1741,Z5602,Z1741,Z1741⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6272,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4342 u48 48),(R (R Z7143 u52 52) u116 116),(R Z4342 u48 48),(R Z4342 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4942 u90 90),Z7639,(R u1 Z41 1)⟩,⟨Z926,(R (R Z5348 u90 90) u117 117),Z926,Z926⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5794 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3351,(R (R Z6486 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z317 7),(R Z5036 u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1205,(R Z5420 u93 93),Z1205,Z1205⟩,⟨Z2230,Z6000,Z2230,Z2230⟩,⟨Z3645,(R Z6676 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z545,(R Z5136 u84 84),Z545,Z545⟩,⟨Z1560,(R (R Z5538 u93 93) u117 117),Z1560,Z1560⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6146,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3883,(R (R Z6879 u52 52) u116 116),Z3883,Z3883⟩⟩,⟨⟨(R u7 Z713 7),Z5237,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1767,(R Z5632 u48 48),Z1767,Z1767⟩,⟨(R u121 Z2952 121),(R Z6312 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4408 u93 93) u117 117),(R (R Z7246 u52 52) u116 116),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4961,(R (R Z7759 u28 28) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R (R Z5366 u48 48) u90 90),Z982,Z982⟩,⟨(R u7 Z1993 7),(R (R Z5831 u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3388,(R Z6536 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5059 u84 84) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5450 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2270,Z6036,Z2270,Z2270⟩,⟨Z3707,Z6713,Z3707,Z3707⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5169 u84 84) u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1614,(R (R Z5563 u93 93) u109 109),Z1614,Z1614⟩,⟨Z2659,Z6188,Z2659,Z2659⟩,⟨(R Z4147 u84 84),(R (R Z6944 u52 52) u116 116),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨(R Z779 u12 12),(R Z5276 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1813,(R (R Z5680 u48 48) u109 109),Z1813,Z1813⟩,⟨Z3018,Z6352,Z3018,Z3018⟩,⟨(R Z4564 u48 48),Z7298,(R Z4564 u48 48),(R Z4564 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4905 u84 84) u90 90),(R (R (R Z7486 u52 52) u111 111) u116 116),(R u1 Z13 1)⟩,⟨Z811,(R (R Z5319 u90 90) u109 109),Z811,Z811⟩,⟨Z1848,(R (R Z5725 u48 48) u109 109),Z1848,Z1848⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6404,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4983 u109 109),(R (R Z7813 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z5389 u90 90) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2112 121),Z5866,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3472,(R Z6592 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R Z5502 u127 127),Z1388,Z1388⟩,⟨(R u126 Z2386 126),(R Z6084 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3787,(R Z6796 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z625,(R Z5198 u90 90),Z625,Z625⟩,⟨(R u65 Z1700 65),(R (R Z5585 u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2839,Z6238,Z2839,Z2839⟩,⟨(R Z4291 u90 90),Z7055,(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4927,(R (R Z7555 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z877,(R (R (R Z5336 u90 90) u93 93) u117 117),Z877,Z877⟩,⟨(R Z1919 u109 109),(R Z5772 u48 48),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3318,Z6448,Z3318,Z3318⟩⟩,⟨⟨Z293,(R Z5014 u48 48),Z293,Z293⟩,⟨(R u7 Z1145 7),(R (R Z5408 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,Z5976,Z2185,Z2185⟩,⟨Z3547,(R (R Z6646 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z493,(R (R (R Z5114 u84 84) u93 93) u127 127),Z493,Z493⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5523 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6120,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3859,Z6856,Z3859,Z3859⟩⟩,⟨⟨Z683,(R Z5222 u93 93),Z683,Z683⟩,⟨Z1752,Z5608,Z1752,Z1752⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6284 u111 111),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨(R Z4372 u93 93),(R (R Z7156 u52 52) u116 116),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4946 u90 90),(R (R Z7671 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z941,(R Z5352 u90 90),Z941,Z941⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5799 u48 48),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3357,Z6500,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5041 u48 48) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5424 u48 48) u93 93),Z1222,Z1222⟩,⟨(R Z2238 u111 111),(R Z6010 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3656,(R (R (R Z6684 u52 52) u104 104) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z576 76),(R Z5145 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1577,(R (R Z5547 u93 93) u117 117),Z1577,Z1577⟩,⟨(R (R Z2607 u116 116) u118 118),Z6154,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨(R Z4060 u90 90),Z6892,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5243 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R Z5643 u117 117),Z1787,Z1787⟩,⟨(R u121 Z2956 121),Z6324,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4420 u93 93) u127 127),Z7258,(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4966 u93 93),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,(R Z5370 u90 90),Z1027,Z1027⟩,⟨(R u71 Z2016 71),(R Z5841 u48 48),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3415,(R Z6546 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z343 7),(R Z5064 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5457 u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2275 76),Z6044,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3716,(R Z6726 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5175 u48 48) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1640,(R (R Z5567 u48 48) u93 93),Z1640,Z1640⟩,⟨Z2665,Z6200,Z2665,Z2665⟩,⟨(R Z4192 u90 90),Z6978,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5288 u109 109) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1817,(R Z5688 u48 48),Z1817,Z1817⟩,⟨(R u57 Z3022 57),(R Z6364 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4596 u48 48),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z4596 u48 48),(R Z4596 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4911 u84 84),Z7497,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5323 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u104 104),(R (R Z5737 u48 48) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6416,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4987 u117 117),(R (R (R Z7825 u52 52) u104 104) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R Z5395 u90 90) u109 109),Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z5872 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3501,Z6604,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5085 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z5509 u93 93),Z1392,Z1392⟩,⟨(R u126 Z2393 126),(R (R Z6094 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3805,(R Z6813 u104 104),Z3805,Z3805⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5202 u90 90),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1712,Z5589,Z1712,Z1712⟩,⟨Z2850,Z6248,Z2850,Z2850⟩,⟨(R (R Z4311 u90 90) u127 127),Z7068,(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4934,(R (R Z7586 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z909,(R Z5340 u90 90),Z909,Z909⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5782 u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3322,Z6460,Z3322,Z3322⟩⟩,⟨⟨Z297,(R Z5022 u48 48),Z297,Z297⟩,⟨Z1182,(R (R Z5412 u90 90) u117 117),Z1182,Z1182⟩,⟨Z2189,Z5984,Z2189,Z2189⟩,⟨Z3572,(R Z6656 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z518 u12 12),(R Z5118 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5528 u93 93) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2512 57),(R Z6130 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3863,(R Z6864 u104 104),Z3863,Z3863⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5227 u93 93) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1758,(R Z5616 u127 127),Z1758,Z1758⟩,⟨(R u57 Z2940 57),Z6294,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4393 u48 48) u93 93),(R (R Z7168 u52 52) u116 116),(R (R Z4393 u48 48) u93 93),(R (R Z4393 u48 48) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4950 u90 90),(R (R Z7743 u28 28) u104 104),(R u65 Z66 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5357 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5817 u48 48) u109 109),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3375,(R Z6514 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z329 71),Z5049,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5431,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2242,(R Z6018 u111 111),Z2242,Z2242⟩,⟨Z3668,(R (R Z6694 u52 52) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u76 Z580 76),(R Z5154 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5552 u48 48) u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2613,Z6168,Z2613,Z2613⟩,⟨Z4086,Z6918,Z4086,Z4086⟩⟩,⟨⟨(R u71 Z733 71),Z5248,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1792,(R (R Z5649 u117 117) u127 127),Z1792,Z1792⟩,⟨(R u121 Z2960 121),(R Z6332 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4453 u117 117),(R Z7273 u104 104),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨Z160,(R Z4970 u93 93),Z7778,Z160⟩,⟨Z1046,(R (R Z5375 u48 48) u90 90),Z1046,Z1046⟩,⟨Z2036,(R (R Z5847 u48 48) u117 117),Z2036,Z2036⟩,⟨Z3425,(R Z6554 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z363 71),(R Z5068 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1362 u28 28),(R Z5466 u48 48),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2279,Z6052,Z2279,Z2279⟩,⟨Z3753,Z6741,Z3753,Z3753⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5183 u84 84) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5571 u48 48) u93 93) u127 127),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6208,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4224 u109 109),(R (R Z6990 u52 52) u116 116),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨(R u76 Z791 76),(R Z5296 u48 48),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1822,(R (R Z5692 u48 48) u127 127),Z1822,Z1822⟩,⟨(R u57 Z3032 57),Z6374,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4622 u48 48) u109 109),(R Z7378 u104 104),(R (R Z4622 u48 48) u109 109),(R (R Z4622 u48 48) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4640 u109 109),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z798,Z5304,Z798,Z798⟩,⟨Z1831,(R Z5703 u117 117),Z1831,Z1831⟩,⟨(R u121 Z3048 121),Z6386,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4975 u93 93) u117 117),(R Z7798 u104 104),(R Z166 u12 12)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5381 u90 90) u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2054 u48 48),Z5854,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3443,(R Z6568 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5073 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R Z5482 u109 109),Z1369,Z1369⟩,⟨Z2285,(R Z6064 u28 28),Z2285,Z2285⟩,⟨Z3775,(R (R Z6762 u52 52) u116 116),Z3775,Z3775⟩⟩,⟨⟨Z606,(R (R (R Z5189 u84 84) u117 117) u127 127),Z606,Z606⟩,⟨(R u1 Z1666 1),(R Z5578 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2827,Z6220,Z2827,Z2827⟩,⟨(R (R Z4260 u90 90) u93 93),(R (R Z7025 u52 52) u116 116),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4920 u84 84) u127 127),(R Z7512 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R Z5329 u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1877,(R Z5754 u48 48),Z1877,Z1877⟩,⟨(R u126 Z3205 126),(R Z6432 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z269,Z4997,(R (R (R Z7840 u52 52) u111 111) u116 116),Z269⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5400 u48 48) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2160 u58 58),Z5962,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3517,(R (R Z6622 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5102 u84 84) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z5514 u48 48) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2423 u48 48),Z6106,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3829,(R (R Z6837 u52 52) u116 116),Z3829,Z3829⟩⟩,⟨⟨Z654,(R (R Z5207 u90 90) u127 127),Z654,Z654⟩,⟨Z1726,Z5598,Z1726,Z1726⟩,⟨Z2878,Z6264,Z2878,Z2878⟩,⟨Z4328,(R (R Z7093 u52 52) u116 116),Z4328,Z4328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4939 u90 90),(R (R Z7616 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5345 u48 48) u90 90),Z917,Z917⟩,⟨Z1937,(R Z5791 u109 109),Z1937,Z1937⟩,⟨Z3335,Z6478,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z314 7),(R Z5033 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1200,(R (R Z5417 u90 90) u127 127),Z1200,Z1200⟩,⟨Z2208,Z5994,Z2208,Z2208⟩,⟨Z3613,(R (R Z6668 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z525 76),(R Z5127 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1553,(R (R Z5534 u93 93) u109 109),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6140,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3880,(R (R Z6872 u52 52) u116 116),Z3880,Z3880⟩⟩,⟨⟨Z705,(R Z5232 u93 93),Z705,Z705⟩,⟨Z1763,(R (R Z5628 u109 109) u117 117),Z1763,Z1763⟩,⟨(R u121 Z2949 121),Z6304,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4405 u93 93) u117 117),(R (R Z7186 u52 52) u116 116),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4957,(R (R Z7751 u28 28) u111 111),(R u65 Z71 65)⟩,⟨Z971,(R Z5363 u90 90),Z971,Z971⟩,⟨(R u7 Z1987 7),(R Z5823 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3384,(R (R Z6528 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),(R Z5055 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5439 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6030,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3690,(R Z6708 u111 111),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5166 u84 84) u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1606,(R (R Z5560 u93 93) u109 109),Z1606,Z1606⟩,⟨Z2652,Z6180,Z2652,Z2652⟩,⟨(R Z4121 u84 84),Z6933,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5267 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1799,(R Z5668 u117 117),Z1799,Z1799⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6342 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4548,(R (R (R Z7290 u52 52) u111 111) u116 116),Z4548,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4666 u48 48),(R (R Z7477 u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R u76 Z803 76),(R (R Z5313 u90 90) u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1842 u52 52),Z5714,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3071,(R (R Z6394 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z194,Z4979,(R Z7808 u104 104),Z194⟩,⟨Z1079,(R Z5385 u90 90),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5861 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3469,(R Z6584 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5077 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R (R Z5493 u48 48) u127 127),Z1376,Z1376⟩,⟨Z2289,Z6076,Z2289,Z2289⟩,⟨Z3782,Z6786,Z3782,Z3782⟩⟩,⟨⟨Z620,(R Z5195 u90 90),Z620,Z620⟩,⟨(R u65 Z1694 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2833,Z6232,Z2833,Z2833⟩,⟨(R Z4278 u90 90),(R (R Z7036 u52 52) u116 116),(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4924,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z859,(R (R (R Z5333 u48 48) u90 90) u93 93),Z859,Z859⟩,⟨Z1893,(R Z5769 u48 48),Z1893,Z1893⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6440 u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z290,(R Z5005 u48 48),(R (R Z7851 u52 52) u116 116),Z290⟩,⟨(R u7 Z1139 7),(R Z5405 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z5970,Z2177,Z2177⟩,⟨Z3524,(R Z6636 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5110 u84 84) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u30 Z1455 30),(R Z5518 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6114,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3837,(R Z6844 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u30 Z664 30),(R Z5214 u109 109),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1744,(R Z5604 u117 117),Z1744,Z1744⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6274 u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4356 u117 117),(R (R Z7150 u52 52) u116 116),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4943 u90 90),(R (R Z7641 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z928,(R Z5349 u90 90),Z928,Z928⟩,⟨Z1955,(R (R Z5795 u109 109) u127 127),Z1955,Z1955⟩,⟨Z3352,(R (R Z6488 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z318 71),(R Z5037 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1206,(R Z5421 u93 93),Z1206,Z1206⟩,⟨Z2235,Z6002,Z2235,Z2235⟩,⟨Z3647,(R (R Z6678 u104 104) u111 111),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z573 76),(R Z5138 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1566,(R (R Z5541 u93 93) u127 127),Z1566,Z1566⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6148,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3884,(R (R (R Z6881 u52 52) u111 111) u116 116),Z3884,Z3884⟩⟩,⟨⟨(R u7 Z714 7),Z5238,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1770,(R Z5633 u48 48),Z1770,Z1770⟩,⟨(R u121 Z2953 121),Z6314,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4411 u93 93),(R Z7251 u28 28),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4962 u117 117),(R (R (R Z7760 u28 28) u104 104) u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5367 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R (R Z5832 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3390,(R Z6538 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z340 7),(R Z5060 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5453 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,Z6038,Z2271,Z2271⟩,⟨Z3708,Z6715,Z3708,Z3708⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u30 Z1620 30),(R (R Z5564 u93 93) u109 109),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2660 u116 116),Z6192,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4154 u84 84),Z6955,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5278 u48 48),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1814,(R (R Z5683 u109 109) u117 117),Z1814,Z1814⟩,⟨(R u57 Z3019 57),Z6356,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4590 u109 109),Z7300,(R Z4590 u109 109),(R Z4590 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4907 u84 84) u93 93),(R (R Z7488 u52 52) u116 116),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z5320 u48 48) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,(R Z5729 u109 109),Z1853,Z1853⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6408,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4984 u48 48),(R (R Z7817 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R (R Z5390 u48 48) u90 90) u109 109),Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z5868 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3475,(R (R Z6594 u52 52) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5082 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z5503 u117 117),Z1389,Z1389⟩,⟨(R u126 Z2388 126),Z6086,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3789,Z6802,Z3789,Z3789⟩⟩,⟨⟨Z626,(R Z5199 u90 90),Z626,Z626⟩,⟨(R u65 Z1701 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2840,Z6240,Z2840,Z2840⟩,⟨(R (R Z4298 u90 90) u117 117),Z7059,(R (R Z4298 u90 90) u117 117),(R (R Z4298 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4929 u109 109),(R (R (R Z7559 u52 52) u104 104) u116 116),(R u65 Z30 65)⟩,⟨Z879,(R (R Z5337 u90 90) u93 93),Z879,Z879⟩,⟨(R Z1920 u117 117),(R (R Z5773 u48 48) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3319,Z6452,Z3319,Z3319⟩⟩,⟨⟨Z294,Z5016,Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5409 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,Z5978,Z2186,Z2186⟩,⟨Z3548,(R (R Z6648 u52 52) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z514 u12 12),(R Z5115 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5524 u93 93) u109 109),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6122,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3860,(R Z6858 u104 104),Z3860,Z3860⟩⟩,⟨⟨Z689,(R Z5223 u93 93),Z689,Z689⟩,⟨Z1754,(R Z5610 u48 48),Z1754,Z1754⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z6286 u52 52) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4374 u93 93),(R (R Z7161 u52 52) u116 116),(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4947 u90 90),(R (R Z7716 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z942,(R Z5353 u90 90),Z942,Z942⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5800 u48 48),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3359,Z6502,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z324 71),(R Z5046 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,(R Z5426 u93 93),Z1223,Z1223⟩,⟨Z2239,(R Z6012 u104 104),Z2239,Z2239⟩,⟨Z3658,(R Z6688 u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5150 u48 48) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1578,(R Z5548 u93 93),Z1578,Z1578⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6160 u111 111),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨(R Z4068 u93 93),Z6894,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u7 Z722 7),Z5244,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z5644,Z1788,Z1788⟩,⟨(R u121 Z2957 121),Z6326,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4422,Z7261,Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4967 u93 93),(R (R (R (R Z7766 u28 28) u52 52) u111 111) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R (R Z5372 u90 90) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R (R Z5842 u48 48) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3417,(R Z6548 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5065 u84 84) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,Z5459,Z1341,Z1341⟩,⟨Z2276,Z6046,Z2276,Z2276⟩,⟨Z3725,(R (R Z6729 u52 52) u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5176 u48 48) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1649,(R (R (R Z5568 u48 48) u93 93) u117 117),Z1649,Z1649⟩,⟨Z2732,Z6202,Z2732,Z2732⟩,⟨(R Z4200 u93 93),(R (R Z6980 u52 52) u116 116),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z787,(R (R Z5291 u109 109) u127 127),Z787,Z787⟩,⟨Z1818,(R (R Z5689 u48 48) u117 117),Z1818,Z1818⟩,⟨(R u57 Z3029 57),Z6368,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4602,(R Z7367 u111 111),Z4602,Z4602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4914 u48 48) u84 84),(R (R Z7499 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5324 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5743 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z3120 u128 128),Z6418,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4989,(R (R Z7828 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5396 u90 90) u109 109) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨Z3503,(R Z6610 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z436,(R (R Z5086 u84 84) u90 90),Z436,Z436⟩,⟨Z1393,(R Z5510 u93 93),Z1393,Z1393⟩,⟨(R u126 Z2394 126),(R (R Z6096 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3806,Z6814,Z3806,Z3806⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5203 u90 90),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1718,(R Z5590 u109 109),Z1718,Z1718⟩,⟨Z2857,Z6252,Z2857,Z2857⟩,⟨(R Z4314 u93 93),Z7069,(R Z4314 u93 93),(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4935,(R Z7591 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5341 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R Z5783 u117 117),Z1924,Z1924⟩,⟨Z3323,Z6464,Z3323,Z3323⟩⟩,⟨⟨Z298,Z5027,Z298,Z298⟩,⟨Z1189,(R (R Z5413 u90 90) u117 117),Z1189,Z1189⟩,⟨Z2194,Z5986,Z2194,Z2194⟩,⟨Z3579,Z6658,Z3579,Z3579⟩⟩,⟨⟨Z519,(R Z5121 u84 84),Z519,Z519⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5529 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2518 57),(R Z6132 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3864,Z6865,Z3864,Z3864⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5228 u48 48) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1759,(R Z5618 u48 48),Z1759,Z1759⟩,⟨(R u57 Z2941 57),Z6296,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4394 u48 48) u93 93),(R (R (R Z7170 u52 52) u111 111) u116 116),(R (R Z4394 u48 48) u93 93),(R (R Z4394 u48 48) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4951 u90 90) u127 127),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5359 u90 90) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1977,(R (R Z5818 u48 48) u109 109),Z1977,Z1977⟩,⟨Z3376,(R Z6516 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z331 71),(R Z5050 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5432,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2244,(R Z6020 u111 111),Z2244,Z2244⟩,⟨Z3670,(R (R Z6696 u52 52) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5157 u84 84) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5554 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2632,Z6172,Z2632,Z2632⟩,⟨(R Z4092 u109 109),Z6919,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5251 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1793,(R Z5651 u127 127),Z1793,Z1793⟩,⟨(R u121 Z2961 121),Z6334,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4467 u127 127),(R (R Z7276 u52 52) u116 116),(R Z4467 u127 127),(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4971 u93 93) u109 109),(R Z7779 u111 111),(R Z162 u12 12)⟩,⟨Z1047,(R Z5376 u90 90),Z1047,Z1047⟩,⟨Z2042,(R (R (R Z5849 u48 48) u117 117) u127 127),Z2042,Z2042⟩,⟨Z3427,(R (R Z6558 u28 28) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5069 u84 84) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R Z5473 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2281 76),Z6056,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3754,(R Z6743 u104 104),Z3754,Z3754⟩⟩,⟨⟨(R u76 Z597 76),(R Z5184 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5573 u93 93) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6212,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4236,(R (R (R Z6999 u28 28) u52 52) u116 116),Z4236,Z4236⟩⟩,⟨⟨Z794,(R (R Z5297 u48 48) u127 127),Z794,Z794⟩,⟨Z1823,(R Z5698 u117 117),Z1823,Z1823⟩,⟨(R u57 Z3033 57),Z6376,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4624 u48 48) u109 109),(R (R Z7381 u52 52) u116 116),(R (R Z4624 u48 48) u109 109),(R (R Z4624 u48 48) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4646 u109 109) u127 127),(R Z7463 u104 104),(R u1 Z5 1)⟩,⟨Z799,(R Z5306 u127 127),Z799,Z799⟩,⟨Z1833,(R (R Z5704 u117 117) u127 127),Z1833,Z1833⟩,⟨(R u121 Z3058 121),Z6388,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4976 u93 93),Z7799,(R u76 Z178 76)⟩,⟨Z1076,(R (R Z5382 u90 90) u109 109),Z1076,Z1076⟩,⟨(R Z2055 u48 48),(R Z5856 u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3445,Z6572,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z5483 u109 109),Z1372,Z1372⟩,⟨(R u76 Z2286 76),Z6068,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3776,Z6764,Z3776,Z3776⟩⟩,⟨⟨Z609,(R (R Z5191 u84 84) u127 127),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5579 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2828,(R Z6224 u111 111),Z2828,Z2828⟩,⟨(R Z4261 u90 90),(R (R (R Z7029 u52 52) u104 104) u116 116),(R Z4261 u90 90),(R Z4261 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4921 u90 90),Z7518,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R (R Z5330 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5759,Z1879,Z1879⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6434,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z270,(R Z4998 u117 117),(R (R (R Z7844 u52 52) u104 104) u116 116),Z270⟩,⟨(R u7 Z1132 7),(R (R Z5401 u48 48) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5964,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3519,Z6628,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5103 u84 84) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5515 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2425 u48 48),Z6108,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3830,(R Z6841 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u30 Z655 30),(R Z5208 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1729,Z5599,Z1729,Z1729⟩,⟨Z2888,Z6266,Z2888,Z2888⟩,⟨Z4334,(R (R Z7132 u28 28) u104 104),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4940 u90 90),(R (R Z7628 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z919,(R Z5346 u90 90),Z919,Z919⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5792 u109 109) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3337,Z6480,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z315 7),(R Z5034 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1201,(R Z5418 u93 93),Z1201,Z1201⟩,⟨Z2213,Z5996,Z2213,Z2213⟩,⟨Z3642,Z6672,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z526 76),(R Z5128 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1554,(R (R Z5535 u48 48) u93 93),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6142,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3881,(R Z6874 u104 104),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z707 7),(R Z5233 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1764,(R Z5629 u109 109),Z1764,Z1764⟩,⟨(R u121 Z2950 121),Z6308,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4406 u93 93) u117 117),(R (R Z7213 u52 52) u116 116),(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨Z88,(R Z4958 u109 109),(R (R (R Z7752 u28 28) u52 52) u116 116),Z88⟩,⟨Z973,(R Z5364 u90 90),Z973,Z973⟩,⟨(R u7 Z1990 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3385,Z6532,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5057 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),(R Z5442 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6032,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3691,(R (R Z6710 u52 52) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5167 u84 84) u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u30 Z1608 30),(R (R Z5561 u93 93) u109 109),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2655,Z6182,Z2655,Z2655⟩,⟨(R Z4123 u84 84),Z6937,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R Z754 u111 111),(R Z5270 u48 48),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1805,Z5670,Z1805,Z1805⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6344 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4554,Z7293,Z4554,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4707 u127 127),(R (R (R Z7481 u52 52) u104 104) u116 116),(R u1 Z11 1)⟩,⟨Z804,(R Z5314 u90 90),Z804,Z804⟩,⟨(R Z1843 u52 52),(R Z5717 u109 109),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6396 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4980,(R (R Z7809 u104 104) u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1081 30),(R (R Z5386 u90 90) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2095 57),(R Z5864 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3470,Z6586,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5078 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z5499 u117 117),Z1381,Z1381⟩,⟨Z2310,Z6080,Z2310,Z2310⟩,⟨Z3784,(R Z6788 u104 104),Z3784,Z3784⟩⟩,⟨⟨Z621,(R Z5196 u90 90),Z621,Z621⟩,⟨(R u65 Z1695 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2836,Z6234,Z2836,Z2836⟩,⟨(R (R Z4286 u48 48) u90 90),(R (R Z7051 u52 52) u116 116),(R (R Z4286 u48 48) u90 90),(R (R Z4286 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4925,Z7532,(R u65 Z27 65)⟩,⟨Z864,(R (R Z5334 u90 90) u93 93),Z864,Z864⟩,⟨Z1895,(R (R Z5770 u48 48) u117 117),Z1895,Z1895⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6442 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z291,Z5010,Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z5406 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,Z5972,Z2180,Z2180⟩,⟨Z3545,Z6638,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,(R Z5519 u93 93),Z1461,Z1461⟩,⟨(R (R Z2503 u111 111) u128 128),Z6116,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3854,(R (R Z6845 u28 28) u111 111),Z3854,Z3854⟩⟩,⟨⟨Z679,Z5216,Z679,Z679⟩,⟨Z1746,Z5605,Z1746,Z1746⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z6276 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨(R Z4366 u127 127),(R Z7153 u104 104),(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4944 u90 90) u109 109),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z938,(R Z5350 u90 90),Z938,Z938⟩,⟨Z1957,(R Z5796 u48 48),Z1957,Z1957⟩,⟨Z3353,Z6492,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z319 71),(R Z5039 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1207,(R Z5422 u93 93),Z1207,Z1207⟩,⟨(R Z2236 u111 111),Z6004,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3649,(R (R Z6680 u104 104) u111 111),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z574 76),(R Z5142 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1568,(R (R Z5544 u48 48) u93 93),Z1568,Z1568⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6150 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z4056,Z6887,Z4056,Z4056⟩⟩,⟨⟨(R u7 Z716 7),(R Z5240 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z5636 u48 48),Z1773,Z1773⟩,⟨(R u121 Z2954 121),Z6316,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4415 u93 93),(R (R Z7254 u28 28) u111 111),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4964,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5368 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3412,(R Z6542 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z341 7),(R Z5062 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1293 30),Z5455,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u76 Z2272 76),Z6040,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3712,Z6716,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5172 u48 48) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1637,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1637,Z1637⟩,⟨(R Z2661 u116 116),(R Z6194 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4162 u48 48) u84 84),(R (R Z6957 u52 52) u116 116),(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩,⟨⟨(R Z782 u48 48),(R Z5284 u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1815,(R Z5685 u109 109),Z1815,Z1815⟩,⟨(R u57 Z3020 57),Z6360,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4594 u48 48),(R (R Z7305 u52 52) u116 116),(R Z4594 u48 48),(R Z4594 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4908 u84 84),(R Z7491 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z5321 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,(R (R Z5731 u109 109) u127 127),Z1859,Z1859⟩,⟨Z3107,(R Z6410 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4985,(R (R Z7821 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R Z5869 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3498,(R (R Z6596 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5083 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R (R Z5505 u117 117) u127 127),Z1390,Z1390⟩,⟨(R u126 Z2390 126),(R Z6090 u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3792,(R (R Z6804 u52 52) u116 116),Z3792,Z3792⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5200 u90 90) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),Z5587,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,Z6242,Z2842,Z2842⟩,⟨(R (R Z4300 u90 90) u117 117),Z7061,(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4930 u48 48),(R Z7578 u28 28),(R u65 Z31 65)⟩,⟨Z882,(R (R Z5338 u90 90) u93 93),Z882,Z882⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5779 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3320,(R Z6454 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z295,(R Z5017 u117 117),Z295,Z295⟩,⟨(R u7 Z1148 7),(R Z5410 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z5980,Z2187,Z2187⟩,⟨Z3550,Z6652,Z3550,Z3550⟩⟩,⟨⟨(R Z515 u12 12),(R Z5116 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5525 u48 48) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2507,Z6124,Z2507,Z2507⟩,⟨Z3861,Z6859,Z3861,Z3861⟩⟩,⟨⟨Z693,(R Z5224 u93 93),Z693,Z693⟩,⟨Z1755,Z5611,Z1755,Z1755⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R Z6288 u52 52) u116 116),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨(R Z4380 u93 93),(R Z7163 u104 104),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4948 u90 90) u117 117),(R Z7735 u28 28),(R u65 Z64 65)⟩,⟨Z943,(R Z5354 u90 90),Z943,Z943⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5801 u48 48) u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3372,Z6508,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z326 71),(R Z5047 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,(R (R Z5427 u93 93) u117 117),Z1224,Z1224⟩,⟨(R Z2240 u111 111),Z6014,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3663,(R Z6690 u111 111),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z578 76),(R Z5151 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1579,(R (R Z5550 u93 93) u127 127),Z1579,Z1579⟩,⟨(R Z2611 u118 118),(R (R Z6162 u52 52) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z4069,(R (R Z6899 u52 52) u116 116),Z4069,Z4069⟩⟩,⟨⟨(R u7 Z723 7),(R Z5246 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z5647 u117 117),Z1790,Z1790⟩,⟨(R u121 Z2958 121),Z6328,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4434,(R Z7262 u111 111),Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4968 u93 93),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,(R Z5373 u90 90),Z1038,Z1038⟩,⟨(R u71 Z2022 71),(R Z5844 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3422,(R (R Z6550 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5066 u48 48) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,(R Z5460 u117 117),Z1355,Z1355⟩,⟨(R u76 Z2277 76),Z6048,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3732,Z6732,Z3732,Z3732⟩⟩,⟨⟨(R u76 Z594 76),(R Z5181 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1653 u94 94),(R (R Z5569 u48 48) u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2735,Z6204,Z2735,Z2735⟩,⟨Z4201,(R Z6987 u104 104),Z4201,Z4201⟩⟩,⟨⟨Z788,(R Z5292 u48 48),Z788,Z788⟩,⟨Z1819,(R Z5690 u48 48),Z1819,Z1819⟩,⟨(R u57 Z3030 57),Z6370,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4603,Z7370,Z4603,Z4603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4915 u84 84),(R Z7502 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z5326 u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5744,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z3121 u116 116),Z6424,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z247,(R Z4990 u127 127),(R (R (R Z7830 u52 52) u111 111) u116 116),Z247⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5397 u48 48) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨Z3505,Z6614,Z3505,Z3505⟩⟩,⟨⟨Z440,(R (R (R Z5087 u84 84) u90 90) u127 127),Z440,Z440⟩,⟨(R u76 Z1426 76),(R Z5511 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2413,Z6100,Z2413,Z2413⟩,⟨Z3823,(R (R Z6816 u52 52) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5204 u90 90) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1720,(R Z5591 u48 48),Z1720,Z1720⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6254 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4316 u93 93),Z7073,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R Z4936 u127 127),(R (R Z7594 u28 28) u111 111),Z35⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5342 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,(R (R Z5785 u117 117) u127 127),Z1925,Z1925⟩,⟨Z3324,Z6468,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5029 u48 48) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1193,Z1193⟩,⟨Z2196,Z5988,Z2196,Z2196⟩,⟨Z3609,Z6660,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5123 u84 84) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5530 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2535 121),Z6134,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3866,(R Z6866 u111 111),Z3866,Z3866⟩⟩,⟨⟨(R Z702 u94 94),(R Z5229 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1760,Z5619,Z1760,Z1760⟩,⟨(R u57 Z2945 57),Z6298,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4395 u48 48) u93 93),(R (R Z7172 u52 52) u116 116),(R (R Z4395 u48 48) u93 93),(R (R Z4395 u48 48) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4953,(R Z7748 u28 28),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R Z5360 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R (R (R Z5819 u48 48) u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3378,Z6520,Z3378,Z3378⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5051 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5435 u109 109),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2245,(R (R Z6022 u52 52) u116 116),Z2245,Z2245⟩,⟨Z3672,Z6700,Z3672,Z3672⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5158 u48 48) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5555 u93 93) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2634 u52 52),Z6174,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z4094 u48 48),Z6923,(R Z4094 u48 48),(R Z4094 u48 48)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5257 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,(R Z5656 u48 48),Z1794,Z1794⟩,⟨(R u121 Z2962 121),Z6336,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4486 u48 48),(R (R Z7281 u52 52) u116 116),(R Z4486 u48 48),(R Z4486 u48 48)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4972 u48 48) u93 93),(R (R Z7780 u52 52) u116 116),(R Z163 u12 12)⟩,⟨Z1049,(R Z5377 u90 90),Z1049,Z1049⟩,⟨(R Z2051 u48 48),(R Z5850 u48 48),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z3428,(R (R Z6560 u28 28) u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z366 71),(R Z5070 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R Z5474 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,Z6058,Z2282,Z2282⟩,⟨Z3756,Z6744,Z3756,Z3756⟩⟩,⟨⟨(R u76 Z598 76),(R Z5185 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5574 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6214 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4240 u117 117),(R (R Z7014 u52 52) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u76 Z795 76),Z5301,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1825,Z5699,Z1825,Z1825⟩,⟨(R u57 Z3034 57),Z6380,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4630 u109 109),(R (R (R Z7390 u52 52) u104 104) u116 116),(R Z4630 u109 109),(R Z4630 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4648 u109 109) u127 127),(R (R Z7466 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z800,(R (R Z5309 u117 117) u127 127),Z800,Z800⟩,⟨Z1836,(R Z5706 u127 127),Z1836,Z1836⟩,⟨(R u121 Z3059 121),(R Z6390 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4977 u93 93),(R (R Z7801 u52 52) u116 116),(R u76 Z182 76)⟩,⟨Z1077,(R (R Z5383 u48 48) u90 90),Z1077,Z1077⟩,⟨(R Z2056 u48 48),(R Z5857 u117 117),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3446,Z6576,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5075 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R Z5487 u109 109) u127 127),Z1373,Z1373⟩,⟨(R u76 Z2287 76),Z6072,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3778,(R Z6769 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z615,(R Z5193 u90 90),Z615,Z615⟩,⟨(R u65 Z1689 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2830,(R (R Z6226 u52 52) u116 116),Z2830,Z2830⟩,⟨(R Z4263 u90 90),(R (R Z7032 u52 52) u116 116),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4922,(R (R Z7520 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R (R Z5331 u90 90) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z5766 u109 109),Z1885,Z1885⟩,⟨Z3231,Z6436,Z3231,Z3231⟩⟩,⟨⟨Z271,Z5000,(R (R (R Z7848 u52 52) u104 104) u116 116),Z271⟩,⟨(R u7 Z1135 7),(R (R (R Z5402 u48 48) u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5966,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3521,Z6632,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u30 Z1449 30),(R Z5516 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2427,Z6110,Z2427,Z2427⟩,⟨Z3833,(R Z6842 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z657,Z5209,Z657,Z657⟩,⟨Z1739,(R Z5601 u48 48),Z1739,Z1739⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6268,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4340 u109 109),(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4941 u90 90),(R Z7633 u28 28),(R u1 Z40 1)⟩,⟨Z922,(R Z5347 u90 90),Z922,Z922⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5793 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3339,(R Z6484 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5035 u109 109) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,(R Z5419 u93 93),Z1203,Z1203⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨Z3644,(R Z6674 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z529 76),(R Z5132 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1557,(R Z5537 u93 93),Z1557,Z1557⟩,⟨Z2560,Z6144,Z2560,Z2560⟩,⟨Z3882,(R (R (R Z6876 u52 52) u104 104) u116 116),Z3882,Z3882⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5234 u93 93) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R (R Z5631 u109 109) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2951 121),(R Z6310 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4407 u93 93) u117 117),(R (R Z7236 u52 52) u116 116),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4959 u48 48),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R (R Z5365 u90 90) u109 109),Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z5829 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3386,(R Z6534 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z338 7),(R Z5058 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1251 57),(R Z5447 u48 48),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2269,Z6034,Z2269,Z2269⟩,⟨Z3696,(R (R Z6712 u52 52) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u30 Z1609 30),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2658,Z6184,Z2658,Z2658⟩,⟨(R Z4145 u84 84),Z6939,(R Z4145 u84 84),(R Z4145 u84 84)⟩⟩,⟨⟨Z758,Z5271,Z758,Z758⟩,⟨Z1808,(R Z5673 u48 48),Z1808,Z1808⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6348,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4562 u48 48),Z7294,(R Z4562 u48 48),(R Z4562 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4904 u84 84),(R (R Z7484 u52 52) u116 116),(R u1 Z12 1)⟩,⟨Z808,(R Z5316 u90 90),Z808,Z808⟩,⟨Z1846,(R Z5718 u48 48),Z1846,Z1846⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6400,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4981,(R (R (R Z7810 u52 52) u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5387 u90 90),Z1082,Z1082⟩,⟨(R u57 Z2102 57),(R (R Z5865 u117 117) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3471,Z6588,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5500,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6082 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3786,(R (R Z6791 u52 52) u116 116),Z3786,Z3786⟩⟩,⟨⟨Z623,(R Z5197 u90 90),Z623,Z623⟩,⟨(R u65 Z1698 65),(R Z5584 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2837,Z6236,Z2837,Z2837⟩,⟨(R (R Z4288 u48 48) u90 90),Z7054,(R (R Z4288 u48 48) u90 90),(R (R Z4288 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4926,(R Z7547 u104 104),(R u65 Z28 65)⟩,⟨Z875,(R (R Z5335 u90 90) u93 93),Z875,Z875⟩,⟨Z1897,(R Z5771 u48 48),Z1897,Z1897⟩,⟨Z3317,(R (R Z6444 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z292,(R Z5011 u127 127),Z292,Z292⟩,⟨(R u7 Z1143 7),(R (R Z5407 u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,Z5974,Z2183,Z2183⟩,⟨Z3546,(R Z6644 u111 111),Z3546,Z3546⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5112 u84 84) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5520 u93 93) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6118,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3858,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3858,Z3858⟩⟩,⟨⟨Z680,(R Z5221 u127 127),Z680,Z680⟩,⟨Z1750,(R Z5607 u127 127),Z1750,Z1750⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6278,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨(R Z4371 u93 93),Z7154,(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4945 u48 48) u90 90),(R Z7668 u104 104),(R u1 Z45 1)⟩,⟨Z940,(R (R Z5351 u90 90) u127 127),Z940,Z940⟩,⟨Z1968,(R (R Z5798 u48 48) u117 117),Z1968,Z1968⟩,⟨Z3355,(R Z6496 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z320 71),(R Z5040 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1208,(R (R Z5423 u93 93) u109 109),Z1208,Z1208⟩,⟨(R Z2237 u111 111),Z6008,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3651,(R (R (R Z6682 u52 52) u104 104) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5144 u84 84) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1574,(R Z5546 u93 93),Z1574,Z1574⟩,⟨Z2596,(R Z6152 u104 104),Z2596,Z2596⟩,⟨(R Z4057 u90 90),Z6888,(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩,⟨⟨(R u7 Z719 7),Z5241,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,(R Z5642 u127 127),Z1779,Z1779⟩,⟨(R u121 Z2955 121),Z6318,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4419 u93 93) u127 127),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R Z4419 u93 93) u127 127),(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4965 u127 127),(R (R Z7763 u28 28) u111 111),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z5369 u90 90) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R (R Z5836 u109 109) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3413,(R Z6544 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),(R Z5063 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1305 30),(R Z5456 u109 109),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2274,Z6042,Z2274,Z2274⟩,⟨Z3713,Z6724,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5174 u48 48) u84 84) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1638,(R (R Z5566 u48 48) u93 93),Z1638,Z1638⟩,⟨(R Z2663 u116 116),(R Z6196 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4171 u84 84),(R Z6972 u28 28),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5285 u48 48) u109 109),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1816,(R (R Z5686 u109 109) u127 127),Z1816,Z1816⟩,⟨(R u57 Z3021 57),(R Z6362 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4595 u48 48),(R Z7355 u28 28),(R Z4595 u48 48),(R Z4595 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4909 u84 84),Z7494,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5322 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5736 u48 48),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6412 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4986,(R Z7823 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z5394 u90 90) u109 109),Z1108,Z1108⟩,⟨(R u121 Z2123 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3500,Z6600,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z5507 u127 127),Z1391,Z1391⟩,⟨(R u126 Z2391 126),(R Z6092 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3803,(R Z6808 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5201 u48 48) u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1706,Z5588,Z1706,Z1706⟩,⟨Z2849,Z6244,Z2849,Z2849⟩,⟨(R Z4307 u90 90),(R (R Z7066 u52 52) u116 116),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4931,Z7584,(R u65 Z32 65)⟩,⟨Z897,(R (R (R Z5339 u90 90) u93 93) u127 127),Z897,Z897⟩,⟨(R (R Z1922 u109 109) u117 117),Z5780,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3321,(R Z6456 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z296,(R Z5020 u127 127),Z296,Z296⟩,⟨(R u7 Z1149 7),(R (R Z5411 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,Z5982,Z2188,Z2188⟩,⟨Z3564,(R Z6654 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z517 u12 12),(R Z5117 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5526 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2509 57),Z6128,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3862,(R (R Z6861 u52 52) u116 116),Z3862,Z3862⟩⟩,⟨⟨Z696,(R Z5225 u93 93),Z696,Z696⟩,⟨Z1757,Z5614,Z1757,Z1757⟩,⟨(R u57 Z2939 57),Z6292,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4392 u93 93) u109 109),(R (R (R Z7165 u52 52) u104 104) u116 116),(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4949 u90 90),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z958,(R (R Z5356 u48 48) u90 90),Z958,Z958⟩,⟨(R Z1975 u118 118),(R Z5810 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3373,Z6512,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z327 71),Z5048,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,(R (R Z5430 u93 93) u127 127),Z1228,Z1228⟩,⟨(R Z2241 u111 111),Z6016,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3666,(R Z6692 u111 111),Z3666,Z3666⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5153 u84 84) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1585,(R (R Z5551 u93 93) u109 109),Z1585,Z1585⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6164 u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z4082,(R (R Z6915 u52 52) u116 116),Z4082,Z4082⟩⟩,⟨⟨(R u7 Z725 7),Z5247,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z5648 u117 117),Z1791,Z1791⟩,⟨(R u121 Z2959 121),(R Z6330 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4442 u48 48),(R (R Z7270 u52 52) u116 116),(R Z4442 u48 48),(R Z4442 u48 48)⟩⟩⟩,⟨⟨⟨Z141,(R Z4969 u93 93),(R Z7777 u104 104),Z141⟩,⟨Z1044,(R (R Z5374 u90 90) u109 109),Z1044,Z1044⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5846 u48 48) u127 127),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3424,(R (R Z6552 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z362 71),(R Z5067 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5463 u127 127),Z1358,Z1358⟩,⟨(R u76 Z2278 76),Z6050,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3738,Z6733,Z3738,Z3738⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5182 u84 84) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5570 u48 48) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6206,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4221 u109 109),Z6988,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩,⟨⟨(R u76 Z790 76),(R Z5295 u48 48),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1820,(R Z5691 u48 48),Z1820,Z1820⟩,⟨(R u57 Z3031 57),Z6372,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4614,(R Z7372 u104 104),Z4614,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4917 u84 84) u117 117),Z7508,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z5327 u90 90) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5746 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6428,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z267,Z4992,(R (R (R Z7835 u52 52) u104 104) u116 116),Z267⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5398 u48 48) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5958,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3509,(R Z6618 u111 111),Z3509,Z3509⟩⟩,⟨⟨Z459,(R (R Z5088 u84 84) u93 93),Z459,Z459⟩,⟨Z1427,(R Z5512 u93 93),Z1427,Z1427⟩,⟨Z2415,Z6102,Z2415,Z2415⟩,⟨Z3824,(R Z6829 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z652,(R Z5205 u90 90),Z652,Z652⟩,⟨Z1723,Z5592,Z1723,Z1723⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6256 u28 28),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4318,Z7075,Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4937 u90 90),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5343 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,(R Z5787 u127 127),Z1928,Z1928⟩,⟨Z3326,Z6472,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z305 7),(R Z5031 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1195,(R Z5415 u90 90),Z1195,Z1195⟩,⟨Z2198,(R Z5990 u28 28),Z2198,Z2198⟩,⟨Z3610,(R Z6664 u111 111),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z522 76),(R Z5124 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5531 u93 93) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2541 121),Z6136,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3868,(R (R Z6867 u52 52) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R Z703 u94 94),(R Z5230 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1761,Z5622,Z1761,Z1761⟩,⟨(R u57 Z2946 57),Z6300,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4396 u48 48) u93 93),Z7179,(R (R Z4396 u48 48) u93 93),(R (R Z4396 u48 48) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4955,(R (R Z7749 u28 28) u104 104),(R u65 Z69 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5361 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1984 7),(R (R Z5820 u48 48) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3380,(R Z6524 u111 111),Z3380,Z3380⟩⟩,⟨⟨Z334,(R Z5052 u117 117),Z334,Z334⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5436 u48 48),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2250,(R (R Z6024 u52 52) u116 116),Z2250,Z2250⟩,⟨Z3675,(R (R (R Z6702 u52 52) u111 111) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z583 76),(R Z5163 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5558 u93 93) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2635 u52 52),Z6176,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R Z4108 u117 117),Z6925,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u71 Z742 71),Z5258,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1796,Z5661,Z1796,Z1796⟩,⟨(R u121 Z2963 121),(R Z6338 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4506,(R (R (R Z7285 u52 52) u104 104) u116 116),Z4506,Z4506⟩⟩⟩,⟨⟨⟨Z164,(R Z4973 u93 93),(R Z7791 u111 111),Z164⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5378 u90 90) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2052 u48 48),(R (R Z5852 u48 48) u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3430,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z368 71),(R Z5071 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R Z5480 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2283 76),Z6060,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3757,(R (R Z6746 u52 52) u116 116),Z3757,Z3757⟩⟩,⟨⟨Z599,(R (R Z5186 u84 84) u127 127),Z599,Z599⟩,⟨Z1659,(R (R Z5576 u93 93) u127 127),Z1659,Z1659⟩,⟨Z2825,(R Z6216 u104 104),Z2825,Z2825⟩,⟨(R Z4252 u127 127),(R Z7017 u104 104),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨(R u76 Z796 76),(R Z5302 u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1827,(R Z5701 u127 127),Z1827,Z1827⟩,⟨(R u121 Z3046 121),(R Z6382 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4632 u109 109),(R (R Z7393 u52 52) u116 116),(R Z4632 u109 109),(R Z4632 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36367 ok36367)
