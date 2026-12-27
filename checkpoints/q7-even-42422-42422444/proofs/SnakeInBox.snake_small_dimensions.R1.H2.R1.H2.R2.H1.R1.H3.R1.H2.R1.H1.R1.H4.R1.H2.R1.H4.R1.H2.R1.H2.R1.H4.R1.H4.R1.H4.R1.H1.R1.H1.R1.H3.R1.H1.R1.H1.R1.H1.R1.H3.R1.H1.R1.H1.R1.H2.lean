import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771235328007) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 981870486714236956) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 119860458373196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846534) (lf 999900281742016524) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13490069641) (lf 1116991672963498036) (lf 13490069641) (lf 13490069641)) (node (lf 96768164659336) (lf 126455380754476) (lf 96768164659336) (lf 96768164659336)) (node (lf 129206375243971) (lf 1144046255204073558) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372022478413690945710) (lf 7305658335394219212826) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5436088337) (lf 14630871130) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 8855473082258443518004) (lf 12819226795) (lf 12819226795)) (node (lf 8855378520966094717072) (lf 7674512142180183867400) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310388927) (lf 101166076461092) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48930482233367) (lf 13422362648) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989974287270054) (lf 139646433148992) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 423388398255423514) (lf 8191246156226359771144) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3260711) (lf 111063023042628) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204357) (lf 125353654517784) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 139648446742556) (lf 55528357404707) (lf 55528357404707)) (node (lf 1035937878814244998) (lf 14227783764) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960349040712) (lf 693635711039127572) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017446539126980612) (lf 1116994971498381370) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 954862082686713908) (lf 102816082665643) (lf 102816082665643)) (node (lf 43985633099788) (lf 8855491117547673960538) (lf 43985633099788) (lf 43985633099788)) (node (lf 974899) (lf 8781388857392947822624) (lf 974899) (lf 974899))) (node (node (lf 3422724115) (lf 16107044875) (lf 3422724115) (lf 3422724115)) (node (lf 132503030849709) (lf 9371846811632964010042) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 7305604282303086018568) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 101166210678822) (lf 3326211) (lf 3326211))) (node (node (lf 120407060603027) (lf 1117012562409111576) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 1117021358502264896) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699612367) (lf 7010429357724455305228) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244351) (lf 999913478834339920) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 1080949681804935196) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 810742496698466348) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 9371972926716181774420) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857655943338) (lf 891813891221798932) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 139275) (lf 954873081225707592) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 8412634130898297126964) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 139653681234026) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 999900283084193824) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004497941) (lf 1144040758518464614) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532083) (lf 131953878499386) (lf 1532083) (lf 1532083)) (node (lf 65426780905495) (lf 8191102041038283653128) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260687) (lf 936849888971980842) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 8633850931400998748188) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732696719620923834398) (lf 1080973869248593992) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504007363) (lf 7305604284502109274124) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 8781560015069509140550) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 837768496066019380) (lf 73735) (lf 73735)) (node (lf 1433767) (lf 9150485875051465343020) (lf 1433767) (lf 1433767)) (node (lf 118761216090248) (lf 15301640278) (lf 118761216090248) (lf 118761216090248)) (node (lf 132507192090831) (lf 101165136642070) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 116557561380948) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 1116991671688151092) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9150666053121420951658) (lf 1712209) (lf 1712209)) (node (lf 16711884985) (lf 8191327234213792120864) (lf 16711884985) (lf 16711884985))) (node (node (lf 810733704834072708) (lf 11543085080) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101167217803412) (lf 13422362688) (lf 101167217803412) (lf 101167217803412)) (node (lf 12691900403601495359512) (lf 909828288926007304) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3195163) (lf 999900284157935664) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1080949679992602652) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 8855473093253559795784) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7453232280287582666764) (lf 1892455) (lf 1892455)) (lf 3162463)))) (node (node (node (node (lf 548869) (lf 94567328481304) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 1116978477548617756) (lf 6644080675) (lf 6644080675)) (node (lf 56630687883331) (lf 131955086458956) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720617126) (lf 909804095509397516) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 221195) (lf 102263910039610) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 128657491050586) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 891813891624452122) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 1080983766665396314) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 9150639001836842729524) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 828744803935240200) (lf 1728595) (lf 1728595)) (node (lf 2089209) (lf 7453250308979743342630) (lf 2089209) (lf 2089209))) (node (node (lf 48929945329673) (lf 1117004865827602456) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107989973884518550) (lf 1117012562409111616) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 120410684874907) (lf 936823496263729160) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 12348883012) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 774704907143184412) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 9150611967044938924060) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453701) (lf 8412697198885266473044) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 6272613642368306118676) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 5771886603) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 7822320306140008218676) (lf 129205167038635) (lf 129205167038635)) (node (lf 13960323274) (lf 9372063002007264231514) (lf 13960323274) (lf 13960323274)) (node (lf 64877763379250) (lf 8191102054232423186464) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12013707411) (lf 16643981323) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 8412670162993851039802) (lf 132503030833297) (lf 132503030833297)) (node (lf 48384216432660) (lf 7674566185375712411656) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227913) (lf 8191246172719034187814) (lf 3227913) (lf 3227913))) (node (node (lf 981870491076804746) (lf 16107044888) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 104466155454634) (lf 8855355999663247949896) (lf 104466155454634) (lf 104466155454634)) (node (lf 17047478478) (lf 7674512144379207122956) (lf 17047478478) (lf 17047478478)) (node (lf 3178821) (lf 118759604682840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 837764098019508268) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 9150395803058917769260) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333810761) (lf 9371981933915436531796) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856929895) (lf 101165002719252) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 90119) (lf 13422911560) (lf 90119) (lf 90119)) (node (lf 26391299309580) (lf 8412670159695316156468) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449862223) (lf 8855473108646722584676) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 8781505950983259668512) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 1144042957541720170) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 8855464078357723643962) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 828755799051681800) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 8781505956480817807402) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 7527082315773431414812) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551866543) (lf 9150566955237920948296) (lf 140200551866543) (lf 140200551866543)) (node (lf 8634112179769926238370) (lf 8781343810401557757964) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342667) (lf 8191327255104513048646) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122439) (lf 954862086377865268) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 116559775957036) (lf 11879637157) (lf 11879637157)) (node (lf 50032947060803) (lf 16643981398) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203773485287) (lf 101165136936982) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695879) (lf 1026937272601968724) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 8634058110177997701172) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 5534653800828964536328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826438225983) (lf 1071944679627227168) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087519248516) (lf 1026919677798285336) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819308695) (lf 13690830912) (lf 12819308695) (lf 12819308695)) (node (lf 14564360392) (lf 101164197412872) (lf 14564360392) (lf 14564360392)) (node (lf 3326235) (lf 8781560002974881234992) (lf 3326235) (lf 3326235))) (node (node (lf 35736342749213) (lf 9150485866255372320796) (lf 35736342749213) (lf 35736342749213)) (node (lf 1017928978064261315) (lf 9371999941716876279880) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 57731273252903) (lf 7305676342096147333132) (lf 57731273252903) (lf 57731273252903)) (lf 3178857)))) (node (node (node (node (lf 286731) (lf 109960491499544) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 8486484144393913319452) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 8855464088253328293964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 8191264172823892541452) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 102260353220619) (lf 1269899) (lf 1269899)) (node (lf 32438747488291) (lf 9372062976718496792620) (lf 32438747488291) (lf 32438747488291)) (node (lf 8634058123378647646346) (lf 8486529214475047567450) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129789599792) (lf 101165405372442) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14026940553) (lf 15301959780) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446959) (lf 9372062981116543303732) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 7969669054559328321544) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 8781442903887011250214) (lf 3162371) (lf 3162371))) (node (node (lf 50029725442067) (lf 1080980466318344216) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622837) (lf 16107044928) (lf 16711622837) (lf 16711622837)) (node (lf 120410617757850) (lf 5534689831825006821388) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178801) (lf 972886383511928902) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 954848892238331932) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 8855491083462813499420) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852103) (lf 128657088397396) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830449360938) (lf 7453205263087864905748) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 112710479093893) (lf 1138752) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 8486403092794760036404) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758972044) (lf 136354743648356) (lf 13758972044) (lf 13758972044)) (node (lf 1859795) (lf 828759099197227040) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 17046683659) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1053944574500323386) (lf 3959857203) (lf 3959857203)) (node (lf 118761551708308) (lf 6493992579054663139336) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178765) (lf 8191327237512327004198) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 1117018059967332376) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 8412670170690432434248) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181475939) (lf 8781316788803793485836) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 8781560010671462629438) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 11543085063) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 900814488306450476) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 9150666041026793046100) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826438324327) (lf 7305631311597431685142) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385031) (lf 1144024265575612488) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 9150539922645040398388) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 9371999957110039068772) (lf 16040730831) (lf 16040730831)) (node (lf 2023655) (lf 1071944679626932256) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840614172431630340) (lf 900805692213133336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3557179412) (lf 9150620990736868098106) (lf 3557179412) (lf 3557179412)) (node (lf 66526426882121) (lf 7674611221371986198536) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326229) (lf 8781541985277836836906) (lf 3326229) (lf 3326229))) (node (node (lf 87971467526284) (lf 8486313007608072929308) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362584112) (lf 131954818023496) (lf 4362584112) (lf 4362584112)) (node (lf 57181383442468) (lf 7305631306099873546252) (lf 57181383442468) (lf 57181383442468)) (node (lf 3260753) (lf 8191327257303536304202) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1122313) (lf 12080734260) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 9150539918246993887276) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 1053968763756265558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485231) (lf 6272613645666841002010) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 125353654517846) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 128654940913716) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 6272523563778688778248) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826371108926) (lf 7305676355290286866468) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 84023517438318590189256710) (lf 12482723864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16577405079) (lf 1026937269984591936) (lf 16577405079) (lf 16577405079)) (node (lf 136354006204616) (lf 891787497708224520) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277089) (lf 1071953475720249392) (lf 3277089) (lf 3277089))) (node (node (lf 10625473221738958618640) (lf 9150503880653881835548) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55530505183301) (lf 116561923440716) (lf 55530505183301) (lf 55530505183301)) (node (lf 4353927054535982596134) (lf 8781415867995595816972) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 3244399)))) (node (node (node (node (lf 548899) (lf 119856096296984) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 126454307012636) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 9150639015030982262860) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642341) (lf 7674521155976508391444) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143932933) (lf 1026922978950807610) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884478223274941366282) (lf 8412553066105004310580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 9371972930014716657754) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174948529) (lf 6493992592248802672672) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252833928) (lf 15704580202) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 900822185827434554) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 6125012661583527231496) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 909828290939273254) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 125351037157400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088820293674) (lf 1117018059967332416) (lf 34088820293674) (lf 34088820293674)) (node (lf 69825364451359) (lf 6124985642184786214924) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309873) (lf 936859785516154954) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 9372026939125384740892) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 8486529211176512684116) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 828753600833699860) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7526974222789667537028) (lf 128652189450304) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913990596238000266) (lf 9371846808334429126708) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 136354877866086) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 101165807730720) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1144039659006836836) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 8855419042361449857082) (lf 1482931) (lf 1482931)) (node (lf 52232775720983) (lf 6272640657369000624136) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 7010555475006696325162) (lf 3326221) (lf 3326221))) (node (node (lf 17594132414484) (lf 1144050653250650136) (lf 17594132414484) (lf 17594132414484)) (node (lf 69823350956091) (lf 13422477384) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772459235) (lf 6272586616372495335436) (lf 15772459235) (lf 15772459235)) (node (lf 3260743) (lf 108858631045188) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 1053936880133685292) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368627269638) (lf 11543248940) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 118761216090310) (lf 1035947767908483158) (lf 118761216090310) (lf 118761216090310)) (node (lf 110621361578709332299202606) (lf 8191075027137100775446) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81605370723245044590002182) (lf 13690830859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 1026919677798563892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 9150639029324633423974) (lf 14966972615) (lf 14966972615)) (node (lf 8121139304) (lf 8781541979780278698016) (lf 8121139304) (lf 8121139304))) (node (node (lf 99516339626117) (lf 1035913683047514136) (lf 99516339626117) (lf 99516339626117)) (node (lf 101167217918116) (lf 9372062984415078187066) (lf 101167217918116) (lf 101167217918116)) (node (lf 48933972287513) (lf 8191147077034557440008) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 101166881472560) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 9371756723147742019612) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 8855464086054305038408) (lf 4765294659) (lf 4765294659)) (node (lf 15369781412) (lf 7010501415318493364236) (lf 15369781412) (lf 15369781412)) (node (lf 3211609) (lf 8781650096957661364312) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9740205143286557491204) (lf 1053941278180196404) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 1144008871808516140) (lf 12416491657) (lf 12416491657)) (node (lf 113813212455107) (lf 1080992560946430038) (lf 113813212455107) (lf 113813212455107)) (node (lf 9372026984762366017710) (lf 7453205266386399789082) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214731785) (lf 139646433148939) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 8486529193584326639668) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 8781280757807751200776) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718431) (lf 7453277329477995986980) (lf 17114718431) (lf 17114718431))) (node (node (lf 18143619768341) (lf 136347495432216) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819161239) (lf 119852807929920) (lf 12819161239) (lf 12819161239)) (node (lf 51683154083914) (lf 1071931485487398920) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309861) (lf 972881985465417790) (lf 3309861) (lf 3309861))) (node (node (lf 10805805200) (lf 8634031075386093895708) (lf 10805805200) (lf 10805805200)) (node (lf 55530505150469) (lf 9150539935839179931724) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726941383) (lf 101164465553420) (lf 135805726941383) (lf 135805726941383)) (lf 3342703))))) (node (node (node (node (node (lf 90117) (lf 136348770959367) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 10469687324) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 125358016593996) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720846502) (lf 101164465848332) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 900799099506311300) (lf 1144013269854748679) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166211170440) (lf 128654404042796) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314784459) (lf 1144050653250650198) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 8781397861293667696666) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 1026940571136852058) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 9150620987438333214772) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823360118928) (lf 7969660047360073564168) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140204310257855) (lf 1071957877390688292) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 48929945346057) (lf 1080973869248479256) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974287270038) (lf 14630469696) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610245066955) (lf 891787499989942280) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 114361557975108) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335429) (lf 128652189450264) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 8486529180390187106332) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177416278150) (lf 1035944469373567060) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13282196222757368004680) (lf 7305604288900155785236) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81000834017453136398098442) (lf 1144016569262653498) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129204361732267) (lf 12080119860) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336164282380) (lf 9150639022727563657306) (lf 42336164282380) (lf 42336164282380)) (node (lf 811091) (lf 828753601639006240) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 16107266160) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 112162668904506) (lf 16174686383) (lf 16174686383)) (node (lf 48384216547396) (lf 828750301493461000) (lf 48384216547396) (lf 48384216547396)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 15301640216) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 1117024657037197376) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967062734) (lf 666609715228344332) (lf 14967062734) (lf 14967062734)) (node (lf 3277119) (lf 114361558171728) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 1116978478555529244) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 98967589650476) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745221) (lf 8634112170965712289876) (lf 57730333745221) (lf 57730333745221)) (node (lf 129207784521898) (lf 936849887495585812) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 253969) (lf 109960491614280) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 8633995059783214399540) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 136355548954736) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 101165808025632) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190542357) (lf 1080992562758418538) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 136351925076026) (lf 1466531) (lf 1466531)) (node (lf 4353854988144777773126) (lf 747672311913824264) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3293455) (lf 999900283755282474) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 9150359765465805717532) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732696719070832476190) (lf 1117002666804428872) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 7969930297422576746566) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 900818890580885556) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 9371846803936382615596) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 15435874390) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 936849887629803542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433739) (lf 14227767303) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 1144013269855027252) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 9372063010803357253738) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905708208312) (lf 972865487422292000) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 954848892909928580) (lf 1116987273641295896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819308723) (lf 1053952271081603136) (lf 12819308723) (lf 12819308723)) (node (lf 12691900403601361141784) (lf 936849886690279432) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244315) (lf 101166881767472) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 1116978477548437532) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 9150620998433449492552) (lf 15235342531) (lf 15235342531)) (node (lf 57731273482311) (lf 8781397853597086302220) (lf 57731273482311) (lf 57731273482311)) (lf 3277151)))) (node (node (node (node (lf 155655) (lf 98965375057944) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 1144000075715493916) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 136353133035596) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 7453376395475658784780) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 900822189115768890) (lf 352267) (lf 352267)) (node (lf 58827026571307) (lf 9150620983040286703660) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043708269824413548682) (lf 131956025983066) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454063665) (lf 909828290133966874) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940557) (lf 1117012563684425818) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 9371999930721760002100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 675614715459846152) (lf 5839167571) (lf 5839167571)) (node (lf 2089201) (lf 8781415882289246978086) (lf 2089201) (lf 2089201))) (node (node (lf 48930482233353) (lf 14227767320) (lf 48930482233353) (lf 48930482233353)) (node (lf 1515701) (lf 15301640256) (lf 1515701) (lf 1515701)) (node (lf 122060489244874) (lf 8191327221019652587528) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244331) (lf 130854232637508) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 810733704162213916) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 9371972895929856196636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964805) (lf 8634058127770183745620) (lf 48933166964805) (lf 48933166964805)) (node (lf 60480320979018) (lf 828750302298767380) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 112710479126669) (lf 119856096297024) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082649251) (lf 900818887292551220) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362968260748) (lf 126459138850916) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023651) (lf 747685506053357600) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 16644137080) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 8634031091878768312378) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530389) (lf 7969714090555602108424) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260681) (lf 8781541983078813581350) (lf 3260681) (lf 3260681))) (node (node (lf 981886983818403978) (lf 16643981336) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 104466155454618) (lf 9150503904843137646664) (lf 104466155454618) (lf 104466155454618)) (node (lf 139652943790286) (lf 7969660049559096819724) (lf 139652943790286) (lf 139652943790286)) (node (lf 3195205) (lf 122058139566174) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 94567328645164) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 9371756731943835041836) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 8855491114249139077204) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574827) (lf 7674755343157132083220) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253963) (lf 1035937874518523976) (lf 253963) (lf 253963)) (node (lf 24741830492172) (lf 8486457135990288580660) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027448523) (lf 9150621013826612281444) (lf 14027448523) (lf 14027448523)) (node (lf 2040055) (lf 891800691847757856) (lf 2040055) (lf 2040055))) (node (node (lf 46732801122309) (lf 1117024658312331376) (lf 46732801122309) (lf 46732801122309)) (node (lf 1482805) (lf 9150611983537613340730) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 7010528434717234380808) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227925) (lf 972870983906525226) (lf 3227925) (lf 3227925))) (node (node (lf 87971467575444) (lf 810733700605444124) (lf 87971467575444) (lf 87971467575444)) (node (lf 17114325167) (lf 125357748158536) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 6272613637970259607564) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 972886378143219782) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 98965106901044) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 8412670155297269645356) (lf 12416508069) (lf 12416508069)) (node (lf 58829040083011) (lf 17046683734) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411994831) (lf 1071957876451164182) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 1080980468130512980) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 9371927873127721943092) (lf 3154468903) (lf 3154468903)) (node (lf 12396716465226540187664) (lf 5682227753418909384712) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 69826908110942) (lf 828753601907441700) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1237015) (lf 1035926877187244056) (lf 1237015) (lf 1237015)) (node (lf 16577454265) (lf 1117004865827602496) (lf 16577454265) (lf 16577454265)) (node (lf 16644776148) (lf 1071957875511640072) (lf 16644776148) (lf 16644776148)) (node (lf 3178785) (lf 8191291214212866113584) (lf 3178785) (lf 3178785))) (node (node (lf 35736342732825) (lf 9371846795140289593372) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505150531) (lf 9150666034429723279432) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 7453250294686092181516) (lf 65428391780423) (lf 65428391780423)) (lf 3211625)))) (node (node (node (node (lf 548875) (lf 112159514787864) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 8634058096983858167836) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 9150611993433217990732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 909804097522712588) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1400971) (lf 102263910219834) (lf 1400971) (lf 1400971)) (node (lf 58827831894059) (lf 7379535397975390371892) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 8634103167064992415834) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129386946608) (lf 8781505947684724785178) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 11879587985) (lf 15436144742) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 102260353269818) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 8191029983444245594120) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 855785095410728998) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 1117009263874179096) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 16643981376) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 5682263784414951669772) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 999907981276201030) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 981870490002604060) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 9150638988642703196188) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874311) (lf 131955623329876) (lf 57729796874311) (lf 57729796874311)) (node (lf 495454789460115498) (lf 7674566191972782178324) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 112711552835717) (lf 125353386082368) (lf 112711552835717) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 8633977045384704884788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13960323212) (lf 139653278580836) (lf 13960323212) (lf 13960323212)) (node (lf 1859763) (lf 7674638256163890004000) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 17046790270) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 1116994970223034426) (lf 3557187619) (lf 3557187619)) (node (lf 14295908500) (lf 828752500516749320) (lf 14295908500) (lf 14295908500)) (node (lf 3195149) (lf 999890383721447462) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 1117019159478976536) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8634031099575349706824) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 6272568601973985820684) (lf 6778806307) (lf 6778806307)) (node (lf 3162439) (lf 8191327250706466537534) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 11543830572) (lf 9463472261) (lf 9463472261)) (node (lf 1324083581831888902) (lf 954857684640202796) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 114912455614601) (lf 9372026969911710318676) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324303) (lf 7453205264187376533526) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385055) (lf 1144024265844047944) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 9371900851529957670964) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 9150666049822886068324) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7674737335355692335136) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 954848888546885656) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140413874196) (lf 9150639005135377612858) (lf 29140413874196) (lf 29140413874196)) (node (lf 48934106505241) (lf 8191120055436793167880) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162391) (lf 8781559999676346351658) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 8633886960198017777692) (lf 2214846491) (lf 2214846491)) (node (lf 4362584096) (lf 136352864600136) (lf 4362584096) (lf 4362584096)) (node (lf 55531914428452) (lf 7453205258689818394636) (lf 55531914428452) (lf 55531914428452)) (node (lf 3293521) (lf 972891875701358672) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9739988966106397196292) (lf 1026919680415924276) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 9371900847131911159852) (lf 12416508041) (lf 12416508041)) (node (lf 99740291179273090748661770) (lf 1080990361923141718) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773452495) (lf 828750302701420570) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 136347495612423) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (node (lf 132505178595529) (lf 6493884492663606050824) (lf 132505178595529) (lf 132505178595529)) (node (lf 572022031244836926) (lf 7453250307880231714852) (lf 572022031244836926) (lf 572022031244836926))) (node (node (lf 10256777031044749778950) (lf 1116994970222805016) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819259559) (lf 1053958868151468096) (lf 12819259559) (lf 12819259559)) (node (lf 1794139) (lf 936823494653018120) (lf 1794139) (lf 1794139)) (node (lf 3326241) (lf 104465953226814) (lf 3326241) (lf 3326241))) (node (node (lf 10625612834976808796176) (lf 116558702215196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042054213) (lf 8412670172889455689804) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 7010555458514021908492) (lf 131407143526599) (lf 131407143526599)) (lf 3260783)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 128653330300956) (lf 15235113123) (lf 15235113123)) (node (lf 127007486173379) (lf 9371999943915899535436) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 7969669061156398088212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217805837) (lf 1035930178205564986) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 8633913994989921583156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 8855473103149164445786) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124760752) (lf 828752502127362080) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1204243) (lf 15704342539) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 109963645616186) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981901281160872082) (lf 6272586614173472079880) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260675) (lf 936849888703545382) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897477251082) (lf 126450683002904) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34088820293658) (lf 1144039658134208576) (lf 34088820293658) (lf 34088820293658)) (node (lf 12913148743045081579550) (lf 6272559594774731063308) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326257) (lf 972888582535184458) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7158066364012550996100) (lf 1026906486276390940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 9372062967922403770396) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 8634103163766457532500) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207851638955) (lf 828755799856988180) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7527046280383705464964) (lf 131950724382784) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 7822338320538517733428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 139653412798566) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 891813892027105312) (lf 8523817079) (lf 8523817079))) (node (node (lf 29138736029715) (lf 1053968765970890854) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550840499) (lf 125356808634426) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 828753600028393480) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 7305703380186586021930) (lf 3162383) (lf 3162383))) (node (node (lf 17594132414476) (lf 6641602571436743295004) (lf 17594132414476) (lf 17594132414476)) (node (lf 69823350956079) (lf 1026930672914841672) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 828747003226963980) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 972891874627551300) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 1080958477897957420) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1116987273641459756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362699792520) (lf 1080983764853276758) (lf 114362699792520) (lf 114362699792520)) (node (lf 110621361574202983892762670) (lf 828752501456273430) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187979) (lf 13691347020) (lf 1187979) (lf 1187979)) (node (lf 96768634470540) (lf 1035926877187522612) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714439) (lf 9150666050922397696102) (lf 16040714439) (lf 16040714439)) (node (lf 8121139288) (lf 8191264183819008819232) (lf 8121139288) (lf 8121139288))) (node (node (lf 117108525670533) (lf 1080949679992307736) (lf 117108525670533) (lf 117108525670533)) (node (lf 101167217918100) (lf 918844280247222336) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526426865689) (lf 8781442887394336833544) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 891813893100847152) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 102265050841116) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 9150611991234194735176) (lf 5033730115) (lf 5033730115)) (node (lf 15369781412) (lf 7453223273088327909388) (lf 15369781412) (lf 15369781412)) (node (lf 3227993) (lf 1071978764487688286) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9740205143287027277830) (lf 1080962875676033076) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589961) (lf 119858310889516) (lf 12416589961) (lf 12416589961)) (node (lf 120410416455883) (lf 1117021358502264918) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855513644349823500462) (lf 7969714100451206758426) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473609) (lf 14630469639) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 8634103146174271488052) (lf 12819243183) (lf 12819243183)) (node (lf 132505178546321) (lf 5682263782215928414216) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718399) (lf 936849888569327652) (lf 17114718399) (lf 17114718399))) (node (node (lf 13745439023113) (lf 139646432968728) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577454247) (lf 704576) (lf 16577454247) (lf 16577454247)) (node (lf 51683154083866) (lf 7453376393276635529224) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162407) (lf 104465953521726) (lf 3162407) (lf 3162407))) (node (node (lf 1319068) (lf 8855392004271011168284) (lf 1319068) (lf 1319068)) (node (lf 55531042021381) (lf 9371900864724097204300) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941351) (lf 909828289194442764) (lf 135805726941351) (lf 135805726941351)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 85763786211335) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 1026906483659030556) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 126457528238156) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 1071957875780075532) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1138699) (lf 1144013270459334708) (lf 1138699) (lf 1138699)) (node (lf 101166882275464) (lf 136350985551916) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416439491) (lf 125358956118106) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913489) (lf 8781415875692177211418) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940489) (lf 1035947770391609434) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 9371981916323250487348) (lf 12819226791) (lf 12819226791)) (node (lf 1080978823360086160) (lf 5682272789415183171592) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140203773386943) (lf 828755801064947750) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143619751945) (lf 1117002666804314136) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107986675349635222) (lf 1035947767908483136) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245066907) (lf 8781541966586139164680) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 118759604551748) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597573) (lf 131950724382744) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 8634103132980131954716) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 1117009263874195540) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044872) (lf 7453178241490100633620) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 95117487743109) (lf 109960223064128) (lf 95117487743109) (lf 95117487743109)) (node (lf 102815948431523) (lf 1080962874132135988) (lf 102815948431523) (lf 102815948431523)) (node (lf 43985633050636) (lf 9371999951612480929882) (lf 43985633050636) (lf 43985633050636)) (node (lf 811059) (lf 7674593220167616217120) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 16643981319) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 9150503897146556252218) (lf 11879686289) (lf 11879686289)) (node (lf 48384216547348) (lf 720650711733633032) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178761) (lf 7453376409769309945894) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 15435874328) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 1144050653250650176) (lf 105015911211163) (lf 105015911211163)) (node (lf 17047478490) (lf 7305577262904345001996) (lf 17047478490) (lf 17047478490)) (node (lf 3309887) (lf 1071971072872398928) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 1116978478823964700) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 8486313016404165951532) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 8855473099850629562452) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 972878684514615316) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385041) (lf 981894679258415176) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 954862082821095476) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 139654083887216) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 1071957877122252832) (lf 7986798679) (lf 7986798679))) (node (node (lf 29138736029701) (lf 1117021359777448042) (lf 29138736029701) (lf 29138736029701)) (node (lf 1466515) (lf 8486529196882861523002) (lf 1466515) (lf 1466515)) (node (lf 4353827965996922093590) (lf 8781397851398063046664) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3326223) (lf 101166479114282) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 9371720694350722990108) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325103) (lf 1144024264971305032) (lf 12819325103) (lf 12819325103)) (node (lf 15772442819) (lf 7969687071156861091852) (lf 15772442819) (lf 15772442819)) (node (lf 3260747) (lf 936857581124190278) (lf 3260747) (lf 3260747)))) (node (node (node (lf 319495) (lf 918833289358835764) (lf 319495) (lf 319495)) (node (lf 1892519) (lf 112161729380396) (lf 1892519) (lf 1892519)) (node (lf 50033081294923) (lf 15704342614) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735783) (lf 972878684648833046) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695883) (lf 14228185172) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 9372063014101892137072) (lf 62127843418185) (lf 62127843418185)) (node (lf 2089087) (lf 999887085186564128) (lf 2089087) (lf 2089087))) (node (node (lf 954862087519248530) (lf 900818886352863256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416606375) (lf 1117002666804314176) (lf 12416606375) (lf 12416606375)) (node (lf 136903762026697) (lf 972878683709308936) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277083) (lf 1071957878195994672) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 7822320292945868685340) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 9371981927318366765128) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 828755799320117260) (lf 61029942616135) (lf 61029942616135)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 102263909990424) (lf 548871) (lf 548871)) (node (lf 3422904355) (lf 119857237147676) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 139651667968076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 8781541968785162420236) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 614411) (lf 918836587893719098) (lf 614411) (lf 614411)) (node (lf 58826892337187) (lf 9150638997438796218412) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634004080183119200394) (lf 136354072559706) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129789796432) (lf 936849887898239002) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 10805715081) (lf 15301640199) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 9150666023434607001652) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7453160220494521352200) (lf 6107603027) (lf 6107603027)) (node (lf 2040049) (lf 828759099599880230) (lf 2040049) (lf 2040049))) (node (node (lf 396334361072533512) (lf 1026937269984591896) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 16711622837) (lf 15435874368) (lf 16711622837) (lf 16711622837)) (node (lf 122060489244826) (lf 972852293282758664) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260715) (lf 909835988728627270) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 837755301926486044) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 8634112140179386712092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 125358553464916) (lf 57729259987013) (lf 57729259987013)) (node (lf 60480320978986) (lf 720657308803399700) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 112711552868493) (lf 1105984) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361715875) (lf 109963242962996) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968260748) (lf 128658162139236) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023635) (lf 8781397864592202580000) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 17046683655) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 9150539925943575281722) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14497259730) (lf 8191075019440519381000) (lf 14497259730) (lf 14497259730)) (node (lf 3293449) (lf 8781559997477323096102) (lf 3293449) (lf 3293449))) (node (node (lf 981886983751221386) (lf 17046683672) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 104466155389082) (lf 9371864833728054919240) (lf 104466155389082) (lf 104466155389082)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 1071978769453793374) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 900814488306286599) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 102266124582956) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 9150639019429028773972) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574823) (lf 972858890352525332) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385035) (lf 1053952273028038728) (lf 385035) (lf 385035)) (node (lf 26391299260428) (lf 8634031088580233429044) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027448519) (lf 9371981942711529554020) (lf 14027448519) (lf 14027448519)) (node (lf 17114783975) (lf 936836688792551456) (lf 17114783975) (lf 17114783975))) (node (node (lf 83417800140907063963435012) (lf 1144046256076603504) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 9371972912422530613306) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 7305676339897124077576) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277077) (lf 7453376411968333201450) (lf 3277077) (lf 3277077))) (node (node (lf 87971467575436) (lf 98966515908636) (lf 87971467575436) (lf 87971467575436)) (node (lf 139650796044462) (lf 126457259802696) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 828750301761896460) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211601) (lf 999907975907491910) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 981883684142137396) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 8486457131592242069548) (lf 11208532105) (lf 11208532105)) (node (lf 58829979623499) (lf 1117018059967332438) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 1071939182068793366) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 927837190414745734) (lf 1106006) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228243499) (lf 125356405981236) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226405969936) (lf 5903588682303826657288) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826908110910) (lf 828755800930730020) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 47830836387863) (lf 1080962874132037656) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416508055) (lf 116554004594752) (lf 12416508055) (lf 12416508055)) (node (lf 136354006204616) (lf 7453340364479616499720) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211553) (lf 8191327243009885143088) (lf 3211553) (lf 3211553))) (node (node (lf 35736342732817) (lf 8412634117704157593628) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042021443) (lf 9372026963314640552008) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 7969759128750899150860) (lf 61029808136231) (lf 61029808136231)) (lf 3309929)))) (node (node (node (node (lf 286739) (lf 116557561364504) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 9150566931048665137180) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 8855473095452583051340) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454243913) (lf 8781559983183671934988) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1663115) (lf 981886982677020730) (lf 1663115) (lf 1663115)) (node (lf 58827831861283) (lf 837768492509249588) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 8855464095949909688410) (lf 1679437) (lf 1679437)) (node (lf 16175194321) (lf 8781541976481743814682) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027071633) (lf 15435874315) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446957) (lf 12482773050) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 5903651732698609958920) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 101166210383910) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 119852807929880) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 17046683712) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 5903624713299868942348) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 108864000032838) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 9371999917527620468764) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453641) (lf 136353669906516) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 7969714097152671875092) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552966797) (lf 125353654517824) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 8855337974269622157364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 128658296356966) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7969786161343779700768) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1053967666459263076) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 8412697184591615311930) (lf 3557187603) (lf 3557187603)) (node (lf 14497259668) (lf 8191093033839028895752) (lf 14497259668) (lf 14497259668)) (node (lf 3244301) (lf 8781650069469870669862) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 1117021358502264856) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 9150539933640156676168) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 7453160222693544607756) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 936857579513495620) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 11543863340) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 94563771875372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 9372062998708729348180) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324271) (lf 7674566193072293806102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647199) (lf 981896878281670732) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 981883680853770292) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 9372026978707803340900) (lf 14966972619) (lf 14966972619)) (node (lf 66528440295513) (lf 8191246169420499304480) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117108525670547) (lf 10469212184) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557064724) (lf 9371999934020294885434) (lf 3557064724) (lf 3557064724)) (node (lf 66526426882073) (lf 8781415865796572561416) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211543) (lf 8781587021274110623786) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 8855247889082935050268) (lf 2214846487) (lf 2214846487)) (node (lf 4362469408) (lf 139651399532616) (lf 4362469408) (lf 4362469408)) (node (lf 57181383196708) (lf 7969714092754625363980) (lf 57181383196708) (lf 57181383196708)) (node (lf 3342673) (lf 999913473465630800) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 1035926879670681652) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 11543429164) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385855918090) (lf 1117019159478976598) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773452463) (lf 720660607338283034) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 136348770959446) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579145) (lf 7453115184498247565320) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114783967) (lf 828759099465662500) (lf 17114783967) (lf 17114783967))) (node (node (lf 10256777031044682629126) (lf 524312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819259543) (lf 1117009263874179136) (lf 12819259543) (lf 12819259543)) (node (lf 52232909840411) (lf 972852292208853000) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 891817192172601406) (lf 3178789) (lf 3178789))) (node (node (lf 10625612834976808763408) (lf 8412670146501176623132) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042086981) (lf 8486457149184428113996) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 7453277316283856453644) (lf 131407143526567) (lf 131407143526567)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 196619) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 131951865233436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 9150666036628746534988) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500738633) (lf 6272586620770541846548) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 1053944576715079738) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 9150422829054728552500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 9150621008329054142554) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 7969732118148251156512) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 15704612970) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 8633977048683239768122) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 6493947543058389352456) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 972878685722574886) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897410068490) (lf 136347495612440) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820228122) (lf 1117019159478976576) (lf 34088820228122) (lf 34088820228122)) (node (lf 12913288357382577569822) (lf 6493920523659648335884) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277107) (lf 1071967774337515594) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 1035913685531148316) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 7379508371979579588652) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852101) (lf 8855464092651374805076) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857656139978) (lf 855785094202769428) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7527046286980976582794) (lf 136348770959424) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 918833285802065972) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 131957099724906) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 936849888300892192) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465171) (lf 1117019160754192486) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 126456320278586) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 747672309497905160) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 8781442906086034505770) (lf 3211535) (lf 3211535))) (node (node (lf 15944663597068) (lf 8043555121041219354652) (lf 15944663597068) (lf 15944663597068)) (node (lf 69823350956063) (lf 1035937872303800392) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 7010456379322219577356) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 114356189265988) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 900814489246040108) (lf 1368227) (lf 1368227)) (node (lf 118760746303624) (lf 1117012562409111638) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507192090855) (lf 828753600967917590) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187975) (lf 1053954472319729740) (lf 1187975) (lf 1187975)) (node (lf 95119165653132) (lf 1053941275965440052) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040845519) (lf 9372026979807314968678) (lf 16040845519) (lf 16040845519)) (node (lf 8121024600) (lf 8191291205416773091360) (lf 8121024600) (lf 8121024600))) (node (node (lf 117110136348821) (lf 1116978477548142616) (lf 117110136348821) (lf 117110136348821)) (node (lf 828761849185206420) (lf 954873077803057216) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426767385) (lf 101164197117960) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326231) (lf 936849889374634032) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 9150422815860589019164) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 9371972920119112007752) (lf 5033746499) (lf 5033746499)) (node (lf 15369781412) (lf 828753600296828940) (lf 15369781412) (lf 15369781412)) (lf 3277145))) (node (node (node (lf 9731907717) (lf 1080962875944468532) (lf 9731907717) (lf 9731907717)) (node (lf 828759099600830600) (lf 9150566939844758159404) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129206509478091) (lf 1144042956669141078) (lf 129206509478091) (lf 129206509478091)) (node (lf 9372026984762365821102) (lf 8191075029336124031002) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5435957257) (lf 14630838362) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 9150611980239078457396) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118984) (lf 5903624711100845686792) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114587327) (lf 972878685588357156) (lf 17114587327) (lf 17114587327))) (node (node (lf 48929945346069) (lf 918844280247222296) (lf 48929945346069) (lf 48929945346069)) (node (lf 16577454231) (lf 128649974693952) (lf 16577454231) (lf 16577454231)) (node (lf 51683154018330) (lf 7674737322161552801800) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211559) (lf 1071961177267748926) (lf 3211559) (lf 3211559))) (node (node (lf 10805805200) (lf 9150539909450900865052) (lf 10805805200) (lf 10805805200)) (node (lf 97926090784102505085681668) (lf 13690912844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 936849886958714892) (lf 131407143297191) (lf 131407143297191)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 85771235328024) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 1053928081825906716) (lf 3422855203) (lf 3422855203)) (node (lf 56630687899719) (lf 128656551526476) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 7453340366678639755276) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 106507) (lf 1144013270727770164) (lf 106507) (lf 106507)) (node (lf 101166882259080) (lf 139649520484396) (lf 101166882259080) (lf 101166882259080)) (node (lf 129207314800843) (lf 126458467762266) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856913457) (lf 8781442897289941483546) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715085) (lf 1053962168901124186) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 8855491096656953032756) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823225868432) (lf 6272568599774962565128) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1148553160883421374) (lf 7305676356389798494246) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 48930482233365) (lf 13690830872) (lf 48930482233365) (lf 48930482233365)) (node (lf 1107989974287171734) (lf 1053962166686400576) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245001371) (lf 7969930263337716285448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 122058139484228) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138823) (lf 136348770959384) (lf 1138823) (lf 1138823)) (node (lf 55528357404677) (lf 8855464061865049227292) (lf 55528357404677) (lf 55528357404677)) (node (lf 1646665) (lf 119860995244116) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 7969687075554907602964) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 112159514787904) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204227498147) (lf 1116991671687970868) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082829) (lf 9372026973210245202010) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 7969741125347505913888) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 116560715481146) (lf 16174686381) (lf 16174686381)) (node (lf 46734747664404) (lf 7305631303900850290696) (lf 46734747664404) (lf 46734747664404)) (node (lf 3211529) (lf 7674737338654227218470) (lf 3211529) (lf 3211529))) (node (node (lf 837755303000948874) (lf 15704342552) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 102816351084699) (lf 8412634141893413404744) (lf 102816351084699) (lf 102816351084699)) (node (lf 139652943790286) (lf 7453151215494289850380) (lf 139652943790286) (lf 139652943790286)) (node (lf 3350935) (lf 999917876880851032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 810742500255236140) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 8633886968994110799916) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 9150621005030519259220) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 999900282278887444) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 13422878792) (lf 647185) (lf 647185)) (node (lf 26391299309604) (lf 116560312827956) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731143) (lf 139654620758136) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 7305766425083811184672) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801155093) (lf 1144042956669141003) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 8634103149472806371386) (lf 12550824099) (lf 12550824099)) (node (lf 4353854987594686316566) (lf 6494019600652427411464) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3178773) (lf 1071957877793341482) (lf 3178773) (lf 3178773))) (node (node (lf 88521223348365) (lf 7379508363183486566428) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325179) (lf 119860189937736) (lf 17114325179) (lf 17114325179)) (node (lf 15772442787) (lf 8191048000041778364428) (lf 15772442787) (lf 15772442787)) (node (lf 3293515) (lf 8781587036667273412678) (lf 3293515) (lf 3293515)))) (node (node (node (lf 581639) (lf 954862086109429812) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 9150503889449974857772) (lf 15503515811) (lf 15503515811)) (node (lf 58829174317131) (lf 16107044950) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192058031) (lf 999900282413105174) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433735) (lf 14227767307) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 8412697181293080428596) (lf 4228259887) (lf 4228259887)) (node (lf 12396576851988690042896) (lf 5460866824533992112136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826975227999) (lf 8781650066171335786528) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 954862087049461892) (lf 12080021528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819308711) (lf 1144024264971190336) (lf 12819308711) (lf 12819308711)) (node (lf 136354006204616) (lf 999900281473581064) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293467) (lf 8781541988576371720240) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 109961632350236) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 8855491107652069310536) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 7010528436916257636364) (lf 61029942616103) (lf 61029942616103)) (lf 3342687)))) (node (node (node (node (lf 155659) (lf 109960223064088) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 8412697168098940895260) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 8486529206778466173004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 7969903243938975268876) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 954865384912748602) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 9150666019036560490540) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 139652607492186) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129789796400) (lf 972878684917268506) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 11879456905) (lf 15301927012) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 9372026952319524274228) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 7674521149379438624776) (lf 6107619411) (lf 6107619411)) (node (lf 17047683312) (lf 7305703377987562766374) (lf 17047683312) (lf 17047683312))) (node (node (lf 1269787) (lf 1035944469373550616) (lf 1269787) (lf 1269787)) (node (lf 2039993) (lf 15704342592) (lf 2039993) (lf 2039993)) (node (lf 122060489179290) (lf 1071931485487693832) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309867) (lf 936857586492899398) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 918820095219302428) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 9150620974244193681436) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 126458065109076) (lf 40136939708425) (lf 40136939708425)) (node (lf 60480320782378) (lf 7305631310497920057364) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 95118293049477) (lf 524299) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 8412616116499787612212) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362968260748) (lf 131956697071716) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023603) (lf 7969759139746015428640) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 17046757502) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 12482953274) (lf 1466419) (lf 1466419)) (node (lf 118761551708308) (lf 6272631650169745866760) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326217) (lf 8781587019075087368230) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 1080989262411497496) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 116561655005256) (lf 102816283967642) (lf 102816283967642)) (node (lf 6913040483) (lf 666609717644263436) (lf 6913040483) (lf 6913040483)) (node (lf 3260741) (lf 130854232637544) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 981879286095626284) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 9150422824656682041388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 9371999948313946046548) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856897071) (lf 828750302432985110) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647179) (lf 1117002667811340360) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 8855392017465150701620) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 9150639028225121796196) (lf 14966989007) (lf 14966989007)) (node (lf 2089207) (lf 999887084515262496) (lf 2089207) (lf 2089207))) (node (node (lf 83418980732527781374738436) (lf 1144050654123114616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557179428) (lf 8634112156672061128762) (lf 3557179428) (lf 3557179428)) (node (lf 48934106603545) (lf 7453250292487068925960) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293461) (lf 7674737340853250474026) (lf 3293461) (lf 3293461))) (node (node (lf 86321998758028) (lf 8412526031313100505116) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356162593) (lf 128656283091016) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383442500) (lf 720652910756888588) (lf 57181383442500) (lf 57181383442500)) (node (lf 3244369) (lf 8781650087062056714310) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 12080701492) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 8634031084182186917932) (lf 12416589991) (lf 12416589991)) (node (lf 58829979639883) (lf 1144039658134208598) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773485263) (lf 8191246163922941165590) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 704523) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 126455917625396) (lf 7449468971) (lf 7449468971)) (node (lf 114912858317001) (lf 6051162634893771505672) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826907979838) (lf 7010528450110397169700) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 10256524826167014998022) (lf 1116991671687872536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16577405095) (lf 14227767360) (lf 16577405095) (lf 16577405095)) (node (lf 16644776136) (lf 8781505937789120135176) (lf 16644776136) (lf 16644776136)) (node (lf 3244321) (lf 999895881279586352) (lf 3244321) (lf 3244321))) (node (node (lf 87045020344130017658339344) (lf 8633995046589074866204) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 9372062992111659581512) (lf 46734412161093) (lf 46734412161093)) (node (lf 4353927054535982596166) (lf 8191120057635816423436) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 3162479)))) (node (node (node (node (lf 548883) (lf 9328836632) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 9150621000632472748108) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755017) (lf 828744804740546580) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 12483387450) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 102266661453876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 9150612001129799385178) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 8781559990880253329434) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 15436177510) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 1116994970222854202) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 6051225685288554807304) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 891813892429758502) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 704536) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 1035953265466703936) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 6051198665889813790732) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260721) (lf 1071965575314260038) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 10469212171) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 9150666010240467468316) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 139652204838996) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962027) (lf 8191075026037589147668) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 6346382602072256233604) (lf 126453166161984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 9150485879449511854132) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 131956831289446) (lf 5436465227) (lf 5436465227)) (node (lf 135255098540210) (lf 8781442900588476366880) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7748434236364146507923) (lf 1117018061242564708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289668610479358230546) (lf 8634058113476532584506) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 52232775721031) (lf 8781388844198808289288) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 828759099868315690) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 1117024657037197336) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 9371900862525073948744) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 5903651734897633214476) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 972886377069330500) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 1035922481624170540) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368157466630) (lf 981879282807078956) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 119311039013001) (lf 14630469718) (lf 119311039013001) (lf 119311039013001)) (node (lf 110620845065368920025317422) (lf 7969714098252183502870) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 13691314252) (lf 647215) (lf 647215)) (node (lf 96768634470564) (lf 12080300084) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040714443) (lf 9372063007504822370404) (lf 16040714443) (lf 16040714443)) (node (lf 66528373178456) (lf 891800694129475616) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 117110136283283) (lf 1026906483658555416) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 9150666026733141884986) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 792708305771692040) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 8191327239711350259754) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 9150395794262824747036) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 8486529204579442917448) (lf 1597507) (lf 1597507)) (node (lf 1876194) (lf 8191075021639542636556) (lf 1876194) (lf 1876194)) (node (lf 3178841) (lf 999917871512141912) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205138888510980100) (lf 1053941277911760948) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 1116987273641639980) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385788735498) (lf 1144040757645852758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762366017742) (lf 7305631313796454940698) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5435957261) (lf 139646433148935) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 139650057355316) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 8190984947447971807240) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114783935) (lf 7010555471708161441828) (lf 17114783935) (lf 17114783935))) (node (node (lf 10134634630) (lf 131948912050200) (lf 10134634630) (lf 10134634630)) (node (lf 12013854871) (lf 1144030862041055296) (lf 12013854871) (lf 12013854871)) (node (lf 50033349713947) (lf 74773770567688) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227941) (lf 936853188446388286) (lf 3227941) (lf 3227941))) (node (node (lf 10805805200) (lf 8486457122796149047324) (lf 10805805200) (lf 10805805200)) (node (lf 46734412128261) (lf 8634031101774372962380) (lf 46734412128261) (lf 46734412128261)) (node (lf 127008828350631) (lf 8781442889593360089100) (lf 127008828350631) (lf 127008828350631)) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 1138712) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 9372062994310682837068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 828747003763834900) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000833945388945089052676) (lf 1080966174479351866) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218878664867) (lf 900818886352961588) (lf 96218878664867) (lf 96218878664867)) (node (lf 43985633099844) (lf 9371981937213971415130) (lf 43985633099844) (lf 43985633099844)) (node (lf 974931) (lf 8191093047033168429088) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 16107233392) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 9150485882748046737466) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 828747002958528520) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 14630469656) (lf 102814874558611) (lf 102814874558611)) (node (lf 32438948806682) (lf 1144040757645852736) (lf 32438948806682) (lf 32438948806682)) (node (lf 105785658223678075989245982) (lf 828743704692031500) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162431) (lf 972891881070067792) (lf 3162431) (lf 3162431)))) (node (node (node (lf 872488965) (lf 1053928084040663068) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 7822230229749414133804) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 9150611997831264501844) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857656139946) (lf 101165002424340) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7527046286980775231620) (lf 954873077803057159) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 112162266251316) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 136355146301546) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 972878685319921696) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 1144040758250029158) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 128655343566906) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 7305658325498614562824) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 891813892698193962) (lf 3244303) (lf 3244303))) (node (node (lf 17594132365324) (lf 94568469331996) (lf 17594132365324) (lf 17594132365324)) (node (lf 11732417495893935505438) (lf 1053952271081717832) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772475619) (lf 693631312992616460) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 118754235842628) (lf 3162443) (lf 3162443)))) (node (node (node (lf 738671712145571973) (lf 1144008872681259052) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15503515811) (lf 109962706092076) (lf 15503515811) (lf 15503515811)) (node (lf 972891882211819656) (lf 1144034160575987798) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735787) (lf 8781442895090918227990) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433745) (lf 1117004867103031372) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 1080962874132316212) (lf 96768634421388) (lf 96768634421388)) (node (lf 8781650092566125297862) (lf 9372063008604333998182) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130777) (lf 8781587015776552484896) (lf 16712130777) (lf 16712130777))) (node (node (lf 117110136283269) (lf 954857684640038936) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517749035156) (lf 109956934729792) (lf 99517749035156) (lf 99517749035156)) (node (lf 12691760790363645214744) (lf 891813890416492552) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162395) (lf 972878686393663536) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 981870486714056732) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 8634112164368642523208) (lf 13624729795) (lf 13624729795)) (node (lf 1876132) (lf 7305658327697637818380) (lf 1876132) (lf 1876132)) (lf 3342681))) (node (node (node (lf 13490004101) (lf 1116991672695062580) (lf 13490004101) (lf 13490004101)) (node (lf 101166882275492) (lf 125355869110316) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410282221763) (lf 1117024657037197398) (lf 120410282221763) (lf 120410282221763)) (node (lf 9372026984762097385646) (lf 828753601236353050) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288604689) (lf 14630469643) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 9371972909123995729972) (lf 11745452199) (lf 11745452199)) (node (lf 941365585509941392) (lf 828743704423596040) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140204310388959) (lf 999900283352629284) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143619768329) (lf 954873077803057176) (lf 18143619768329) (lf 18143619768329)) (node (lf 855785096216887446) (lf 136347495612480) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 50033282596890) (lf 7969885227341442498568) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227943) (lf 108863999754308) (lf 3227943) (lf 3227943))) (node (node (lf 1319056) (lf 9371900838335818137628) (lf 1319056) (lf 1319056)) (node (lf 97926681079912863791333380) (lf 1117004865827684428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 972878683977744396) (lf 135805189808295) (lf 135805189808295)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p35583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5e02e83569fef01bc7fb5007822a401a245c095091502fe04780be8177023c05d448d812a1232248c09509210aee04982ba8567024c15942b581260ad215bc093056d3fc60498ff08573024c15c441f80de107a041c069010502e604780b8816f023c05b40bd811e02f27f3c0911fcd06a604881a8834f02440d3442180de1082211c06f084540661ef9018a23f0c2485c47878f0e0a6288ec18b03e143368668072a237022408f81b1032d44662e2803aa22f445c0d981b11b4d445e6e981b51c611e4e1738792a19f0f3c0f9479381fe0f3c18c4765811607741ca8765032d1e263c987888e531ca43fd876f03e143060d781fa884b01bc2124765853a43043b247a58fca1e923c1d0cf0f051f263d387c8a10b13d4254475f8ffa1d7a832d065051e421288ac11d02f205ba889c3310d5142c6858829c9fe7024c7f951118d861bb2830c42709d5036606c868920c115de2bb86a884ab019412a47418e820362887c117099a03b2886c50f1fe9442e08b9109899e03b23a6c7f50e99441e34484e8a20b0f3c0f751038f661c92816c061205944061ee90e2a117422c06c50ff85d6419287ec11721f51f063ff87c0a1f7024c17b80ec891f025424750f9821203b239dc06101b21cec3fe872500ee001c83450f7865203b2848c0d9212205c2249c095092543d603682f901d943ce22084e6a1e307740448123214d43be01f80a0a1db03ec25f90dea05b0c748169064a1d712dc03083dd086a103a874c7cb09d11d163a280d8a1cf036439d87fd0e4a01da872c06102fe05c2871c62908ed438685587cea1bf10ec38cc0610e3143160bf90c4a1bb1cec06c5061a0c20c72834d06904a9436603090d8a1b703e403dc06100f543660218072a1af05fc07c82e520ed43560309088a1a70184022844700e942661e7831ca0ef018484c87e50f06094c00a800720ed4266030872d0eb64262845d08b04b11e8e3fa87a2a0f7036483d81f4a0fb006c06c907d0e291e3e3f2878ea1a304940bbc06b02ed1eb63fd87ac8f7b1e9c3de50cf8fca1d9a39ec73d01b141fe1ca80d920fe065a800c0d909d6400439d50cda15a07ba865d0ab0e690a5e1ca8296a1930bec1e650c781160a5a862c06101f207540f7816f21871d5c3b750c18fea1e3285fc7d50f4e1ce285ec29908d21e3c00d87e50e391d0e3a180d8a0570cc41a847878f0e40ac18c50bb8c1e1b623a4c7490ffe1c9a82dc331073529f682d8a7ca173134407650b789ba169a391c1050e4542d6198834ea1670a64858c0d920fa1e22857c7fd0f0d096e10585ed04b51dfe3fd877ea15b1dbc855c7fb0e5142a60bf81eea14f018c06c909102e9429608a81fea047015481147338ffe1cca831d0630635427e04580650416427c14c877d211f1ffc3c4508ba11e1dfa3dbc065213d1dee0e981b301b2027c39d87fd0e611c8e0478053016d1c7e3de80d90e461d12389c77b0f061c4c38f87250f76422a39fc73f01b11c6606c873b0e7e1c4c38c87250f6e422e8458076a1471fec3db50a18f061f943dd509f8416095284ec3dd0a7e104a84dc0ed005e05da84cc073000a05ba84bc7330f271ffc3c95095812a424e26580eca11b423406c47578ff61d5a848c757211f1fec39f508d8e82407c0b747998e3e1e62845c009081d29163288a448ea71ff43a9508980e6417e06c905f0e49421e3fa8764a10b40b418c5073a0e61dea841c1db02dd42063fe877a8ec31ffc3b047b38ffa1eca83fc76120fb1ffc39e507ba0be1daa0d5c091035541e606c873b0e261dac0f847598eb21fd43c0507782de01cc83ac75320e71ff439250718eda41be3ff8748a0cf024c8335017812a405a836c71f0f0541ae2d8862aa0d31e0c06c871f0e85419e18082b6835b02440d650658416094a0d6c12d0359418e06c90618f22417e3fe873aa0bb1aec376505b8b2a29da82cc6c10dd9415e27084a8a0ab02440d650538d761b62828c0ab0965413e35e86170dad41360c981b8a0971aec3775049861a0f42823c33906b541161e6904381d616a2820c215007540fe287857aa07b0eac1d68347056940ee35b9039806a00dc2e4503784360c0c15a503586020aca283c2ff056913f627e80e10a0d40ce2858522a063084c10883aea04b0eac1d7809304220c0415a435786ae04a40b04ffd87be3ff260ac09509a60f7c2494c11824a0582607cc0f1822183430c8c16982330743078c14981f304c6088613181d361e8128d87086635fa812d0251b1210dc6be502f863640b63bd902b8ffa1e42814c0e10b45405680a86e28f3f1ff43cf502781c207e2812c4490862360a20ec06f0839408e034810d010540863dc901f8fea1d6280ec33b06b1406e07280e90075085610982150d6d406603784d30839405e26a8492a02b1b1c2d2501389ba03b2808c12b0a35403e26785a2a01b1b24371500b821a07e23f0c7fd0fc140260928162a00f133c282500582260cb2801c4e70f6640063fe87ca9fff0bf433f4ffd812a134c2454ffb899e169a7fcc2430bbd3fde2668453083908e6126823900753fd623685789fe70c0c15b4ff1842e0aca7f7c46d0c5d3fb62cb858109861baa7f5c46d0afd3fa635f85550db53f9e09a81a89fcb144c28a803a9fc71b6c350834e8d270c543494fe18a1e15e27efcb7b0aa22d827eec315058d) (ReplayFast.packedGroup 6 0x69a935c11301d949a67c284411f3d499e26d8422a4cb0bdc16782110565498e30e861917c12f6630986170c1e2f62930c50d0af5497e2d885d2a4bb492c0768091075d496e24c84971b45496618a83d0a35746ac20652579b56060c6c85255822a041c6d452538aea11c2928c05d02cd425e0249096a49f130c31482ef01ee126404f8731215e1efc2398475001a00648e081950539493687084e8a277013c89d524b81260c04076524981f601ca923c5210abd1d2622285210e9201d2922c11d0246364a3a4c749029d490e09990548e2b1c54393509180c64242920c2050586431a91fc5c1247b1b4435b523b81c2037c382867c8f130b8c18c8789218d48e61718205057e0a6291bc4c70bca103a84bc499058a028484b831aa42f134c90b5235874a40d2252c09b094948ce316923187660a241d4522f821202ea916c341075148ae05a81d0a45316bc35452278b5e1742912c39106b5488e11d835882d3049c0d3416582d200840b252218c961bb290fd1ff0a5948761c68382a4371444296521989ba19fa90bc3df083d485605a82dea4271a942e9521185a6177a907c10b0175483635985dca4171444297520986760eba2c0c5950b01481e2888532a40b0ee41ce5203816a48060d181cea3ff1ac42eb51fd846600ea8fdc2a9075d47e62a68524a3ef192c31751f58b7218f28f9c4830b1547c60d1858ca3df0cbc1a851ed8d761b6a8f5c301079947a6292869f0db5479e34e85cea3cb056c29951e38b7a16ec01d51e18a22162a87bc32121ed477e35f86daa3bb0c5416451db829206f28ecc54d0db5475e1218358a3ab0aa431f51d38b7217628e8c6190dad473e15483a8a39b0cc41cf51cb84220ad28e4c08d0116471e2d88630a38b14342bf51c380ca1eec851906d0e7e004412a51c1811a130c3f651bf811e041c07651bd872a0f0a8ddc7330f6946e61ee843b236f103c88180768b0b13642c285a2a21304548844fdf80c614fc7ef902102e946d60db809c877f0b9c1e783bea367011407d844700ed46c62df863ca35f0b9c1e787430f4a0efa8d6c045085e103c8d5d10300e946a602980b8a34f0bf434b84d10cf5469609681a6a34716fc33e51a18d0a179432b42158d6e085401d85bb049d467e0f0816ea33b03dc025849d0141466e0d381ab026a162a88cc5c7223146662b985a2a32f133c2d45195806e04a40958425232717cc2fc86b6a3231b0c2878542a31f109422d518d87c60f8435b507f81160bb483f50b181160bb41ca90b0a31741cc12a5189899a107a8c3c33906b1461622a8082a30712ec3f65181807e110424e917f80ea45f6865809ea2f716e42eb51798cbe19028bbc697065945d603580eca2e7044c0ff51718b5e174a8b7c2ef0e7d45b61ca82ed0ebe42bc8b58015053945ae1ca81dd032d45a61e6916786820eba8b2c2fb2215458e33f867d0b7e190a8b0c3d90819457e33080eca23f01ac88f515d83e2027c399876ca29f13748a7437d86fa0dd435b515b89b210928acc2e50bce1a1c32b50138612404a8abc4d9084545562dc8642a2a71d2c39a515189b210728a7c705227945363af8198a297127404f5149899a10728a3c171203e1c6a8a2c4cd09fd450e2c885aaa2830cc41cc50c38a7207c48618170a05f0b942f38687205e095289fc53f02e943a63f690e8a27b0c2433f513b8a42053a1c3c2bd070d44e632185b90b8e093a89bc5e1084944d638285aaa2670e4c0cb5131842a093a897d0ab00ed1dde07d844b0eed44b61ec840ea257133421251298612449e26d80ec8df70c2437d83cca24b1f2c27351238e0a16a2890c035025e0d6c1275115861203b2887c72900e544060d787228f0f022c15f82050f0d43ce0ef87ec8eef1a2425e84e8845708ac3bb878aa1e3045427f50ef835e402a841c17f21050e1e0d780b686ff0dfc3578386a143428420750ed820e07fa832c06520c91e1e1718786a0d30194834508b80ca422a3bdc0f30ef5439604690eca05b0b94816471380ce1c4a3b2c2ed0ec90a5e0458296a1c703f487950dd897613aa84cc2e72131435e04690e2a13f0234880509d85e243c212dc06704b53f7e260909c8fff3f7c5c947fd83aa44523fdc06f221d1fe60ea90e48fef075486b47f5810e43ba3f7c2eb213d01de030807680e70184039407980c201e203ac06100e9065e044819684a7019412940a1810e028214cc08b053106660448198833b02240ce440f80ce103a04ec087013911ce0468472881b019c206441380ce104a208c0670821066e044819a84af019412b425980ca09620bac06302e905c6031817082e7018c0b9416f80c605ba238c08d08e111d60468474813f021c04f40a3810e028a14ec08b053911de04684768537022c14d47178ff61c5a3edc7fb0fb51dde3fd87768e971fec3a547ed8ffa4372388c7fd0e211f9e3fe87ee8f7f1ff43df47a78f4e1fe23f2c7a70fcd1f7e3d387de8fab1e9c3ea47b18f4e1ec23f1c7e50fed1f763f287ec8ef31f943bc43378fea0cda3d5c7f50fc51e763fa87dc8ee31fd43b847158ffe1c52390c7ff0f550cde3ce833680371c8400d471d8e3a006a38dc71b00351c5e38b801a8e2b1c5400d47118e22006a866c0f900c2433287fc06521fd420e09180632105446e0e9911aa06f024c81b45078126141a81ac0932069)) (q (ReplayFast.packedGroup 6 0x4db609a858920a94dae93d86b70c760aea9b4c051087e17341ff536789aa161c2d353658b8a120431e52498082492233ccb6f0a9a2e4a33bc67701d619e29b1c2a905ad4d86173810326bf1a2c800535d8112048c0ed907ca6b7153c2aa8c34a6b31af436c53578a9a23b297ec5ed25f94d560e180b8a6a714342914d57808e355a9a8c587035137160db81b11b894d3e38585a8a69b1ab435a8388a64b078c29f8170a60f078c0b7515d862a0f52765cecb0882111c7e251538a3a15a2887c1d501f2443a7bfc1b701e6027a6e8c047036a053a6c7c74b0ec5355e0db915c9a87126c04f4d3f808e03cc6e84d3d8d6214ca692d1ff0a65182621380e901ba18247bf93250a0a3494034806f1b0601b469f86951b0a179c037806d260d349621380e901ba1414037806d00d601a42628d431a7a342c6bb915303c614fc2f48d251b1e355c34b93078c0a244a6c7c5e905ca03fc8e18413002600649834d43884e03a406e850500da01a42168d430d2a01bc03680690c0a363c2f68912a64b3dfc9924d279a4a34a42148d26a64b01bc034934d264a35c29a6cd731aee10a46c453259afa10fc6c14d73886635ca7bfc427264a01bc7bf86e10add443e0bf910ea6970b140504ecb9d963ed29a4c7e50eb94d161018252a6671414998c70d0ae14c969989324a12303ec17287ed21221c940028072a66310e4037844ea64b109c992806f00d235fa997c437088635c2227d32f1f6e113c7dc532f888a4d2221cc42f087610e47df5323841641a2989c22506a91ede17587b69b1b360c2158d769aff35fc6ba842d1b194c460d193009d9b1b3c9884ecb889a3ee26c3cecb086a3b32304d331265e361c21a843b266618244894d87a632249c0348d871226185c9a28d8c9b0f4c64493842701d20374037806911da4c8c2a885a91b1a4c4c2828d86a667101c476532fa632249c0378069266623942ab932f1afe3edc9a4c4471f954cce99880e900de4d147e493330a594d1e3508350a68b4c64493855111d935ce2168d729b1f363c2168d78a68716dc2ec477b81121dea9a0c7c10ef94cfe17890768c13109c07480dd08723f4c7eb850501d24c4c2d446058c121aac302515381ba07fa7bfcf7f088e10bc7ca4f7f9efe10ec7c44e778d320a126e8c1b722a537066e08e77036a37426e0c1b70362370299ec56f1f954cee35386a10a854ce635d86eaa66f120c31e5331884e4cc299ac0b509654cce28885a2a6634c642b7532f884e4c642b353138d9a4c4a68ac3b9209533ee1ee847099db33b467e8ce7036633ea676d32f19da06d468a532f836e06c46755153813e454c0a751b78032001c8db532d808a01d4995c3ff26531c8439353278b5e173a987c6cb071a4c3a8d6c3d923594c9640d88ed0aa6231a991c06f00d601a46c58d130a7636028d1c60723461822990c6c10c9a1baa98fc7090b514c766b281811a114c6e0bc8d089fb73f6c0bf81851c2d3f6e715817b1c9d340668781791a013f360bf8ec09e67359c733817b1c8d3ca67e68f331e52179479a4fcd9fb63f342f38fce9fb717a42f68fdaa6331c241c780e700da01ac1bf86cb070a4c5e1a083cca62b068c0e54e1982fe061470c531380de01b43328608a62301b403583c706820e22906d20d06b14c3e036806b06720e12986c5b70c0d4c2e39587b9086a10340048074a61318e431d8600877f075c1df530785ca41a2389c71304a94c1635886b504394c0e15d930186820eaa97fc3d90856103297ec2f304a94bee273912fa25e1f3a97cc053020a020a97bc025005a00cc01c8fe50a614bd63d687c2a5e7406c20f52f189b6107a977c0e103fd4bb623986570fc61f1a975c57503394ba60ed812302e94b9e08381c3016d4b961f386b6a5c7161c7fe52e180ba177296fc4d70c6a0f9c24652dd82ee0e224b4c96925ba255c0a389f4a5bb05040a4898c92d325a44e781431591426e035909aa5b7026c0df52d98c32414a895c45d2256118296bc5650a594b563528352a5a716c42e752d18d3e1492967c3f10c3a173a966c6192597174434e86d8a5931aec36b52c7890612c2962c5b70bad4b0e32485b50c554b0605a82daa57f34ec78a842f1e2d0926047809304920b728c5d18b00ed4af60a192a0a5770b146f252b989ca1a3295bc0950122163a95ac3dd20f94ace18682cca563186436c52af8d621762956c6470dd94aae12185d89c3f38ac70f81b31b3d4aa60a38350a54f3fa447852a5847e0b6277bc08f0122073a234c22521691196232846920f937ce16182bf1be537666ec82c11ded4a8e2d885d09c530a3c70ec0931c3a4a8c0d981b51c514a8e70e808f0126366c0d88dcaa52702540489292906320c4951880b02922052951c143028221a2418c8071056051c41852a18a16153c292529f839e4a7609c8350a53716c4147929988da18c294bc08f0122073294ac21f21694a4e2888590a5230a3c1cf4e1d811e024c0488db91ce206dc70e51b9897e46e2947c095012645e2946c23b05b94a2e04780911ce636ec0db8e1ea513141425752878c963a4a942c03f00ea432c3fa52838a1a1492940c1b51ba949fe83a816ea4fb194482c4399851e0e6293dc21904361ada93cc34724ef1adc10d83aea4eb045c281527380ca080c3885271811a13043f6526f82120b4405d526d874a) (q (ReplayFast.packedGroup 6 0xe7c9eb9416a837063c1d554198b6e503aa0bc7090512118c9f78c311982322428694158af2504e2ca8c64a82316bc30685cea81b5034625540f8d921802a06c64d188528c6518814918952f86325865117c1502e3258651196d5026325865118894f4e9e9940789ae13c4a02c3270d352abe8e38aaea8071654631487f994a143443f53d3873e124c1f385d7073e1c34144846327a650148e39403185950166188a1b127f322465f893f18c9500e6428a171962318449fc50d127d4fd608190e8a4d349a46b25203a38a32125f3d1c715d90e7e5f3839e968b471c3178b490c922d125f3c09508fe02d45f39203039e163428c93f505be084402e93f8a7eb0bdc15d802302cd480e5f3847b08fe068405a920327ea0b7a901c09524054fd69f2832521f54f9601580e70575480e108823d27f12f9e05a847b08fe02540d182a5240607342c6812b0d6a0eac5f3801d02cd2f9e01d93c310c7017416f439f873e2f9c4314c49a3ee18bc566c649189121ae5668ad323ee2b3a431c58d0d621464431847f051202542318c3127ca21aa5f3c39f27ea2f9aa00d40123ee18cc6645401a38e335466686490c5d4ffe1dc8b4aa7fb4b2436b8ae38d7e2b8a9fac8630b1a1464358847f0512025423193f527ca4fa29fac46308fe163435888630a320a2404a93e527a52f9e1cf858d10c62bc49fa8be7171d4f969f291d127f12f9e14493fc90ff28d40a4887e97bf2f7c5f353fda6ae4fee59f83b919814fe615d93f781ce00ea9facaf10a121c249f9cc65143624fc65f5357a2822cfa8e8c2110bb1219e58391d115f5218e2c685190d6a1ac435683ab10ce218a766c54d23bd24fe0a491f890ff31f48fc8ce290cf0a94150847b0512219c1e3888510ce0f1c23d847f012a118c43f93ef27ca00ec036806f0c16247c8fb86310b6a24fa43fc919007602cc9f980ec90ef13dc259486ba38e30b2433c47b1d9a4974304806f00d24f6446348638b1a0a9428c86b10512218c23f8867012a118c43b886a90cf1c2404a846310ce21ae01d93e527a5219e43f886710d61afc9ab48638b1a0a9428c86b105122bc423f8463238e218c57693e584961772431c095007601a4037886327b313d422d53cf8d4a0d42936c6a30a453b3605693f4921f193482c439f831e0a24231926d121e0e7c76693cf239a18c49f28b26873f118c1448a9715e218c4352839e9d9b473459f490f88f611fc144809508c6243c9ec89191d9a24bc9fb91f7123d4fde30488c727cf13d425953d9a7b212ca487c47b0512025423193e727da243c9e693f527de4fce6188a1b02924fca9fac4f909654fce9b593f1843e0d529f7d1c7195e47dc65953ed85124fae23193d2a7cf0a2404a84630e161c2448793cd27a64f9c9f4d1c70c6230b450b93e58d4a4f929f3ccad197e32f4966821f26d5243e48c91c7121d4f960a48350a7c7051c0a48954a7c3175c2d68630a7bf05241aa53dda3ee4b0c58246338ca216d431953db87720f4a431c60910c54f6615281a5279a00ec08b824b05bd4f5e11f85dea7ab08fc2ec48c18c12230210bc21705fe0aea9e8c021034d4dae19282dea4db16240c7847b05120254231809705a602b49368835279a46949e885dd0d661aac9b582ff07114f469e993d123b64f3a9e9caed238e2bc29e8d1cd164d4f3e8e689daa79b0a84076483590de20d48ed88e4a4db0c04936802901d94f2e56491c715994f2629293c78d4e0d429e2d1ed14692216181867c90f718c435285b1073e2a6243bc87710f647dc442535790fe4d5c36d538196222c348fb8b08a5f703f497d52ed89864bb2861c1d9218541fe0ee907ea16307748585121824a44820a8c04f02a14c2e30793589aaf03cc6ab4df381fa4c2a6eccdf31bb1447607c911c9fbf078c7ef51bd85da46f28d0c4c72341465626d9194a05b03ec816537b89c24e029a5c08f26f5374608f8dd09ae701249a5444f887635ca21cc439089d4bae0ef92eaa4c7183c931514b81ee452a9e1c2fb24d546d602391b48b03143c2c0518181ee460214bc2ed052d437608090dca13303fc84c50d78986435a84fc4bf213d096e177825aa6df12dc9b74f7f808e3dfa9e0c12d02ed4efe30692268ffb018c3fe47f581e21fd29dec33b075140de31b90369fe30bfc7f853a3a74602e29ddd3a1276202ea9dcc05b049d4ede903848ea76b123c246803907ca47c415c53b384f61a6a9d8c023004a4ebe15a80eb09194eb62f68712a7571a8c2bf53a98346163a9d3c1a3274b163435a83aea747009402c920709214e8606f80e1056a00e4246539f8c8e18ba9cec4dd060603b29cdc5b50c614e6611282caa72f068c9b9539586820e029c9c14725414e4636186ea82a314840a851b7a36e095a9c7c6b30c0d4e3619d83aaa717042c05e5389857e1e4a940c4d7060618e433d4713a36e1c4a89ac4dd226939ee18f824e9b8b0fd492f48179b8a4a0473d4815904e20542a68816a70f1b1435f86c319bd4e162ca910ca707186c30a861f19954e0621a8ecaa6ff2f7c5f2864917d12f7e326864b17bd4df61d782cf20492f8e62383f5182d2f66306861b0c322f8a5ebcbdb17b22f5a9bdc069020a404a9bcc45725f14dde10182f104a546a608291a8a6eb29fc1fa8a68a6e714442c653718b8600ea9b7c3db092e11c2283c2170a0d) (ReplayFast.packedGroup 6 0xecc9ab8be722822d129abd35715e1511600e9443189214b4289849309e250baa21c01d053e2ca4a1882a5016a50f499a84cb09260f9c04a8fe505425104a2194150add510e96b86df0a0a1adc08a83a703995106386943f89ea15baa1ec095286948460aa803a853f007414f82a5012a2ca4a188fe510d600dc24984cb242212caa1dc5950af150de31885b119614f9636185950ddd0a7e9f2829f054a025400e8b2928623f94a1b870f10d60d24a1cc3c7075550dea1b93e5054a025400e8b2928623f941508c150e121b7ca11886b06921adc5a49038a86f0a9404a801d165250c4a1acfe50a5950ce365838f0dc54f961528095003a2ca4a188fe527c950c601280b32703124c26584b290cf4e0458586bb10cd50be25982d10d3550b626b9404a85715744d153e5803a14b438693e50add509e01280b3092613c425953e589ea12cc16880b310d600dc24993d189ae1a6a14fc2a5003a2ca404a829f1fca4f4299cc59526714f4600e829f27f52ace6568cbf261632d214fc0210351007604a851108fe11ec2c6801d27ca4f4405a81a123ca0a7c9fc4aaf955e2acaa12c5490a590a7e108829f05be03b408b9334a7a314442c6801d27a24fee43581270a65218e2a88c64803b11ec23f8095034606944318511003a21aa595c609119d229630488a4919b1824466486b82c214ca431c1a5054a14449e6803b015a12cc299811710c50e7e1cf886b016a2cac9819055039e49440b382df00460bdc15d5303806a00dc15d929f81d6124a648cb3f171e4fec8a04c5b967e32b465a8cc1066216bc36086a8969f063c8e64b098e1232fa57ecafd16112cde3288c90965721ac1cf8c5b144e4c0c59b80b50512118c5a78b2b0c621a94622818f253d505e353857ea82b13dc0764b29805a2ca2981cb4f19124c0c61853f387661bba9e9c1e707a54c0e2868463282a33025a7cb4f127d316e1cf886b0512118c513870b18b6474498193d3185a4f7614491c6a7a71aec23191c70db64eae2a68c60a607118c8fcd1c71965474623191c7194f1c346584ca3a38e335a62dc70b18b630c2638c18f2389316e6158c3d99821aec51c86da98571c3465f4c298d4e0d3a5aac32705bd2bf68e38afc969f02d426b928109261b3401b802507ca0f9c5a683a70d6d2d360b381ce969309943024b47806e00940b34b37944e4fb259ac5570db52ca60748492944f4cd4507c4cb1535281e1f38492927f0f1c5a3487b83fe0732435c39f10d60a24231887b141e281c5948a2715ba471c49f942523ee31140c98b4c944f2ca46248217182a0a242318add238e24fc622862f0c6219242d68b07168a288e0c98a22927f30f4513893f16912ca6144846316522b745954b318a16316a595d1c7192a47dc64c4b299892085c60a828908c62b7451ad1c7192a18bc31886490b5a2c1c6484a0790d621ec2318b29166a2cac4fc8a350a1a281c2bc4b2b966a0a242318b4f16aa2cac28685790b2a2cc259ac709166a27e42868b36968f1b3c3834b37a7e627e259ac70905122d3c5958b530a1a0524292854d16612ca61cf886b166e21ea507c28908c62b745a391c7141e2cd45948b4f13e92cd656e870b168e118c14491c7141e312410b8c15166a28ac319860514452cd62318289238e24fc59d4a0f9852283c6388b34968f0a2459b8b47165627e45a7c19323992d1e56e870b166e312410b8c150e1a2d1c5128a33146a414c307860514592d1e231893f182a2d545a98b4720a6183c3028b4e966f2cdc5098c2b18e305248154c4989ae0c0c43f4c45a75618c243dc39f10d62b7443d4b078d9a182a56eca31057603ac54dc49315330f9c2eb4a318436474243dc28908c64f2c51891c710f62a645738193139d28c654d8ae913a624fe0c991c490ff0aec01c849290d74f4c1cf9417160e24fc144846310d621fc5188add258a312256ecc4f19024b146214a31989a47dc62a487f8512118c6258c530c664b14622486b90d64f4c1cf9417160e24fc144846315ba28c49f0887f258a1aec63886da940f16545034c718a9a31c4640c61320a531ce2ab8bce947315346324a3188c628c451c92c50d761b6c2a6863318e528e66538a390a1a05248fc8c8095bb0a84152828908c62b7465191f70c6228ec2d686a50292509a651cce319464c0c9628cd8a607193436091c5031e4c0c587c3b30dd92b762318ce119ca18cc9628cda90d70e7c9e99417160e24fc144846310d6118c14493d3282e0e7c583893f27022b7458792c527b92c3e58786bb0db6153456f4add88c60a2449f938116162b748f651d9870631e609681a8927f24fc60a828908c64764619862f0c62191c32485ad18f230ba8ecc93f182a0a2423191d9143a18bc31886470c9216b463c8a18a3b3118c144893f23b250a60a486310b5a1a94a13c35327d7087c2ed539f822a14128ecc93f182a0a2423193eb23b22b3c31786310c8e19242d68c79159547669cf86b923b22b5a9cfd39f078e1c1a9f5c6310c5e16b42da8647160631e63668600927f30c450d893f15e12c1ea0b93d327d528c65838c4b194228c4670850d23f231e2a12d1c723ee28aaa11c4d70cf950862a68a06a83f14342bc859518f52b762a68adca7d70a2423193eb27d230c450d8149197e32b465e8619283b4d1c36c539f8512118c9cf5417a7a6)))) (q (q (ReplayFast.packedGroup 6 0x8948358647140a026c25089cf059928163868bf893df1c3461f49ed8e1a29c24e9c70d15a126fe4df89d30d7608ac4f689ef0136128c25084e1140a089483582cd0c8e2702502c6db0db215242218459176127be5f989d917e927b61158a6b14da276683586471691274e5fd8a731882026c112906b09420b3432389cf89c22706186869a937f28fc55d8ad31592026c2d8906b0c8e194456584a1259e138455489bb8d361814138845a813318bc9d393ef005a02644dd89bf13de27044e78a251532123426584d718721c345168a330d7a1c3451994210db5273e11283f5139e1c3451949cf8ba61a8ca108522937f18bc9d3809927de26fc54c848d0996135c61c8463144208ac50c49bf805a18bc9d380991376118c4df89c908c6273c473870d1451273e38689f093931c344e149bfa74e26fc4e488e7140a28aa4e4c9ed044a4c4c515852124bd26fe9d389be93774fbc23189d91376274c4e48a99091a132c26b8c39045627424e4c46313a627244e788e787ea471c25182c31b890266317802d0132239c54193a5180e063c04d91da948f0f9497248e788c6291c57c88e6813318bc9f7802d01322db454c8a8109193016548822b15152a0626584d718722a04602809b23b6063c9d24c0588c630341158c0498734d0c30282690d352a062318a87045605241aa8a81043e4d0a5b6c0990c5e00b45b64be78e1a2a125b6cb6d274a063c8ed809b02920d541128c0296db29940a4835126ea50b204cc02d16da02625bbc70d15e92db65218af988c62afc04d84a109c2175c2ef92df043e4acc34d422b8b6a1944315409988c62f9c1c98aed157e0fd483582ef0946371404d8099040a08ac920487b96da4ec49dd8b768c5f00b45b6887b15f218bc618828908c6471c9dd809513ea2dc49da81a3039a03ac0f383d3076640f25bbc1a3169918be57c802d16da21ec1448c3916ee141c14493ef08c618ba61cc463005a0a245b6887b15f24f2a5bbca6f17ee47e461d462fa38e4e6c3178c390c8e181257ec6d127292be60168b6d10f64eec283828927de118c3868afd15f22ddc5198c19199e068c0e783f50b1a04e4284852696ef471c318862f145216b42da86470346459c6654af995fa00b45b6887b2776141c1448af92096068c0e78b77027247a2825d04b14552be69f7846315f2274c0d181cf0b1a2ddc09c85090a492be63178631238e191c2d689cf15f2068c8b3c60b0d5a163257ec02d22ce1c345b6887b05124fbc2318afd23a22a3460c91f9199d474614491d095fb2bf447391c70c5e18c457c86470b5a503a8fcc2250597026c1655167805a2db443d93ed029247a4825c28916ef118c8fc4b6d806a00dc9d748e7948e2bec56183f511c7026c251487ba7622a642468a31203519e602d80b8805b1c3438594071862459c43d940713e6459ca03802d158e30d44718b770d761b6c33c8b6c91c721ec341846319220d0415e83a907660f441e98c3711c6239c9f48c2d209607a40f682e320d613248315451864e0b5aa03c70b280d513e18682d6a89b28e48f4544b84ca181aa03c02d1922501aa24c21f0bbd32461938c90a80f00b48b3887b08c6501c6568a1b180e2bc4a18c3f502924f1aa16c6a70a4d501ea168cb1280e302aa16d42d139a50be5598a2aa85b50b40a4835506a2087c19782dd075e025c0c791daa85b2bb455f940787ea128ca03925e94571b6c34f86bb0dba3f8c29185cd1455501e10f809705b95006193821f05ad00b6385802d0e1a500414492c51862118c9cd8c2ea803500465f8c3d280300b414484630c6216b49ea53f98a3206942c64a058a9a2812016c70b00592be657d939b15f14f1e9e38526805b0a24231802d185a471c61853cd8e1a3132016c70d005a0a248b3887b08c64f348e393c523f228cc60c8c7b02920fd42858526a78b471c9e2814923d230641fa8528a78b4f1451953cd805a459c43d846305124f348fc8cb0a79b285c658814923d100b6386802c9aeb142c557c3f50a45159e1a0923e805b118c8b3828927962bf49f7809527f2132c246802d279a044427d8567155e155ca00861d08722b041f78d74a8032bf48fc940125922c2aa00d1c725922bfa9fcc46305125014323862f15e14fbe1ef84d309194d5e265942ca3f3153463291c718c121ee0d1858d274a14641f282a5091a038480d80af10f5459e1cf93a71069324611f82d6968b06a48b34add875a063c2be4ab38a9a280a41ac39f22ce20d40d48037280e124a511c609118d20d61cf93a5031e288c559809710692ace19382da946b129c34c82da944702541cf847b274a069423f90f705ae0b6c059822f0075251e8fc894690ff0f9409a901b0925219e265852d0a261444249401d873e0074a218add073e0074a21887f2606415443380b510f5219e1cf8c9118b64d5c00e944328624c0c9fc8c49042e3054144846310ce2c1c5598a35168a471c3188c450b6a288a62dd42f0ade4d5a433c8670c0a471ca0048678a92219c43585090d5a182c62d4c91873e510c14484630e121c349f78c90a88f132c2824c9185121c24648487f81be038443f53f9812a086c1f393f8a88b07ac4d1542f803a510c62484f5285d4d5ea2294430512118c9ab93ef192332445785357a88a0074a218c49042e305414484630a5a1ab435887070c16) (ReplayFast.packedGroup 6 0x14341a68cb10b6241ac8e382890af24714373818f066e1aa21a6c50d0d762bac2d88851069a47b2575d3ab23d9147e60a84630a3e32c483586470ca22d2464e451f8d7632142d8885123da147c1a6c6a90a420d3492f47dd95ca2bd428686bb15da16c431886a905120cbc3ee476788c62bdc647876715d2328a3b3c50d0d060e4c659906b238e2144177813f0af2471426481df032e1d9c3f1930b0cb12ba614483410fb92b9e8b4903c95870cbc1d4439f805a0e7c9ab848e873f20d41cf84a2948b153463548cf828e47a2251c3272581064601681910946233c54c84910e1a2bc465f8149035e47a42a48a4518e5233e0c884a315e205246568883a6262a0a251c1af005a20d424883e70bae06446158463005a06440d78835091e132c44184a3092200dc5a28289182a1b4c65693c513da31ca251cae915862bec28683f50a4e47140da84a2910732946688b0b183614340a483f50a4d0646467802d182a118c44181911532124c27884d70e1a30e456cccc7045632e20c8c883035e233c41a8191005a118c0a4870d1962471c1448a85044a0d4c19783af031e47146464ad3844a4a8a441c191029200b4231885115a6135c2498a9911052b4e0168c150322052446781af106a21442318ad31532124c2788c3915b229b42a48557045629145e64ad9835e50a41448b4506920ebc0c791c5191d2b4e2318882958306a41d748838682220c14483af031e480a467c02d092200dc0c881af168a0a2446749ef8dd20f42467c4632852220e0d793e8832306445bb47dd98e20eba19bc32f075d06460d7802d182a0e4c23187dd119e20d48e3906b0c8e064419b86af0d66180219bc289075e063c8e28ae4832341ac4f78843238e0a3404585b115d6220c582850d238a1af430786a903224a8c9698337044e0fb438d48cf835e118c2488037238e0a245a247dd805a305423187dd15da2a6424984f109ae30e457b884384562bba3eec49115322b9c57f8ac10a1a3fd42ca8ad88ca71f743dd402d8e1600b204cc5510db500b60168653108602649fc847b012a27cc0d193a70b1a1ad41d58301056a008c01588cf01d92b26323869a9087210c3298c37159230c24dfc3d5137e0b32564c463157708ac550c5d70b6e30ba529c34f0d4a0cbc318862b0512191c519c3a90d36279e1d9904890871c3442149bf836e0d52421c463005a02643298c37137e279c5298b7508c630c46168225254618745ae84f516e20894835864710861a6a4f3c463005a02643298c37154226fe5638c31137e29a42a481af13ce30fc11292a324be110c5228bb493cf1aec36c89e713ff30b430e8bae93cf13d44f383d5061a1a6c323906b1859279e0f5898a937f47b461a46538e1a00b404c8653151a02549fc89bf13fe288451991ed0aae279a519c463146608ac9628a2e951b068c2c686b10d6a40942ee49bf937e2a062eb85df034629ce359902494970d04502c6d1070927fe52589ff0e1a2e4a4ffca73005a292c329846313fe1c342318cbf0456281465c49ff99822a1c1a089fe94e7292c5bb4a6d8a4a1a9ca2483529497292c0a48095005a02649fc8653035e26fc8f48a6b8a9a155c5dc4a4b812a00b404c93f90ca606bc4df847f15ee21bc55685572592185c5779343048a47f24dfc4f50966175c39186b327b201bc4df4a4589ea12cc3918460947f1acc2eb4a0586822812516c5b7144b1b44a254a058b6e4d0c36890251393162435b49bf8966175c2ef86b10d56016c10a4653937e194c615484389660c3404b82cc8ca726fc3298099005a118c6538a2d140a2724112884293d3051c4a8484388f60254231870d1086471c83582890c8e497c1f9834113d20ea427a83c50d3643e42594a058e1a275a4dfc653013211ec01689bf27f2281450d49bf937e194c04c802d08f6118c512942f145b4f749d34a25a7f2285c502c1a3274e163435a83ab06020ad4011802b119e492a4dfcaf10ca6118c57685b10c620a249d389cc919f02ac5a64653813200b44df8653119e28145128a2b844a4f7a512c70d151928163868cce919f0524a264653805a02644df865308f602542318ca7238e0a241a0870d274a2f9c1d4818f044a0f148ed925f012e0fcc25984f509f2233c07649ff82920d541a886a50c620a2416182bf23b60f440c783b3076121461aa83510d4e1a8429385cd0db1194e231802d013226fc0a48683068227fc8e3906b01160a2417793a507524c4c0c783b323b606e40798a5902924c4c0f48a8710a20f44329906293ff05249d591e8937f26fc57849f583d6259a4f7ca451495276657b865115dd26fe9fc847b08fe02542318aed238e41ac14493a50b120d0414483a9078a2bdc437865124ba2bbc27c86d10d6e170c01d80a70965026638580988c5f08948b840998c5e4e9c04c89bf13fe27e49f78463045627dc4ec89f51532123426584d71871276623189f9045627dc9f789d8937f02649f7802d08c626fc5378c4f17ee026c4f78a99091a132c26b8c390e1a310c62686bd09461b6c4f6905308862eca4f7c02d013226fc5378bf70136313c9f784631876128c25083f109c22ecc9e689ed8d761b6c2a48458937f02649f78463137e2a6424684cb09ae30e461b89d3845630ba4dfc099005a26fa4e7c05b017d26fe23193ef137e274c23189ed13de)) (q (ReplayFast.packedGroup 6 0x165463444a3803a18cc4568cb0803b1c2c00e8633094612440128039165200b4a1e85491581128e3858633173e00d442182a509462d12421c633173e00e424984f1005a00745718bfb08c62bdc01c849309ae30542598b9b04ce210a601c50707512e6e1a384630a6607145cd4bfb96ba2bb2133c6b10d5a099a5cfc02d0c662ca45cf942717f602d4a1e944109652fee01680950c662ca45cf94271fca510c5fac53306822fce5a28127075d2e7e016863315c62d86594809506822ba457e8b611fca2dc605884b296c312cc0e2853295fb0ebc1d5830105692ba6a20886695c7118c016801d0c6622b457691c705120a7c5744ac18db61aec571401d8c66007422f4a5989220f945fb445f89220f945fb802c803b1c2c00e802d0c66117c2318c1514b1117e231906b238e191c1448bf70d6a144c1d48493076613c422f4a598b622e5435d822b171a29645b88b6094b313d422d862b0c8e1814138869a853f1ad428a8ac0803b1c2c016801d053e2e2a519ca5907590a7e962829f0a3f1aec5f9429f973e1af45f9401d8c660a7c016801d0a3e510c251451f8c6600b45fa8a3308c6321428f8bf694671aec507860b1532124c57e84d70d6a28ca5faccb3138b4b144e28bf3a3fe2bf251acfe515f9007650b88ad003a3242305ca99253e2702133c2670c150a7e3198463035e0a7c2d88a35092200dc56e4b9ba7ba0eba56ecb4514b30a243184a35805a0a7c319870b0b62118c318906b0512191c52c8a35280929660d78c1517ea2b7452c8ad30c3a2e6c5b04add8d76118c83586470b6218c414481af182a47b42a4886717e6117c1d986e915b92fde29685330a9204e45b64bf588c62e545438b0b044a15244338a5297e71b6430e8b9b178d2e0639184b2853f18cc60a829f091e124438581af006e2d142658bf30512118c9f0429f835e30540168b810e160a7c51a8c9117e732cc35d90530db6152421b8459179510de2248443086e3ed228fc5090a3d2f9e35983a897031c2c5c04b9b89ea2e5e259872308b52e060d78c15115a32cc5c084f513d92e0635d8bcb28561b6a456ca0f153212cc24980eb01c2270405b802116890d4e456835296e3187436c4afb97022e72319cafb16e218ca5c0c22b17492dc623192c50e162b625aec5bd0466176257dc63316ba00b42888533027214b42a48afb16db4d1c36d4afb805a4b14288852d0a924e5c2c68afb15de413c5564b5d805a18cc9f785111532123438584cb09ae30e4a128b4da3da1b6c4e2c6bd197508de2de82370bb118ce0168633138a2bd45a68a85044a144457f4b4d938a32c257fc8ad06a92be6368826507112716319802d15f22bfc5a6802d272e271212fc25f0b8608725a6c511272e163457d851108c62d34385942523da3f8c36e82250c3a298a5a6c5110b1a063c5ae81390a5e15243858b4c96bb06f41aa835114fe1a941618630969b47b46594aff805a4e5c3198af915fe271650b89c50a92486a4e2d1ed1fc6089438589c495ff18cc57f8af892f725ec7f48b8095ff00b457f921b0a921c2c585d1ed1fc608945434aff8a2216340c78c0313b229fa57ccaf900592bee9fd84f50a6601642594af98e161444574cae915ed276604d81bd115b04e4299463393b218cc23d802d18b628d404a8463124e22b465849d98c6600b462d89d895d70d041e283a893b311ec2888a350e162764574d42523d9276604a8463125e32cc456d0f7159241aa319c02d0e164fe49cb88ad0a22118c1a0863305122b641a085110da2159c35b848d0b860384575901a8c67328c8e386330c62332c2d6923c915b2764456802c916704e48f748ad88c64e5c38593ef15f62bfc1a093f90a22025445988ad20d6471c328828915f22e32459c3410a22025423188b304562e5c36885670d6e12342d685c301c218c401d93a305122ba257fcb9b20d6471c323828928024a8c3078b49173d2bee385939715f61aec2888afda84a1b6a57dc34108c632cc8e3828907520ecc1e8830d05ae0b6c10f93a306aa038409c93b693b30d04016870b27f24e5c288809508c621bc576906b238e27641448af98da2159c35b848d0b86038401d8aeba7462ba616e8a278a22064602e8532805b0644618870d005927fe1a089d38d961ada4e0ca31056900b6385802c88bf27041e8402d805a4b1422f819108c6274a22fc191186d00b60c8802d15d2289c22f8c3491070d041d8445f88be13d461b89ff20a5117e2318c15110641ac3238c3723da414c2a489ff0d361814138845e95d306446164a2789220f946168c350ace220e9858c2e83231c2c0c848518a1a142c62e439f8fc61eea0c8c70d032200b41cf8c1510a22a64248849309e2118c6608c89283e1aec36d854908b231ca428ccad19822bc465f8a830d76220c11286db0a421b9e909834e83231c3401681910dce305454c849309ae12442788c3910a2118c513850d0456500c2bc4ae7831e0a241d74a278456321a428ca990926305426b849109e230e4075809508c621446548cdf0b6a18c414491c5031e2b9a428cc1510a215242ab845917a9214623188510db61a74574863090a3327c41ac6bd0db51f7613b869a8ecf194436086ea8dcf064401686e715321242373c835005a289a28fc579069b1654630433784ca2bf20c8c191005a118c3b387dd0a3e) (q (ReplayFast.packedGroup 6 0x2bf451883ae994f16547fa4ca58b6a19243164ca38aca487a64fd3fd18e7259c2aa8ad698e32b9455f8feb15e12ac656f8fe912d9187e30f8ab08a3f147c2eb85df0d621acc2de85bb0a6640940aa815b02ba0244437803a98b70eac1d680931875312e04880930759310e06d81ff252d310661d803b033e2bf261cc885033e30e22aecc410aaa15745dc4c41930215444cb4c3982ee30e261dc347069200ea615c1cb21da073a5cfd38109612ba608585048a3f147c61d8b9f0a66056c5744bf785ee0ad25cfcc2b0a3e2e7c5fd4ae997ee147c384892b124e2ba25fbc51f17ee30ee2889293272e068c29985a10b2204e40aa815b0dea123401c91ef15f91bd60d1847f0dea1bf493c93f7207930161f4803a97ef30145fb4c3986820f1c3678c03071130166028c2b8a3e1ad437e83a91382306e07585a2980b2e7c5fb4bfb868224fc1e386cf17eb0ea481b86b6973f2dcc28f4b9b829e41c40f84b738d6a24fc1e383a906061ad44e083a88a3f147c5b0c511272e068c584c59115f713542d44ac1868e16f435b4aa18b6a19449199058946b1b4413285b70c05286ea0d857a941f152429a49c58a121a9c50749bf88da08aa04cc6bf0131147e28f8cc1191e26fc4e28cc718d6143c3868cc515423034236857f2586063c65d85b70bb7176c10f9025065e0d3a28fca1b1582147c645864b146a323462b86c3161e22ca51ac51f19161aec47e890120a6184c64385b70bb609141198a3495d3175c35885bd0b7648442994ac19436147c4df8aa11582192c56e8bfd15c716549c84add8c9611b47f784a10c560a241d986a3075a2b660c78fea9583302423689ed18cd2a862588a73038a3492539c5d714a729cc2ef4a3988da47dc14483a90766128250dcc89143632fc515cc650d86165451586ee943747b45fb85490d6214d42ed813927e1147e50d870d0a3e323250dc9bf1436294c3868a3908da147c6054a398e1a28e4537d2c515b129b6303860309b6107250dc34b095212c427a808f1446286a529c70d147232fa50dca3f143528e68ff8bf6943712c405885d70bbe1ac43559025033e08524dfc9bf0b4f13542d349bf869626fa133c267137e0a7c2318a1a94570ecc4594a1b98664b0c55049bf853e26fc1334a0fa53a14ca4fcc18f0afd26fe2319397137e30543878463258622cc1d983c50942508ca0c8cba93db143ca1d49bf991633141158cb70b6e0d0436886b718ce1424a1d48b38d960d042e1c3a90756141c0cf92dc8acf192c88844a18c9618ac34e86ec84cf159c14f84a104ce170c5418a1b145632b22e1cc4b14de27e461d822516e60c544df456789420a7c2b385c2910b0d04a1c487b86820f1c1d44567997a159c54145c3853e12841338cad141e32fc43d85c307ca0f9c4ff487b9506089423189ed197a21ec9df8cb490f71b240d193a708f6163428388850d62180a2e1c49110f64e9a250c2670b8622cc25049d98c8e1a3a459cc3114360524a268b088c670c5434844a194a60a7c2e18267012a118c6188cbd1506330450d81490c664fbc603809b094213842728bcf08b21524292850b18c918ce9fc8633197e4b1465a864d171e2a0c48c83150d2213841a086cb0966175c2ef805b0d620852319c149147229b22e1c267053e2a342318c31191232f45418b8f062a47140c78b8f07aa0f440f383b3039622cc1d5456793b22c22133c2670b8618cc9cb85110b1a063c5418cbf195a159c112851125ae11ec9cb8a1b0b1a0a7c29993fb144e01644d38cbd0966141408b8115171e0c540f58e9884cf18cc9cb851104ce163252cc2c506a9099e2888266941f32f465692d91981170e2e186338c66283a529c46313db32244f68c64941f118c6448cbf18ca1c244f6c50f28763302319c29f197a18cc54189d9995a089496649bb8d7e1b62319c29f0c65218e02c80b68c67296450784b30c6617743588bf68c67025c65e8a83171e0c5422fc21f05990a7e14f801d15e10a7e00e8c2b053e18cc22f429f8e160074016863319821c3465f88630e1a1aeca12829e90c71c34289849309e232fc60a91ed10c627b45e746338e1a0074578801d005a32fc2e1c51117ed159e6038a1b13b22a0a251c56f0a590d4e340869a853f1b6c65f401d8e1a0072133c5df144e4fea00ec70b003a2bd4319801d04ce12441f383e5004a00e424784d709962ca460a802d08c60a7c251943d0a66175c2b3828906a6471c31885b51995159e19380eb05b6159c0e291688acf0b6c0e283ac894718cc1338491006e00742318b45051250dc3198267092200dc1f383e5005a118c2ee821f0a6604e496a8adc853f18cc133801d09220f9454c848f0996118c14f8cb086a726ec2b7429f8ace2bec602822514a5099e00e8af50e160a7c1339335005a50fc4334267853e00b400e8633165202541a98513092613c45b88fe50b86144c24984d70d6a142460a846304ce128c305cae7238d170e35a8509003a170c9628cb08b8718cc00e84631582182c1d7818f094715fc571435388c60d045b08ae90946170c56091c7051230141d78225031e0d4ca0b8ae3993a08ac6544ac199ae08ac66545c38da2170c35b44a38c1614cc25981c5075d0a7e01686330946118c8e38289053e118c8e3828917e922b602c8109016d128e319802d0946510c14f8bf49087) (ReplayFast.packedGroup 6 0x22cc1d985670a364f945fe8a390e1a319a28dc70d0a35159e6478c6b181a143c236860a841f083c384886f11660ecc1a0870d0c66146c2b393e518ce496453a4567950e31ac2b3850f0c17182c2bf4633972a2e0c9f28b7a8acf2bdc66282250955146e62b8c8b0ace323a107c33b150243e419d891f0e1221bc5b488d7155e1b2c987838d0a360d641ad819f00ba05dc1c2820f0dc600ec132826d0e1a15a48c6845f08b641ac270846d0c66302246bca7b14ca235c5344aaf98ae309c4cf8c010a16153c5574b6996d22dba87cc33b150221bc19d891f0d9622cc987838d078a146c1ad81c50dc615a453784b291af29d44b0854f11ad2da65bd8b690a9e25d25b4cb8311ae2da222fd40b08be3312876c225277d431e2c986eea0af11b48e348e788da239a766c18f0af532a60a393c8994f0ecc92c4c71828e0d52620c3910dc512ae2318315059a025c7ee8629095618ca614d27715f921be3848bf10d6a14444374bf183462c248f8486f8346409443789ee966b11ec2d44b29985215ea540c15d244912ae27084aa94e716c431649ef93de2bf2537c4ef282928c60379126923308941a749138c22489a47ec1a31855146e57e83af006a146a472d18d0849146e01c851b24f5235e1fa9352918f0fd4969486f872240722acc1cb039a147e02c816684cf15645dc854f130100b613389130059099e01681a3067628c2016c02d04ce1c245404267848608e61c5901c81d313742d1402d81d208e4369802d04ce147a291c46320ad147e11c86d3005a0cec28f8bf11462239446b88fd0a462462133cb2904721b4c387423984ce08e457288c7191908e61338a6f21da2cd453985d7012216f42dd823910dd29be5378b35994e00b2537c51f04ce231c563850d14dd2ca627a84a916522fc2463c33b0722475a074c0e9005a147c63880e9005a231c6208bd4918f329c35d8bf1166a231a653c92717e131c64608bf0988318245f8c33b049a247c87c4add831e0ecc9c64523831e476a155d06f0f6903a6291870d01d108e6155833b075e067c2ef930f0471148e29182670a3e2afc5f88c0d18020cec2868a3117fa063c2ca857a8a47099c28f8add0a4630846188c37270a309a291c523178e32241f785591881148e2868c7107de148c2acc54b0ab2265a638cbcf17aa329c5dc424d82b209341af4c418676247c29185090a1614a409c835f049a182462086b70d9231645508c5e95bb2bdc5788ae515ba1c3457942678696099a529c023006a059a489c1a31502147c5298341122627fa5c7c6c117792c163248a83862a1a3a4f7c023006a2c12133ca810e12099a489c51915fa008c5824853878e22ca2edc6ad0b21099e1338a530bb5117e3248cba84cf068c0c7851f04ce117c429891313de315c9c9899e93df14347f5857b125f16545fe4913981a476c6474853984e2fc47f5850f1841117e6188c89198214348e8426795021c3413389ef1506214c0d190ed031e02445ca892f150e323c18a8c41238a118c22f862927d63f72429c341034643b438689ef1506063c0488ca9238a118c4298aa112264b145c6485390a643e2489c64b15420c5422f85b712263102541c1a3031e322c662850d0af6165463349ef8e1a068c876818f01223224541891919822e3c65e850d18820c542bf857b08c627bc22fc69109c212bc2ec809708bd099e540870d0a3e29a46188b6f186630dc13383150c9631c2654c091034643b447e90f898e3415c3484bfb81c216a25b9c4d509192aee09c81ca95032a040164a6f98e2063c539402d805a2aec6468a6f16e62fea537ccbf181611b45374bfb8a3e30d255dcabb17f530f610287170f16431a603c6db0d4251241a74bf784222fda467c55b119d2fee28f8c271d9a315a55dc02d180e2aea5b9c885031e49842c98b7317f5301e61e8c070a1a32a47f591fd831e2212654c50d14ca221443d818f0e160a242bd8c090b262da47ee8bfb043e4aba603cc0715061434442887b031e1c2c14491c50af632f42c98b8f062a24fc164864709321a4261ec341187a14346548c0d23da15345fe51d1a82615ea55dc51f17e22aec61b888510f6063c14491d09577147c618846d157547e60a38984a3df3fac65f51e98396073c08380ba995332a47f551db8a1a3faa8e8cbf1184e30c4622c46d1889127e236849ea2e3414c61b5167848a177a87cc5d7188316f42dd8c40a1db00940588b9e84cf4d9c1334b0582ce30aa546c6bd16091bd662a8c4d24fa311a016c02d03462a3487686fd07560eb435a86b30692024c2c886f501624b840e750ed805a2a34827c5a9099e412e23d84a8a07b023c04a80db01ca4a22668c091004e316a560cc3b075115462a88a6b158115466108c350aa22eba48fc09100622bf237bc11520a100b628f802d0e164b1474c891f0ded2b065e9854b18d11bde5cf8ac1011e02c435786f705560ea2016c51f0b4a3344016870e923f249c48f89131f6b184c9ac4ac1973e3ed404780b115823102016c02d210933462d28cd101d127060bb837e8557270407382ab18813ed635886b50a3617740cf902481d303a474cc5bb0bad03a65cf808f016202ac7da84a90a0a03a474c4fb5973e02c40478b291d332d746204cd18a3e00b4258808f0162175c2de85bb14463102437c87110de3102654c18f1463))))) (q (q (q (ReplayFast.packedGroup 6 0xec82791da914b024404a85908df7085496285d70b763cc49e58b5d0b720ae435586b30bbe459c24a86830b962e7c04780ab00761bec45284a909e215c497c85511532169408d81af119a3e146b28f911f4e3e6c747804507b215d40ef819907fe1ec43b448cd8b4a154497c857104ea09ac468836903fe334446692e4953310e46bf48d184d616942a885711b1640b477088d0914b175c2dc8a07153203ac45246fba79608542b892c50bbe175c2dd8f310b722e7c97c85510b4a2d7415c86ab0d661254341818f025a049c0e18d8b1a060f3437d80eb04c22a6c468923d18ee3172798d217231212a2770cee10aa22332468cf571e620bac4684ee198ee331a6c5c38304d60e22668cee11b152a4e136838491a33d5c7e48fd91fae3cc47e885e907ba4bb2466d1ed2599232e048809301c645a46684215a7ae0852445c10501750c8e1dc8a92842b4b145ae93cb0646310c8bd888b22ce3f942ef85d70a661acc35581550429222e304888a914b177c2eb826904ea4eda445c8a5119a234444592cf11954a7613783889ddf1acc355838286a7097410e4323a2f6459c96283231dde177c9e8938701be0d4a777c0bb241e3bba191c5d70d561acc2ef93cb064609a413a929ca7b31d843934bfd8d762ff22fdc5fb0d6d31de63b86daa7a307fc9c353cd8da2181a9e5d17b00394f162ae91eca68f4d1c01d53bb8256073a9dbc6b30d564a729dac0df03fd4e1e0e881cd024e49421a9d2ef21e20d4a62dc03b033e316a63bd38718ed31ee1cc8c7a9e7307440e681531e710dc61b886b6a6373c0470182c31e893f6e7ed8d23263633fa9d8c40719054ebe2898532a577197431f4f39812200ea79bd2d503fd3be60488093075d3bce6ed8ef905823bca776cf3725763bb2777d2b10d3537666ec8f391bce0b147774a99953212449d5c493274f13c49e8439b87720e6a9d2d1970b1d476e0d091daa7470bdc15b539b8b52163a9cbc2f705fa18fa9cacefd1bfe0b147af514b8096452a72bc2110571386e19d835a98bb25cc4da896f12c60a3c8e64a1b98ba286c63d480f9a06203a2abcb1b0aae2c9a688c0eb0565340e6888e351a0605fc70d4d2b823a05c2688cd2b1a22061472b4d2b82f205ec695539186020aea9c0c62905314dd685a8b42a6e30f94245535782ee0e12966c84319192ff69c38bfca05b0c243404fb3a59a2a427b6c47f0951362e6c58f571eda40b47984ee19dc23ecc1e78f6ca6a70ee4592534782aa067c615530f8da24abc35b52ed8c524bb2972cbe5106a2fba596cb7507722cb2970c38525bb04c435b52d581be0f32967c3b924f94b36671828f16b1357e219844d1abd4b26321866305654ace2ec86b30b7616f41af833f82a600ea19ec33d067e00ea957c343255d4ac606f80e10d014abe1a2803aa53f133c27f509180ca42427b0cf1f1ace3d8473387f71d814a761e68380a5132d4c3288b50a4f305741b052779fca00ec0aa852ea48302d42574c2798421654613523d933e48ce2ca8996a44b1b2c9015213825204ac35b5203868a0e028ffc20b216147c61dc890ea3b714642c64c778d7a31da546c6d920a62a328ebc23f05b943e6857876a9aeb16e49ea4bab85122eaa61cc1a30b212ff63608c749757118c3184b3184ba0e12585c61119b5286e2368bfe923f143459848b38de60d62107c3f5041d1c0e63d8d751831159e07085aa841f0fcc5d5402d8c1a1924459401d803a00b42b3820f1962170e63085551345159e00e802d041e32c48ef8c60803b0d0400e42398d16418a00ec01d04721c0c6448c65187233042ca8a1a803b170c00e8a751fd2258200ec5c3123e007411c8bfd23d900762e182390e06247c1a58c390b4a159c63586bf0db24ac430e8cc5003a2f522e0c5c126e1170e10782390e06323448f820f04722a141128c39198e2c2c107884318d229142e14b0b8d5a2bfa522c6c327e5286e28793e50766286a11cca45185208e2522cc3904722c2c48fd0f9123e31cc52250f9a1f205748e8c38b06b5449e0d183aaa1f3247c5228c298a9a30842aa898a948b29148f6891e980715544d64a459806247c5228c730a92057429a4a459806247c61c8a45186d300e48f8c39155f477c635491f841e2bd4107823902ba0d7c493891f155d2ff62a4822506aa2da609c8534803b13d400e84a89577089457f470383460eac288939717e21c0c6144aaf848208c44f7cfe50a651bce1188241007512ae36882650b82105c3034239805a083c6588341041e2a1411c8af5044a24ac4938cbf1872331c55781af172612ac64686f325463714550925f07e60fec5e989ef05120ea41d783c5031e29bc8e28463095127be11293991fba0b1c31280f5013e1ccc3f544ab8472068c4f74239841e32fc542833b155e2e4c55d8c8d0de608e410f902524be063c1f991c517a6118c255908519852aee19d81a3204a08e2557c20f186928e62838280945742fc27348e788e6235e3df873091674a8c34782bf14e521be081868905d2418a429c18f15750cae19584fb0d351bce65f8c8d150a239c605454d8ab615344cb420f805a083c3868caf10de3214107802d195a214c659864b18c222cc2ca86c307661bca107c20f10de32244298a2b198118ce1d993e48c171d043d5859a8a370d046019394841f21bc384820f0682) (ReplayFast.packedGroup 6 0x25468680911a0a15d40478ce90932343c69b92b7121534de07280db092a1c342814d3581ca16a268ec0931a91345e07180db011e024c14382dd065933e607280e301b61b4467c49439286345a68cc2650c0e1acc1c04d178d9a039407180db19f3099430386b319ef426c1c449438c02250c3848945012a024c6a48d6119ee18a46b54cf7928602546b080911a3e1c2438292b7285e242a675c093012248224a1c70919d5216e42d8943051e227a675c6011af624dc4a285b119f2191c332894b0c3618ac300894519f21c1495b890b0bc2023c25f83dd081e1ed43dd873320da34dc3db846d19d615d467b8d4104d609bc69a8d731ab133ae04780911a3233ac135826f1a2e35cc68e4d37812a024c0488d1b1aa615d4a164cf9811e024c302826b04de0b6442e8ef319f218a4697ccf11a5e0b146a34cf999f2356c1628d369de70254047809319ea3bcc6a746018d9a16fc300542d8b1e242a6bdc92b1a43024469080931a9a02546bd80e501c61c2438691630b52163c6c28641285a18a448354998a1214caa4bd2f905bd525601b85172927069c2c85491a5ae144c5cf5155812602548aa548f85524d8c16e810901714ae630d92b8a91b0cd409e8350a9170b44391548988fa12a2a43c3090c7d52162c385a284af080c12b54838d4a0d3aa40c7b30fad51fe3998f7ea8fb02b416f5103a20601e2a3dc7b30f5151e6a0784a8a8ef1ccc04f547582260b7aa39c0fd153551c650f8149186926be30989aea8df25bc11289b0a8db156c4d2546b93fa051c4eb546995c2051c4ce4b039366051c5815467821207428dac04f236948f691e89ac81b3040c06c54658da20e229f6c64927da4b0aa27c289289d518e1e38341110a51869e083889f370c347cd4fdd851e3f72a2fd2130075517613293a98cd216fc9d452e1870a4b840bb53a98d9a180a793c1690b213c3e11292ca8c0319a430040bf80b202fa304c4dd0c11377e24193a885373c9c7958f0f0536377aa2dc03f21cd514e17782eb05c63c42015c039006200ac0118ac0973704740ea8b9aa5eb0f6c23992f507fd222e029888aa897192c31649c993920eba95dc5bf257539cea298e7328955166093812b0b19515e1c59186a8ab19748d85453836e512a63acc751366153c623544d85e20962a05c5e928154eb626393aca65701141ed849b26563f0607880769e5b075c08087449e4b0c0c15d4e75899a108a71ac26504fd373e6e78f250bca3cb26e7c5e90bce3f026dfcdbf036a06c46e74dbf9b7e06dc73a4e239c463692713cdab1c4e06cc71a4e239c5e06cc711544b9b9a06c46dd4e73836a39caa21c93710ba08944405441861219f2a1fc7710f2d4c7698e818b02fe3992a1ec03502c105c60918170a877484c0b0543982460662a1bd27b0565466e1d2919aa85f15d46b3542d9b0215d46bd542b8ae606a2a14d27b206941ee173907aa84f00fc03a542388c6162aa10c7992131507e04580891b71036617480d88f13081415f87888f0f36746cb87871b35506e3d88738a83304040f8541780aa3042a0ac05502cd504e08681fea81f134c1ef8424a817470c2079407802600648345405972a28840f589aca80310c4273439f873e195a9fec4c90cb54fde2418590a7e712dc274520d8722090c90643e78d6216342c883e716e54fc626a848a95030ce454053ed892e1a329f4c26527c31b449efc5bf0c054f76330863ea49f12242c54ab3956627ca883ca1f12aa3fa45014f9b8b623e6c2e84ef385120b0c77950938bda179c7ca47c7855e0a8400e4387812204548494297a2d60e1c14b478f8206441a14dc62905d2130c24c829b05820024003847305321e3c3e3429b89320b0431482e90206130c92780a10e6242bc3df829b032611d29e8c1c50351439e03090e6a76f040c18d84e90faa1e6a98cc041023e06c407c819927b201d2976c49726d134ae0f185391a554b9626292fea59f12e429d92fea56712fc1ee840ca37b047c0e98198a2ff111424d917e84370adc159821b0c7944760ec911c8e9301043a4513f83c644fa8dac3d9085614841fe51af8216132c25380b9004a122a8d5c24f0501462607d8076a1430ed41e8508d827240aa832c5bf23a9413e0bd81851cb13f361a083849ccf399c7e68d6698bb131c1018c5c9fb318e42464fd181f207bc856807491db10bc7de481b903623b2493c6b30d560e1240dd319124e1afc40d855526321b6c49347158e2a01da3fcc53f0ff13e6e539821f05120b5a7abc6d1279a1acc1c44f319a7a1772770d1d505522f9a6f9c1dd23792cae0bc8b2a9aff02d42584c498c7231226b9c0f51ae5340e07991b488cb02342324cd180c6423263bc1d7235d0a4e149906498bb17b485092fc965707546954a9b8882011403a47f982fe37cc21a901f0ff2005c00291aa94b329641ea4a6b847e4d0a511c0550105234608a90b8919b11ec2c548c18a1a203e0a185248c130bf4935424d8b6e4aaa10ace451aca05ec732406b80d6090c2ec86b3049a310c51192b280d7085403580b5047e2d52073c3b90dd901ae10a916716ba4f2c3048e990bbe175c35886b30d5614cc0aa86fb007601ac07383cd1b151bee0478095096118268b385710df600a4034806b01ba059c0ff88c116561824535880e8df708548b38b5d0bae1ac42dd86fb114a)) (q (ReplayFast.packedGroup 6 0xc479c40f581ea24aa1dbc327049d0a6e072809501224e6a07ac0f501ca00cc21280f501ca00cc20e829b076e023c01780db03fe15940138033003e00c479c81630b3f0e4482343b78d92310214dc02f003e0a6c2b28c4302c214d214dcd0d05360edc1988870876f2184449888f2726203214dc0db03fe023c048801f005e059c0e4883106a221c2145c033003e232a07ac0f512560ce41c580e501c6036c36583b721360e0a07ac0f505360a2c45e428d8b6a1924147862c851703d414d8881011e024c145828d1a1a0c9c2cf88a0851b0a2c07a829b110200cc00f828d0da20994302930d0cca510c85a8d0e851b03d414d885d127a0a3407a829b0516025400f80930062024449b9443049e17644a2928f129e19043238d131142220c1d990588bb303d414d885d01261764450828f1de2179453945d9812602446a9428d81ea0a6c49e9155128a0a2c07280e31a1a22841478802851703d414d806100e2039407180db012a023c04980911296176442e832d062a178c49e860d126e45544a2867b0c923da47b38f3d1d0e37dc6a084bf07ba0a3c145828d01e200fc9ae88a11cbe0de444145e3803e00c43688265261a46aa2ecc0f50536252c2f189370c1a24f413286d1129a039407180db0bb20ecc67b45d981ea0a6c68685d91141178e69c8d448bb32204047809307a242d4186821f05b1167e94a82d885370a6c03880e501c6025404980910d960e3c38683b70b3e346438491631a2e190445889230bb2226c4a0893b07724a1a2ecc60d0c2a176444388a3129224e4198823f2522217a2ecc095011e021404980910c9a3a147498e951b923a5c17683bd097e03c4a2d459f812602441db88828537310c14d457781b607fa1dac43b1d950a6e06d81f7003e00bc0b080e501c6036c2cf883121364a4c04780912866159414d8577100e0ed44084577812a05ec0c2904f1ca639442ba85768b3f007c01781610b3e207c45881eb071e38aa2cfc01f005e05842cf8d0d1059167e049838f076e38ec1ca8e3c8aef10ec462454181c61c2477c83cc876f038c3848d0a876b10ec679429b81ca4a4c2d14239897e4ad207ac3b5145a1504072859f0d960e3c38687090dc616a4686891722aa351404a86fb10aa039406d850301c60f3411c867b011e024c2bb829b128603d42f282f51a9a3d3c79d8de91e9a09b434280f7212e3bc207ac095011e021404980911e7a3a146f88f511ea63d5417381dd01ea019c25f84330d161264874429b812202542c7915510b621541db86c10c9a0a6a2bbc5ad0bc617641368d20876f228c14789488537023c0488397053637241608e86872f225414789068537038c1e68095112e0e541cb85771f6108e6048809501ca038c33d80db011e021404982851a6e140c48b8dcf076e514c14d8d4119d2019c2f484bf1d06378c79a8f2f01ea0b040ef823899d3023c04280911e563a547068fcf1f8e019407a82c103be130411c429b81260edc04a8dcf011e02442f385e505363a021dbc3b70bce1794783459f8a820ed46a28a2d22aa03940718945127a21746748d0d11420a3c2cf880390061c2c3404ce98a820ed46a2885d22aa251468688a1051e33a4677826b1a3933a6047809304e6341a4a1c0931a9609b46a34803914222f407180930e16253c1e6865107723d222cfca2d127a15048aa894501ca038c049867b129619241dbcf510bd23c2a1daca2d0a82455404980911a92200c4a2893d117a34e4341832710ba250c2ec86b3075e22841478d05076a09c413d8d30876b0394071808f010a024c0488d2f1a3633c46a685e5097e35548d386811aa2167c21980f709320edc1da90e8928715046a48a2d1a720c9c42e893d22aa251407280950126024413482771a5e0a3c4508883128640b44a78dcf0ca233a42f48d849a0b02540498d4f04e234126a9c88312860ecc93e894e9a73038c06d808f012634e26a4c0e301b6023c049870d1a73475c1964d319e0a17a479f4a2d945a1502697cd4d0bd234e2679cdc11c4533be04780931a5e34c467782bf19e534c616082c31a61351e04780931bb1351604780932549350678885e91ecd2536357938e91eb365c2e68da28a8315044a6892b0e1a1b2c47a8917124618344884d37812a023c25784572079343e46588a09a1734341e64d0784da3bb24a6c9430e12228436780e501c6036c4a6893d04ca4f343598d0721360e12683c08f012609ec13c838b05b22204a2190b49a0b02540498f4d0bd23c224a1c09301220f1c4414541928615046828709129b24dc306870b1295167e37280950126353c6a58d55097e0de43828d071aa6048c0ed853f0aea167c9a4913e9287150407280e3012a024c686894d127a250444d83cd116e0ee46b6870d0cfe250c685494d9a1a15046bd85e51a1e18344a6894f114222f4689c3b920b1253638680e3079a039433f894d1176227c1dc8d6e9a1f03940718937127222641e688b5077235bc386867e9a1b0d0477c4d0b8c8224ea682c709127933e604a80930c8533a669c86291a89250e6a586291add150636889430a8223d613280e501c6468a2a0cce919f20ecc4a18d7b0e1a253c47a85410a7e1bba674c94301ca16a4674802f02ed33a62f08d7b012a02446828d131a1a15d426283dd19d211c43e190a3081e10b46854ce99a26) (q (ReplayFast.packedGroup 6 0x2234021889a913b12f46d8489b81fa01da44ccd9d04f6367a44ac1030d1613aa447c0091b5d22362148da291130c0c26b86390d021c2c9404887857e0c6a441c36d1b3d18862f28da311ea10b491b86530c4122064728da490fb0d9c6cf4879a032369243ac0650e8a41a43e4801908ed21ce045932290db040c1798435275921a68098865804e36ba430c5871829216e34385e705ca216c04580890022366c6c9902f04aa0e9418082bd0f0a0adc3d386270cad216e172806520d21d0c831820104161f8c15e8d9b0cae48d481a862707422bf2401c5e71092200a42cc4d300de179c9258d9b04161edc8179081057e1c946cb8da32366339c42bc2791b3d21560f281dd1b5a161c6c944179b5217841728849004e01c4186873b097212f425d8da51b6236b403785f31b2a04648098da10fee364420b90189093000c008918a8be713640378daf004e21242f980ec909f023425b873a8be736bc0868ce70bfa36642f0884f1b42368ca2690732365105e20b80270be61784037944d21021c9403b803d02ee04c4987484f89b2448a424c6751091212e25b90191b4d212626c85a8908f07849e08d90907b364492b90768f371b942d440098bca10cc34481030972002420790a30f3500263448103086612e4004879b8f9e13aa004c01900121a2417481030f360c6c15e85e5086612e4855877f00ee09546738d9904da365c15f8d9b0a0e189c8d087e70f9613aa3cdc4330d12040c25c883d0f3520fe6ce82e9020610d49d68d99107e21061358d9e907f367421a86890972040c6cb804300ee1cbc41ec7d509d520ee97e8da4907302a40e8483186b2411c02e8162905f39cc70f482da7fe2e62415cebf1a46060c727482981f242a2412c8251c96126c6d44825893a125c6d3482381fa44bc403481787b248da40acbe31995204e25c843109d5204608e8cd0901703c49424809892e201c31487cd0f8211ca403c49727e5200e179873a876f0edc16e46bba17e13a2332c65d27bd181600b840c8bc725644fb814713a117660888a228aef17345d843978d862e3a126c435085235da124c43f1f8506f60ae8ef681eb0994142402781ea023c04885770cca0e5c4019155004e09340de886d10fa21e43028613039221d441585b71c3a4f541478846837b009c40183970aee03d40de8605100e24243099343120906f64018249049a0e4c8aa83970aee06f407a424d804e15dc1268ceb112a176441688171111093601386650aee03d443688610c0a4c5440540278bc6009c401839701ea33ac44f8613049a226a013c0270bc70e5c3328830804f15dc0138393100645541cb80f5049206f64148613049a023c04881c9107a24ec7148856804f0e5c3328577004e023c019801f006206f42f1887d1e7221022f1c1bd100619942bb80f5004e023c019802f003e00c430986bb0bc5201e12188028d7720440ae824d107906f609c8393100600bc00f81af0326058412486fb037a1aec409809b10111aee37d857322aa20fc35d82491095200e1cb80f5105e33ac4018815100e208c30c8825107221040c9883b027222ec41fc1eb037120ee1cb8815100e20bc675880301ea208c30c88391082064c2bb838b251520e641785770bb1208e07a92a7104120561cb857701ea023c04892930c0a072441188390c3220ec40a88209073023c04886050392209440a8840905f0e5c33280f510fa18644394829811e02440e4884110b63872411c0f511d6186447443978aee4a5c2bb866501ea0e5c411880b90564a4c43488151015208e2bb83970c0a20661c59046902b181494986d3011e024440a48178aee33ac3029293111e20340a181eb071638aa40ac55b102d1aee45c88ab114e217c4444397910620e440a86bb072e2154675884b117222ac45388b5253622221cbc577110620e440a86bb19d60254048885510520e5c5328859109e20244328848872f20641cb88809033024c04888d5111a204c451819303d639c21cbc08f0122026c1cb882f104622740f581931b6d0e5e047809310320e5c0f58dca905f026c04a808f253611b440681eb1ba520a6419882d107620bc41f929b1051220604a809112062264410893510cb064c0f5846d1cf1217e147886490ab023c049928c8d7733ac07a8095012645e495d864110be191c35d86ed01ea21543078899077222d242ac89b077222da40ac839110619942bb80f5005e007c049816110e6205430792bb10e920e644186650aee00bc00f91551072058440a4839a2aa220c1248901107221546758887112e0a3c44048a3911a0a3c46e488799d6236c432c095011e024c048809b1bd636e4236819311392056436882b10ca21e42368814910719944388095011e220c25748178ad6205a441c4f51105205e40b8e26910703d446486170c3a245c1268910910303d4049891d22aa4aec488860f122d205604a808f0122445c40a8e79036e370a42fc0f51282183c49c481fa8920d5240ac095011e024488b8e248ccb03d43328c4316da20e40a0881e8ccb03d4369885f0cca205242fc34b005e007c6218161141d20c607a887d0c32184c4398811a58a21d2403c0f51212186448143b7803e00c41db480381ea226430c889e8ccb15542ad88e08c0b4a4c013808f006600bc00f80310bc7058c79c81668bb3009c0478033003e) (ReplayFast.packedGroup 6 0x1e343e2812d1b26022438081dd110636640328037025e04c4017802901da197c3a287c90f02421c1d9811b006a36b44838da70aea4bac1ca8d9b120a189c23b83dd0f2d241e6c987f30b1a124a3f9c0650c4e18e43f1d1ff1b35197e32f8dad098a1e5e5168da48cbf28b46d284b91b52197c25f8da68cbf241c27c8b730cbe16a23c0c78d0f8a04b46c981dd110636640328089026204bc38087410f0212e425b8da51b4e464ca074781806e04bc098878d0e5604b46c981dd01121c044418d9900ca1f143a0802f005212d407687f31b5a1e5c3c083b3006a36a492a910b1b2a36741e7831d0d061f8c6d284bf1b4e241c2f087b71b3618e448249078cf619fc31a86ff0d6d1fce25d84c51b4a1f8e8c9890725e11f16014802f01de342c07684d11b511e360968d9303ba0ecc4418d99025e1c04014802f006a36c43c680ef1a1603b46d484cd099e132c6d28dad1b4e17b437485750fc61fcc3e293fd213e2e3e31389051b351f8e6858da9099e36b42658da70aea031c3d5859c8f1b36c45c7812d1b26022438081dd1106366403289170e861f8c6a68dad0f1a179c6d7478d8dd21c049fe86270f19353648b803722b636944418d990bda04b46c980890e0207748454917898e130c48b4b8f8da22e3a3c6c12d1b2607741d988831b3201940978701006a1e325c7c5e11b6204b46c981dd0766220c6cc8065026204bc38080350d6e16fc3c6c9051b36082c1ca878d053a18a46d38873006e00a401784b5097a131c2468da91b4a29bc8a4478d81121c0408d878d211e421c39e819d098e130c2b98da5182a369a482c3ab05751c66263888f19ce10d438c85ff8bca36ba2fbc5f70bfe1ada481c4770726240a465d13f0b5236b2453cda924aa04446ca8ce702fe10ec03d47018e021da66208d9d05ce34122fdc037171d05d60ba9021256517d62fa85fa8e030314170811b006e0084014802f006a366417982f105ca0bac6d88da11b3a366c4658da9114e4f0c07688eb1b2a339c6a6839318760e946c98769056a4df487b8d97247619f433d80431b5a1c0448281310a323644249817f1b4e43649ec92ea920b178406b80c50d6e464c6d28daf086a46e497d8da7092a4b7a3b4cd9905d6366c1788da11a9a0e9445382f31b621da46d68705120a14642d547699b320bac6cd82f31b6218e46d3862705e236846a683a51b260e4c01488cb1b52035c08d857525d61da43e4925b08e935366cc82e51b3a00bc17088a711d6339c1788da100524f0c6ca88cb1b520bac6cd82f31b62035c0628037006a0aec8f583450e0a35343348dad026228b46c887f91b49229e6cc82f11b420b846a783cd05e636c426b8da709b636941ee84dd1b5a00a44658da905d6366c1788da101ae046c1c983a51b264bac3b190a3111a229a6a7c2f31b62135c6d384dd1b5a0bac6cd82f11b42035c06982e1023600d4372866f05760e4c1d28d930aea4bac3b487e50b39232e1798db109a2232a6a6c7010c6e1ada458c1e303be22c2674c1d912112f8e2f382f304aa1e143ea8be2927b0bcc29f85ed127927de25e84c7098636a46d28da7012a1fea1e0c6e51b2a075407780db1b3a01c40bf81191b3e0d9c6d089f7079e0f043d090ab04d633a2470c17f03aa046c002924511c243321b8c7bd1b46342c6a58da50972204c96794010d12364424a8db125be05dc6cf834502620dc26a5c3df09a601bc21385491a1613846d784610d16225427684bd092a36c49f78a2d0cda020407648259a1613846d38825096e139a6a4c4db05fa21944754d4785ca504c6ca80ff09b6075403284551a8e178420f921722ae0f5c6d38dad1b4649c492d87a926d236ba6a3c2e5040609543be872109b6406420e8da71b460f5c9768dae9a8b0bf485c418b81f2062c03a4d3985de4e0269bd34f0a0925f66d7915107be368c69b8da9095a209421f897c9a6f45440128111010534c62208da29a5f115480c4d21830236aa685c0fd0202342a68ec42922c1346e2118da49a331a5c282480385e6200a68bd27b0575344e2df86390c05343e07f80fb1a173654a098ce692870ba44a14d07a366368a682c87d1b4133de26384bd098636946d48da719e3114480c4cef9296339a674d0d91b2d31061378d9e92871a1c18e485980de009c076924b05c20c1417d8d9b1b323674105894304aa03ec3c287a722b218a442c8da697c712d42668da9089a03f42754bb181fa439a5c7c5fd145b136c21249f785ce0bd46ce8db1022e134487a49d1887617a48db4959822645d24a7c4b707b611ca310cda307b21882447c271111e36724a5c2731b3d194e34588068c4b194c3124949888e368a4a1c0270bd2179c6d291291b6125061ca819c927b09543ac92e892771a249fa493783aa075c49acd9106f23682491c12f25b924768398076922f369ca078da4922310ec6d7490989764002483c42701de36a492a811108a236546738dab031601ea482c7050c72450a481c627057523d642b8d9691d701a408780ec91d30e4c470c1af034d23760eb82e70fd9236e04582ed0e7d235625c84b7097612f46d28da71b5a36c404a940f0c1217cc6ce48cb85ca0bac6ce90fd1b352316268912291770f7c7fb48b980e622de0228da2916b367c1b68d90916336449e08d92914f103c451c5e91b5d227e086925519ce)))) (q (q (ReplayFast.packedGroup 6 0xe5431b87a3033a131425f85731b5a369c24986710b55096e12d8d9d1a1e1fca12dc83b01d60d9c6d281371b32098c6c881db02360bdc17d8d9b1b42082c1ca893d04b636b43be8761233206723f9c3671b4a131c1318d9103b61c0404481370fe6366241dc3671b4a131c09b8d990bda098c6c881db01121c04845882586ce36941318d91023600a401780ef1a1603b46d484cf099636b47ef8da6826f0d9c6d282631b22046c014802f026e03bc6858d0f1b52367417c90f51a8a442c2658db11b5a369c6d785e51fbd04de0c7882504c636440ed808906ce369438081371b62367c1398daf19ce179486f41378112098c6c881db0e02018c0c788250e82407c1b38da502360d1489f81371b5a1464074482586ce36941318d91005200bc25a84c7098a12e46d88dad1b520c1c468910b01da0d14088813719ce14641e0856690071c142b3419784c6364404481db02361c04031873d0ec231dc0cb90c11b291e8e1318d910112076c08d870100c61cf43b0916b072a06bc63b81fb1b291a064a58d988bf70114685882309d2369c24a92e28bef0e946cd45859b462a6c673436784c636440318701006e0d9c25a84d909a6133426d8dad1b4e36a46d881e3011a342c3a287d50b0a10842138da31b5e1a14403458586ce13646d682631b2212d40f184cd1b52342c38084d31b4e023403187450faa136c6d880e1004210640418ce71b5e113434284ea86cf00dc1b3841c86e3504c4be81811b290d9e1b3901f0e560dc467385851b3217dc6ce86811b4517de2fb82f913ee17ea2c2c37119ce0d9c80f872b0eb641b421387010e7616146ce80c70bed0dc61b3875d0faa109c017845308aa36a46d18dab104a0dc46ce85f71a9222722c2c4270e02161403b473ba3121616003825286cf098c6c88037100636841b380d503c607540ed8dad1b2a364ca098133026a339c2c28d99084a1cec8c992550f371e346d8473b8bee36743808037084a17848c982591b621e1434487a70f3619621b3c8031b42109c1318d910e02046c01b802902de1cec2128ce70bc2495c0bf84511b2a367c6d48d0b11aa1e8c1b38d989007109c1318d910e02046c01b802903c205bc21285e10e76339c92b817f08a236546d488d51a161e8c1328d988f472124845473ba82611546908d948bef098c6c880630e02046c01b85f705fa0be417d82f71b6236646d08d9b03c2022c39d873f1a1636a420e84511b5e179c3db906d08a61d6c6739257233d1d663ac87b68bef098c6c88701023600a401780ed0ff623ac07781131b52339c6ca817f03aa05bc668901f00061cac69880748b0b098c6c8803703c6076c6d68d930b0a04cc2fb4797988236622fdc5fb1b611e0e0898d9502fe41da2fbc5f708491cee3bf91370f6d1a068d98dae8c6f1d8c3bf820b04a5098e01b82631b621a043cb863704c636c41838d990606366c10587010e76228c12a473b8c6e098c6d883071b3201940968d93061236841818d9b072a082c17e8d9d1a1e1e8c07580890e02046c01b877d0efe423c3b0873f053a067425f86270e751a0631b82631b620c1c6cc83031b36082c17e8d9d1a1e0c246d080eb025a364c098812f0e0217848c98da50d021e0c12a42638c6e098c6ce82f705f2366c6cc88030efa20ec2f087b69077200c3be863704c6367417c8d9905ee366c105883b0c6e03ac01b8424900704b46c9863704c6367417d8da105ee366c1ca82f91b32082c3d180eb0e02046c01b908f0ec20a740ce86270c521cee2b984931b4d098e4018da50e76366431b80eb006e098c21248038e7636644018ce700c204b46c98637060a368417f8d9b1a1e1e8c06f80890e02046c263874320fe1e640d78875079e07dc6ca48759a1e250c6d74803825a364c31b873b1b320c146d082ff1b360e546d094131b2a0f3c687878904da365a3f1c8031b5d1cee380873b097a131c26189171b5236946d385e11176368c6738daf23661c9484082588e77019468787a3025a364c04487010e861e643f18da10e76339ca098d9521321a1c6d7473b8f4604b46c980890e0218dc07580370e7636943f9c5ed21151cee212841d0bc2109c39d47e39a1e216c6d747a38c6e03ac06f812d1b261c04014802f018603540ef81d303ba36b46ca8da12026504c1828db119ce36643c68da512224eb23c6c8591b5d1e066d385e1281d18de31b8da106d2367a32fc4b5023600d426d84dd09ae36946d68da70aea4bac1ee89028c6f220c6cc8065025a364c044812f0e02046c01a83b303ba1e343e28781210e18dc25a84db09ba135c3a28da51b5a369c3e4857525d60f741ca8b8f08ed18de3c090870f1a1f140968d9303ba0ecc4418d99011204c40978701006a197c2f091931b4a1a046cd89050c6e189c31c8dad1b4e13142ba88748d030774380811b006e082c1ca88730f6e067425f877d0ae6369c84784930c4e0a7231bc9050c6e18e435b85911a99197e017802901da1e04843878d0f8a04b46c981dd0766220c6cc8131025e046c01b80350cbe241c3408da70fe6241480b8d9b0ae62502340c0370f1a241c5168da50f8a04b46c980890e0207744418d9900ca04bc098802f005203b432f87450f921e043d183b3006a0f743f189050d02366c3728df28fc7019431384770ae6353435b86370fc5353637f85aa920f) (ReplayFast.packedGroup 6 0x1a40678da90222096c26680ed1b2e1a046d7868705c2343ca098d950bce080c12a902f0efe0afc3ca8d9b21320c046d042939b5e009c03480cf1b52044412d84cd01da343c18694131b2a0c1c18183091b32366c6d083cf10ae365c3c382930f110dc61bd81a684b7033c6d481111b5e009ca098d9500d2369412d83711b621344076830706060c246cc8d9b1b421edc3bf8795271223d21b8cda51b5e1a1c42b862084b704446d7802700d217a42f28d991b620c1c85c40cf8d02004c12d82e51a1e36bca098d9503aa033c6d284b90866502a067d4131b2a075417280651b5e1a2c68780cf06e236ac22a884b0e861e6484c8da11b3e216c13c8db11a8e365a1b8c0cf282636540ea82e500ca36bc3458d0f004e01a422489091b5a0dc40408637097a12dc6d88da72026352c6d094210fa518de172806526bd033e1728daf011a033c0088da707be134c31b8dab089222543e7877f226e095231bc08d1a5e369a31ac3e10a65159e25c84292259105e6ce84d31b4e13646d684db1b6211dc677844d082d11de0f181e51269105e030808d05d212d492d893a87831a2c6d743bf9a62368ca0780451b4e36bc6208d9d0d16208a1bdc393077d0db61bd89371b3a343c43e8da1079e0f046cf836d1b2222e4470927e87830dec6878393077e1e8485588b886f705fc45a436785ca42ac3bf873a860b13841728d0f0bc2213c6d384171b5d098e6c881e11079096e0bb8d90833b06746734259802605da0cec0f91b2a342c8528da882db41546c94137887648da09ac1171a8900a66ca8ce702fe031c06a80d7005201b483b8d988053219401482fd221500a66ca8ce71b3a00a425a80ed0fee36641e084b50b5100a618387f71b31004e01b83671b4a04dc6c98133026a004c25a84c7098a12fc6d88dad1b4e161c24986350d6e1bfc9b3401382da36640098dad06ce36940148d0f04b6367407582fd05ee168c6d88d9b0bda1edc9a0837a80530d9c6d282631b2205b46cc80131b5a04dc6c98029005e06740ea81e11b2a3684a09847719ce36c412c91091b5221b46ce92ef24d5096606f80eb0b4606840fe419d86ce36940b68d9904b20c146d8819d11461c040b6908b1b310c1612c816d1b320d9c6d287010bda422c1b38da502da36642f68647002636b409b8d93006e00a4017808b011a24546cd8da709aa161c24980ed0ace18ec583425982da36640098dad026e364c1b38da5006e03ac12c808b011a366c6d383030b0e124c6d885ab0c7617b4583891484b305b46cc82631b22018c380873f0efe09646d8830321fe366a12cc3671b4a1c042f6825882db004c6d6816d05fe366c1838db101161c0417c8d9d1a1e098c6c88063060a36840f087450f92306c1bdc1371b260d9c6d285730b0e427c6d3416d802636b409b8d9304c63644380811b005200bc12d816d06f636c40ce84dd01da429c0f08da10e0a159c0d283cc86f70dec3ac8ce706ce3694620883e82db0dec0098dad04b604dc6c983671b4a098c6c887010c6e05b43a08db10bfe369c04687188e83098c6c8863702da0dec27080131b5a096c09b8d9302660d9c6d280630e02046c014802f033a13743f6874101da1c9480f88cb0e0a1b3c6c583831b2e09bc139889f02311d661b3888f1b4918de1318d91002636b412d8701023618dc66881e11a0918de0098dad026e364c0468da70bff1354a42437b802636b412d81371b260d9c6d282631b22018c3808029005e36a488484cf1b2a03b40ea85a30b0e369c04687ed0e4a229c6d7425b805200bc0778d0b01da133c6d4401384b63664009830504c636440f183671b4a14fc09b8d93026a04cc380811b0bfe429c045808d1b36369c1d282170c760dec35b45ff86ce36943e285fe8027096c6cc83671b4a00a4017801301de342c6878da91b3a351417c85ff9b6217fc41240139b42004c1b38da50236098c6c8913f0eae096c6cc81e30a7e04dc6c9813300c61c0485388db1b360bfc0ce8db107061b3c37488f880270d9c6d2811b04c6364489f875d0f7a096c6cc81e30a7e1c0413786371b3a10346878013214d18de1398daf0876339a12dc6371b3a0d9c6d287a31b6217b43ac882504b51d661b38da504c6364408d82f71b361d6489f47a38c6e36741318d9103c60d9c6d2853f0e02046c17e87c5214e067609b8d93006e00d4045808d1b3606746d3465f8c723c920cbc5ed032d18de687825b84c636440f183671b4a14fc38088a3032d067626b8639057606942494197a386501c2094137826e096c6d882631b22076c04483671b4a1c0408d8029005e0bf43e2819701da23ac089811719ce36546d4817f097233420cbc25b1b62098c6c881db01120d9c6d280630e0212d426b84dd09a21d146d38dad1b521ef41ee853f111a103209bcd9d033a04dc6cc83671b4a098c6c88029005e18dc6ce81971b42343c12d8db104c636440ed808906ce3694380811b214e14fc6d6847789ba448a0cbc19d1a1e096c6d881371b32098c6c881db01120d9c6d280630e0200d43f9873d213a1e8c0cb87610f8214fc6cd83931b5a197c15d86270c72369c1ee919908ed1fce1b38da504c63644014802f0c6f12d425c80ed1b52044492a8ce70fee36520cecd0f04b636c409b8d9904c636440ed83671b4a1c0408d803701d60c241818da11b36)) (q (ReplayFast.packedGroup 6 0x3bc0678ce7002636643c180070026366401484e10012037406788d5023100a612c8d910012033c6738da924aa045c6ca87f71b39004e00480cf19ce004c6d49255022e0db46ca4013802636940678ce7097a36c42fe83be802709646c88009019e12e426384c51b5249546d880291b59001e0038d9910fa004a003c2591b2200240678ce7000e05fc6ca925500da1c940ba406d8026033c67382591b2200240778061210201b43f681db03c643fc6c98dad1b360e9437e92d480db0044129400780da367400982591b22002406f80cf19ce01bc00381db03c607546c98dad1b2a49540ca87250e5e42043ea81971b4a21b46d88705079a43fc2fb4197801209646c881d51b2a49540f18dad03b6364c0678ce7032e368c1e085fa832f002412c8d9103aa365492a80cf1a62339a0cac00904b236440ea8d9524aa03bc0678584800f01b46ce82591b22002407780e1019e339c03087ed0e7e422484887250efe001c03d8255084e101c2f08d1a80df09646c8800901de033c67380cb20ed01b612c8d91001203bc0678ce7022636540ea9076802736840368d991b4601bc007800304b236440f0800901de033c67380131b3a045c0898da91b2a11040bf927f00e9004e03780891b2602346d3808b1b36003c12c8d9103c200240678ce70026065492a8d9502fe0f3c0b790c50eb606bc3d28370832b0c3400480ef01c2033c67384e1088204646cf836506de0654396872f0f321f546d7868b09d20c6c24a82bd03f64e847f888fd0c764dc435b4195819e05b4673406f84b236440f0800901de033c67380610fda1cfc392876b0eae01bc0bac16d1b4501be12c8d9103c2002407780cf19ce01840098da924aa045c6ca8d9d21060f3c63b8d9311d220a2036c2591b2236840f0800901de033c673933f04b236446d081e1001203bc0678ce702fe365492a8da3008a05b422090e70e4a00448408252801305d46d2800900da13644588dac80db05d46d280cf19ce002412c8d9103c236840cb81db1b26024403781e31b5a404c3cd400980da36a40cb81751b4a06740048d9905ca033c6738d0f1b46011422090e7109202343c0416d808a110444d406d832e05d46d2806f033a00246cc82e5019e339c6878061099a05b46d7802701da0c0c6cd808b032a01b439f419582da05d46d2806f099a36bc01380ed061236840ee88471b2505b613181751b4a0bfc0fb8da71b6205d46d284cd00de098c17982932496366c31480091b32082c0cb819d05ca004c3db877d0f0a423c3e087a7053a195c1c986830a02125423a8573032a05b2179c1f71b4e023417981751b4a098c17fc5e11ce90bce0cb819d001236641728d0f21150a4e6d084cd03ca075c6d68d95269e401a131cdb102ea36942668197033a00246cc82e5019e339c687842706ce1f8c6d787950fe21a1c2f38859128619641de8da083ef05d46d2940f001205d46d2806f212a06741868db103ee0c2c6d081971b32033c6738d0f04c6109c3f186d110aa344c60a426382ea21e20fbc1751b4a13340cb80cf0f1a339a0cbc1751b4a01bc0ce80091b320b940678ce71a1e12d412c819704c6495c6d0924b1b3607dc6d88da3008a01cc3928daf2102179c3db41f783ee36b40ce80091b320b9468780cf19ce09640cb82631b4205d46d2806f10d107de0ce80091b320b9468780cf19ce09640cb82631b4205d46d2806f097613242608da91b62369c1849094832f12d40ba8da500de33dc6d881971b5a12ec2608da91b4e114484a92170cce14120cbccf71b6209646c881751b4a06740678da3032e36a422880290be6499a0cbc0cf19ce03540ba8da5033a00246cc84b70882369c182940e82eb004c0cb80d502ee05d20cbc0cf19ce067468780091b320b94451837b1b5d05d60ba8da9033a00246cc82e5019e339c6878d91052617840cb8db11b5e0dec87284c51b4e36b401485ff039e07da0cbc0cf19ce06740048d991b2205d46d482e51a1e4eb42638197084e14fc6d684cf1a6d0a4e0ce80091b320b9468782931b6217b4263891521150a4e0ba8da9033a00246cc82e5019e339c6d785e921ca369c1498d9b0f6e42043928d0685271a549404175833a00246cc82e5019e339c68784350972228c389400980120bfc6cd83071b62067468780cf19ce36bc34388411b2e0bcc3ca806da156341a004c06d001236a484a8da7052605d46d24293801236a403684cd052505d60048da900da05d46d684cf052721940764175801236a40368daf033a033c673802701da13446d885e505d222c4872400980da067418680cf19ce36bc013844d01da105c6d280091b62137426b8dad1b4e11dc45a853f02ea4acc00287bd0e5e0a4a179c2e3110d0afe0228441104506760ce8d9c852710d444d419d9b5e1e5c0ce80270bce17a46d88da505fa28c2101c257008624720cec81b0f2e0a4c6d880cf040643ec6cd819d0f6e420439280cf19ce25240678ce7116e01da101c2f3004e033c67380eb096a0afc1bd8da50ff613642698da91b5a369c342844d109e2f8c0ef81e50416364c6d08d9b074a49941018d9686f710ec38942bf819e0672149c027019e339c09a82fd1b5203b468584b509b6135c6d28da721d61eec83691b90086365c1348d99019e2744673425b85d21cfa067c89910ae36bc1498db1004e) (q (ReplayFast.packedGroup 6 0x346e15883ae9a330d048fd4d178a223f9a1d3c6b7074e50da476cbd30c36330a126c24d1b1223b47e2491186022442126d37b049a360a689c4990fe9004e7d58f95098a3e547618fa31cd2004c6b44d0f995a0a3c59d4d0b895246a2684cb570c362c7a683c09101d92e3e5c78ae481b312f406c4249885a0922682cfbf1f9610a47e94cff820604047584cfb810e02346e14cf78b0613549b84cd18c7a3342263cceb0799104626384108cb312f417486890cb133be25b849909ce42fc05042f386ce0bca673c5210f05336e290804f0801334610b82da99931adc64cc5190a2e00ea649c4bd0d1213aa2f6cee91dae17b47554c7783ee135c8ea4c418ade486a602c5c7054e18fa600c2a905b52ff622f8cbc97d73fc4833838097c7135c7ec4653820610fc3294bd991d646ec8ce4bd781264e725d7c08921e52e9e29c8170971f2bdc2ca8ad6869b0d346594b55853e4782034c06900aa517a59bcfaf21263c82585c5c509121912452c8a50d6233e24b6c37b12b605244b64b0799be33943068cd695a31ac431e4acf897e3e62039c04101f206140394aa5885e2a92565c08b05c61cfa427c55d17a5212e427884a954b458402291029537022c0438de894631abc359860293f702d45cf4353854e171c1a949f78a2a05824f0c2a70b8e08723bac7110eea08b24bbc9e1154a05044bb49d589ae122a4e8c68707a1263e18483cc92fb175c8f1824b0bbd25be0368fa892d708bc11e803a863303fc18c943f03e925762138076929f253ca35814302822b424a7c99312ba05244b7494b9682184c59e494987721bbc350839a86d70dac4db49439cd2396c2e68e6092830cc4954493d927a3acc3438ede927b1a2c3428eb6927732e465f8767198d24de31d86b6926b0bc41768f04923b06c49ed49178772416a488c6af0d6a345a484c50f0b2a150a483c4e518011e860e987a08ed301143b448138202204a126c4330499241623f9494920703ec03d478f897a1e3a47ec4bf19f5227e228889e91eb125c4a74847822e211a475c4b91a39033e08b80ce91d303c4a1348e1807e3f0246ac17d1a55234629b92e4919706c48de48b98dca2ff238cc1c70e3122de22b85d8916b070438f48b1810e507a437c4bd10dd229e364860291470084890487f8b1221fa43bc0a710ed227e26690f0913b041c9aa489980ba4102447d21b02c905c60ed8170911b161c80b48878302430a40bc42d102d220e35586b30e0122060ad81550b8121f6188864f0d1d21e674c85d70d6216f429991e5242121d6326868c90e7159490d486d82ee0494098852e90d30984132867a90cb1b3c4428341078e476242dc1930af521661dc93e4901f142c407485782864b6a42acf471c0a0b047b2484f909e336c3288ce0909f192c3268cd89097337c672864919c521267628e6b02fe35aa423c4d11a3105ce078803f00e61c943a981e30a7e05ca420c09b059920fe33491b0907b1b3c9ab483b804a4522415c4831e4e14640b18059258d20a6321863d104b0c0c33f426784ce2ebc4c585531841208e04590b28ff33a8c72e817f1a750e5678283951e250e361c691868fef07ac82647f3897213a23f8c04b07fa506c04f47e3a90617423ebc19d0d624fda3e9c46323c117ee03385fa832b065430147c5a232190a3c3c43f0f0d1eee0ad8c048f6f0c2438281cd09ba0f340d185aa8f4b07540f847a3830e44ea3d0c18526311e6e1e085c92072008c0b04797a31a10723c6c023006a058a3c4c0df03f91e1e24e85cd174d178e2f18787028605244b54787931e05045654413898a14fc20947858abe1f5c3ed87b30ede103406a80c703e11e0e2628537081a52042af47818b9a01e499484008ed3111488e90ad03151d6e0c3941920e244ea3a4c11f0e911d6626092528e8b073402c81ca8e83017402d81ce8473023411c473b8722488a38fc12703511c66083871380b202e2380d18d08411a06a0281fb1d7d199e19e86b68caf4b34663406d80da4e0c32b861d0c2e332232bd38319a6172c9c18b0a8c6f00e415982b906064d92310c5c7033917ee40b84c70e3d17de15482dc8be7326459b8c928b0b08f45aa455b8bae459c8f1454d8cba4192280c66322bd13260f583d288ef0c9414044759ef63d141ca8e90889308eca2b44178d7e315a1e0c037004a05821dfc143028e27321bdc37b0286051c4ea437b93f605045674367a6b60d9c2ad8c2086e3132c253848e86df51b4617436d812a1354076436b946e05045864367a6b631a21b2ce631c8605ec6b1430b86163f543438f6a86171a143448f6e860b193457142f385e626aa17fc3412485085610a82ff1c2e062468442ff830605f467f42f38a9a262a175c6ad0d6a0e0a149c46d0af9098e175887284b74c74415425988c635fa105c55523d907de1548642833b120c3214197895212c408580b6832b1acc355838082eb049c9e840dd81fe096a06bc0552309033e17e917680df04048c1406d97ae498c5ec8bea805319dc33f84d70c85004e07c87f8801311f48d84007800e00243b48d988013367c0038daf04b236440678ce7002636540bf800901de00a46cb90d90e4a42041788da101ae03841b5836304ae27442f088808053001c17282751b39004e00481131b3a001c1738da105ca21f46cc4007800e035412c8d910012) (ReplayFast.packedGroup 6 0x362a52ac6bf0d7a2b6a467c6d305e6266c36d86bf0d7a233a30bcfe30c2d2906909816287331b6c8ef86a116fa2c4c1cc8a548d3b016c02e81d08c3f3f8c57886db0d3a1afc3168a95051e290230bc6170c26187a30bcab50c2e2c02105cd250bbe05541054ecb86822a82115c22b0b26508a74ccc1508b1082e74c80270bae1ac4355820a952705ac0138b5d0ab60084779896515262d360aa853295273bcc0b580270ab600845ae896515263fe476585310a924b145a64a939da605ac0138a3f0ab600dc9628edf15253bce4cd86d305e62d32549c5df225609e42eb85df22561aac5494ef1952e0ee45514edf8a922d32769c99b0aba47b47698bd4943328640f589a49da7185c65d4ecb824a058402e85de9d632dcc14f4c239aca39140c28ebe89f313e427880ec93374b140b548cf98462b6c467899a9d0340e4909416b9d621c2c0b54b97a81e2e5a0b5ce8102d6183c65d860f02d626948f6855518c53ade19382a925810d361a68c849d2f4dcc26a8e909d2b1e6ca1d421b84361902748c5111e4d368e4b286b69a2b144435b4c6f83263faa601c9651be52abe23080550a6913ce27984fb01d925ee1e580ec92eb0a9416b486d878a03b236ac381070a0f148ba449189221a060598b9e8c3b057c74a44c99cc605fc6b140a7895e162c0538c9886c70d046d183aa84172264299416b9d621c2c0b58b7b06c605ac105897486c725ec0b5c16b278a05ac1b18c6f0c3a2f121b1c16b0aba477a0b5c6d310da1b541798aaf02d6265c1b183b30d0213245014681a55a3a5a1b1c99704ca1b441b18a0303d64f6c7488b2e86c709943688e911d2e2cbc32380e682d721b455786d305e61b542a486810aaa34541b18aaf0da60bcc2aa854902d6300a68ac2651a2a25c4742c3411d09345668a8c03a436267a557cc0318d521b68f68aae8d031b4c13286d11d621a048f6854905e63adc43683848d0312ac3698eb10da2099401386810a920bcc75b8381070a0ecc0bb80350042373ca0283d29d6f12ac13280271462370c03f80f508c20c9c067468189561b4c3688265004e3adc1d98ecb00fe370c1c293c1282605dc01a812503961a044f7856a944f14445134ecba09203d275bc2650da22d2690189c082d71654287826526721bbc32383b316925194202816b0a8d34562ca8d149d67137417e80ec9d633a0430c8c670c323fa44d44eab8d6a47946e14e9784ca1b4401386030d62220644085329d2b055c01d485b8a1e165442d4a458b2a29141c04e9384ca1b4419c838b1d260e120cac6d103293a4e0bb8125208d065617d82fd03293a461a09461075519d61e393108ce719d433980ec9d0f35b400e4a27944e44c223bc08108ed3a161d593c128c90d7e36783c706be219220cc4190ce62d22741c12507093a066308fe9134539e609381629ce712040cb4b9b82f22e6a55bd1f9156d2f1e244863c97732f1c2ca8bb89ce302d40e64e618c9636624fcc13913f1397e335866d01d91b1e1e386c727824e326cec70b1b39283e09c8a0e86bf355428d424792460dfa11ac53306be14542898247046a00ea72dc31f064a03b2729c6cd0cd21c1a5eccf951c063eac7d18e6917b23e226fcce531cb6126424b8df89cb73e0424e8dfa9ca737f47cc849b1f0539461718f049c9741540e74e3d8ade14d271dc15d1c3538a69e08af89b3b1c246ce4e259b860e126cece25179636744764e25909e3892713cb1f20562ada712c6dd17a5388e7f990670e0d2f5e5eb8ab69c3f043c0414e1da78230aa70bc15d10312f5e1128a6093d3050c4f444ad816e12b240dc81b17ad341e40d8d069993206c6644c999036326244cc81b113125ae40d896a92fb206c4be48819036220243cc81b10f11f1640d87c48f77206c3dd436d90360db22e0c81b0b81199e40d86668a03206c2804e0d9036425209ac81b026937de40d911493df206c4f74df390364c3a6f4c81b23c5378e40d94349583206c5604609903618222adc81b0ab5316e40d8c5a9bb3206c9a34dcf903649da19ec81b0679370e40d92ae94df206c53746f390361bca61dc81b1875370640d90fa9b6f206c9354db19036492a6d7c81b24b936b640d93c29b57206c87b4da9903646fa6d3c81b2025369640d916481db206c076403b903600ea4b2c81b1fc91b1e19d86c7078e48720a1c149028625926d1d3c1070536866ad91d4870f206c05a922b266a35fc1c381ce93f302d46bf81cf08c627e26cfc2250fc5367630c8bd09b3702d416e4d999f361a3a6cbd1e70db1365604b81c89b2718047fe883e9b230fd4a084d8990364fdc0d291f309060e943e28641202613e46c2c0a7095d2f9e1548be703ed360e0ce83a527ed0676241819d0c8216fc8a74d77a3e6377c3588d769af713742d44d77890606748cd858e841f2ed41078bda9adf206c64c924f007535b635b8d5b903644626acc66920c922ce40d88b29aab206c11886f30b8a33226a9c6690c0240648d84d51815230021f2c2a5016a35441f284b09aa3206c62d803b074a4eea6a7c16102ca04ac2964d4d874a06aa6a5c6d108492f6629f8bd8867f206c0ac833e9a93206c60082a9026a1902491c92302ed351e1ec83fc9a63142c292435f9a620d7a6a2c42f1da534de2b9848a9a631ad42994d2b8486474a690d07502e1347699b86b123e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x278a693cd271b0e11046a24ff7851232927f9c5b50c593fa60f5915c9fcb2e840168a5a9fc7183c82949b9990626e462a854f101f203c4dc42c981360b227efc0b300bd3f662df863f1fe2180a7e9c1171fa53d464dc8a3b15222e940f58f50992f26c461f8c97118228a27eac16926e5264e4d883f31325107e90b841f00722b327e9d39706593f3e0af8de29f8f291c01d48ad915a0a1a7e2cb4b051e2a227e1d19709513f06a2384b09f7f176425948ad915a0cb408b84b29f7726d44c489b11b8a264a7dcd18d20362392734cfa91d8606047344fb18346145c24485909f374a245ac4f89a5de16a2218c431281250327c0c61b0c2232da76fc6b51dbd36663068d989a0b02541ef836099a70d84629c5c50c6f18dc79f460798a6181c33b882901d62a62629cff1060e09b4321823508b5313e06f80e10cfd17562ea8c4c959b17147b3443785fa0cb2218cc53159a313a124c249086e334c7de84311f71092668282491f7610cc7db4cd3887a10ac7e24ccb89120fa263dcc7b1f0230fa626cb4b19a62e6466b91f119951c0e3818c4c99b331ec489925f19b10c0e32183030c793e061f783f3182531ee1f883f317f12c1e5998c7b14ed203e6418c55101e28ea309c613160d3dbe0f58b929ed718344db4f698d6233e44b2441f883e4bc490b80eb04353d9e964863c9a2300dc62848cf919e33ca322c4231a221912670d2a3277e33624b9c9b5134225cc4d889892536258a428c8510a49215e5478857136d333667092a319a52c06482829b0075184e58086130c3233327aac8cf1df13d4e32686ec98a31224a494857983a314442b8a369b7f0dbc6df4f51983e315442b8a3a9e9f338c60f8c551b8a335a7a6c2f31e9315ac797c5a51e5d3d1613089c096172c2c8a78d6e9e7f12043214f3d89aa190279ccf3919853cee0e384b09e7330d46058cb11b2232e279ad3bf13612c26584858c9e5f195c7d34e2187ea3142497ccf3125d36fe64e9283188d33ce6b48ec302fe39a24d2c9a30c1a2692467c8cf0c1a0d32467c8cf197533b677c8e6713512a661598f1090ab0d6c42a8a5e88732a6421c932f1b1910be6798ced085e36fc0038f2f03663882797ce2d085e38ba785d2651e153c269e0837e94fb26a427289868c8b4064322499da7ba122a4b7ca7d1521224e4ce89a10b2a26e2427c96f076b3c24427435b876a224a19ec33d06b53c262ae8f08925f48f47d549079df224bc4834f2b9e3a060c72e4bb19762439c0788dfc9e4b3c942f385e91f2d3c9678b85e51e45191693386449e2300a431f430386060aca785cbf71ffe00a42e2901a97ef18fc32080951ab52f8601b802502c50b3e1678bf697732ee45ea43b5a6fe2f82126c3b50499363621c8d8c97d32fa4785844d087e3572785cd6908823e22784c9ab0aa631a2783c53f1f2d3b7e35983e886b718741ad4bed9dbe3e125f0cbe117d93be66338cc50b2a322a77bc35906b601748044ef39f2e3c8c2f48fae9dbf35942178f9087330e646be4be99f46358c2238f8297bf0fcc93685ce91272f7c5f4480d91261554406491d868224146e145c1a47e17046f946d7a5a21b5a48bc917123a40aa125c16b20a508de7988237049627ba769c9f925050ede049808f076e0b6a61ec46d239241ac8e382ef187925d601c832712d625d2589c6bf16252da65b4941c9d3300745934e97843e04e47984a1d83d628726f4d017053d26460ad81551bd125b6740816286f725b41bd89909b5f3bc457b49e9828627a44e34da38f1236a25dbcd9d176d2e6e0808b9a93eb27d44e64cfb880e3e5263aca17288a2e2a439c87329210be60788c74832b0be40ca4c938206324a484c6c3121107ce08081f297bb36745ee4911811233ea404c3a112211eee29587ba8f0312dc404471580c21c52021c0430f0108e6033823890630ce44184c75809645fa3a4c1890e91237607f88dc80df0764037436f86de31d20f9c1d903e5362e37d88789583312c5604bab9b362eac6bf4d7d9f123e542148fa29ae302b49b54681804a1a026afce91091a05a474b4cd58d9a3352692c0b100bd33769d1827e99ab17046d144c781c6131a5cbc4d108b52df62b58fa887930f246d74b6da8ae055c3794b1382d61b62580ccd50c1e337256fc1cf25de341a33ec2d5245d100600d87b1080108d6268867c82bb057411a4adb82c227ba549d3bd0f8e03b22c2c0af0b09266e14f858e919f500c643432ba5620caa41dc4f5172e42121b0c361048208c441d436186b20d840ac833c90770cfc19e835a8db70cec80e91cb0751187e02e803a8c2f2cbc2aa89708a6313cc34d444f89ea421490d8e98876b0ed42278d71087e35f21cccd5f1ac610ec7c74245828225fa119c83b010505ae0b5917b02d64f5c0b58a93119e1c2c0138ff91602087c119824512ca2c4c1d983c70c2e14c42a48fe30731185e0b58b01048a009c56d8de90b761acc54988cf0c2e08cc4cd86cf024a187c895826d04f20e1230fc16b15262c0458983c71ff204e438583b3043e15245b683998732187c36d86870d7e2b7a589c02702d62a4c4678b01046609144b286cf15b61acc6f48d8b024a14ca56dc5d702d5266e2db84ab1805185e4cd816b1602087c56d8ff90aba185a580c5df02d52b6e3858a92919f05ac7fc88ce87330f441cc4ab5a782) (ReplayFast.packedGroup 6 0x3d440fd89ab14e20ebc1d588b92002096c14483b307d209b437688151cd2179c75344c787160d7c161901d048233ac118852919320cec26386cb1aaa069458444c78c3a0cf61af838b058640741208ceb046214a470d8157098e14a41c582c3203a0904675823119320cf424485911c36055c6b78177067611d491185d506be04e458593bd1e1209b413481fb13562fec8cb8a7119864004679881b12790d7e384870b06be187623a838b058640741218f3886bf0e2c1618e1b0676488c80e824102ae0d7a294c61d07160b0c80e85291c3608c4120833b244635142ea85a50d961c341218ef7107a07ec1368ced125e3d5473389a48c3b1c2429445d599d6055c4b28d5b13fd14a623a838b05860cec9118e1b027207ec4d588650b4a195c53890011d81107e136837e87d30fa46098a2905962a22161c38b058614a420f856d86721b2ca1985650ba9107e40c841f067215b4319861d28ae090c42246338ada206420f86ad10be2f84a2b821f0d56206420f86ad1e4e15b4955940f08c61ae423a82c3089204e442e81fb135629c466390010c6632c476386ed19721794913485f9e4e2dcc0b4858c90bb41147ea4633905a18cc1dc8f9b20d515b640c82c3083e515c1188241114a32646288f2728b2121c2d44529871614a4365920d083e0ce42b690470c3a515c422c24112d915b6294841f103210e428892931a222db2294c475108a15442b68ff9041e206409c8be108423edc2948857984a311c2038bb4908b310420f483d86723bdc1c2441f8716107c40c883d241a1b2c422896d004220c2422c2c3083e0e2c41e870d0d96206419c815702be4d5c12e945704da50cc0fd85651f7213f4126884517720d6ca0283970dd521162d286771a4e2ee41ad8ee6907b11d420f82c30892206405f813928ae090c4b986570b4a07ec5389001143e375c6638a85013622e4377935316d518ce6718ba107722d4a107cc7b041d107e1c582c3067220f420f86cb0bab3bdc1c2880d0705107e20f847505860e2c2248d2b107a206409c9457043e149c118833917c23bdc682826d10ad149e62683e9102a4efc293441f907a107c21cc5692865107e40c9457043e20f41c582c3089234ac23a85d5083e11d4224823106722f8477b856d1ea2215c7f8826d108a10e47778bc30c662f2242bc38506fe1aac81a8845933a3d9a2eac06d0baa20549138c4c907b11d41c582c308920ce440c815f02ae404c6ad883d0d961ae405f81390cae16940fd8cc7135629c48008dd7150a1bbc50f83b901362c9241ed2e10d6e09747b4482d905a335a413c25d04c22a623fbccd91b391e3604081188d47338466645279c4230721f4c5d30d4616bc2938c4686bb3f146674359956a00ea161c7090e160fa41ac83390d9e206430e856b05e611d409c8449017e26ac0fd838b17d60d741218a7120023abc6ea8e9d05862a1230ecd5f148e3a421f4c70910321b3c1ac833907d21e345f090110d6e3fe42e443e988ea0d6422487f7103204e4367838b0672055c0af883d04ba3ee430e8965148e0fa42dd870b12e62e748008a1f150a06fc04d8c1d182e2c941468c188fef251442288a110ba237c42f890a86b30ce438483591a561c2c1aec38b244611d44138857136e3bdc0fd82f30ad626ac8008a6704b60c5413b8eb486b30d641c5929323a2055c0af835c86b3474409c87f70e1634ac384838b244611d42a7882710ae36fc9df821f06b11fde8e88139071611d40ab815f06ba1c243fb49b787160d622a7cc6d1362325c2a78c3e90af215c4db4f35936e3cd44d94e198d0a18aa5bacb7f25422dd2680ce191a01209e4138ba290af28dc0f588569b2328bc3068a28917b22f46614b9d97462e647f28b9c94e340bc52d4a6794ce2a2c5388d91151122f65c9902d1509209e5cc8b9d16d636445ba47f7908a209c45088bd0fee242a817c9e316d625e496d502d935640048ae50218c7e19042e2848a95bf09bc16f4a7d863e0a9c53e833f090235fa53ecadf03a11f76a4780590bed199653e898088eb3fe423a44f38da2099433244159f86162a195c3c519d60cac279886d090a10548f0845b1b4e1f7222ec56b08b9405e367883d20724b8231bd0130c6d3c2678483aa9fb318e434d44c7898e35bc33085a89a0b15ac895845d159a34145f04ccb8a0218fa5e3c86d07552ad664c8cca901b09841e646379ab618dc01d47c5807612243e244c797ee024c6ad8bc7007511d67498ab51fb205ac1c590170122024c675880d098e11d280bd457048208c47ec8d8d12ca5092585c3a51615404e2638cf902ee3bba55ac38b06721b3c6c68fd902d6404ca2b823104822ad497086b70a2a405a55ac6cf207217241f18ab526ad404e7ec838b1b1a1b3c2a4816b0672515c1188241202600bc9ab90179f722ad2809c33906ba25940ab852e9e8b33ac7d8836098a308c464c8c510de536366148fd8956b15241368d8d08ba367236dcf450db50d763678d5b0d6e4b8412e896486071b3c44283c71569067619c882b09060d7411883030d621aac9fb91f3234a0674777425184a240262d785f086bf4074675833906bd401e3268a829fb305ac36e419da8520672669cc4319a519a636686691fb139ce675815f1ce61872800c1eb143d3dbe7b78a1e9b0f0abc0764d458e3e2bf24bcc9791ede)) (q (ReplayFast.packedGroup 6 0x8ae6c683910c2605aca0e8139240e1b6436e869f0d7e056430b822b028231bc4ca43918c2605ac578861d02d61b6436e869f0d7e152490d8a9515aa0e447f5461d8c3a4b4a309c6131b1a05ac32246678b7e37ca319c16b1b2e0fd48b846138c2605ac31986d90dba152490d8d9314a91916a0e8a0f0db918de78790530db21afc53c46339b2e187636c83f50d7e2b12309c16b193d181e2b98ffc8bf7089416345f38b5e08942e845e78d124eda23ac5cb08e900c601889748bbb171479f45d58a2614b22e4c1550f7512460128490814f036c053459f81ce44c22b6c42d0bf515560808ce88aa30f6c3c0454f8d9e518a1f2c09307c914a66c48d831aed010e22380428a4f19d45f84525a91e1f740108025240e131c35981a923f5131e0fb8c77091512b615491d51cbe3c4223ac3f507e22eda22ec0f719dd112663c83aa887303ac1e644318d62264429944158042056c72543e98bba2644798439195aa064c4e5438d82921b5a1c5cbd509ca303218cc2e7079e0c621b3ca6f09650cf619e86b6856f0adc60d8e2286c31bec6ad433d843a25920afc15f15090cee8aa81bc8617485c97886408607503c516864084b71d048f441bd8ce219bc076415d837a0572126c05b0cf909062368c08845708ac4aa423189064fdc2c786b10df24cda115c5551405057e4b0855514e905666328555134d055e61a83f51815054e30d8bde825704949ab40e79d26039c1c8815919d60cec80e8e1b0e761b2c363812b1c760d840a9833c8257039c0ac86c70d960e4480e824104620cec39d8e1b19d608ac0958d450716326423f825b0b1504ae0ab80e70e1a056436386cb0722386c80e824106761cec675920d045620f421c88311dee290473c81fb04c209a4136812b075e4fdc81b85a514de33b40af830b0499057e467923c82af039c1c8815902ae386a0acc0e707224834115815f08922a0438686cb10320e3409c8159043e08c46218cd306c21c2437186770a920cac12684311a621494286891f0be64efc62c424d8b4a3ebc7aa8fac82bf0d9c0ab830301ce0e442b6843882af039c365833908920e44115815702be4d5c12e824c8717039c9068231048232642e4866686df1594a1943678b3e039a181c70901cf039c1c5904708920cec675822b06060d9c1b0801d26ca12043308695095e07140558bc686cf0e2c073844906061c2c1159457048208c4823833b19d60d9c6a290251932049c459847f08290d9e1c583030456039c22494570462411c73982f308ea1c2c12081630ad639e409593f71e5d0c0e073945706760c0c387425b97f6465c256423b85522fca0cec0ab0961039e0ce822b01ce11d411d844907162064a2b813902b2054c118863718860bcc1b0825b0657326423f85910b1607148cb84ae84b721441958c548477039c40c81530d9e0ce40ac9457046208ec7fc838b202e09b4385819d05e62df47dc845d00d908ee073822b04760e2c669423b988608ec6b880b5242a29f46cd419d9c2e039e073819d089211d412d881902720bcc5a1880f06562e4c1dc85251a621a9c583425b81ce06741c5822b08ea2064179882b1e910926203898481cf067411594570462090440c81571602067422480e7045620ec1c58475076a15bc7974243a7622fba073c19d08ea09242249457043e090c4258b9d04b6313435186131172039a124c22b033a112423a881906ce3fe409c882b198609244dc8dbf26421934449896f15062dd21b3c22b071611240ab815f0c6e08c4a2b419d8e1606721afca4709610676224819c84b72d445a593bf16ad06763678339071608ac23a9457043e08c4121824104b60d7c0ce89050b9224ac664435f8a9e330c1248f35244e28bc6238c9d06de230212dc22b28ae090411886cf06720e2c8238157049b065c37d8fc68493153c6c8860d188e32741b788c1136508ae1c5824d045633ac19d901d1c3638ec1b0922302a6096c12486cb067b463452386cb0e1a4d5c00e826d0b8a1b8c2b48829172e18f212dc38b04560cec911824d003a0e2c124824d045638ec23a8f451e990926115833b07160c0c80e422b849a0e2c12d83391032054c11586cb26ae09841e690d1070508ae126825b1c2e3fe4124847528ae087c7dd82311032056409c83671e9e310c19e8c99196232e4381822b0ecd0cf67a7885106572cb437a425b8e1209341c5825b047649e4385847527ae3ce2161c0db0105096e3848249049a0e2c19c8ff91032385ca2b815902a608c412d86cf202e3ee4136845c84b70934a2b821f08ea385c124838b06721b3c5f58ff9041e15442b88f4b0fee0d72124c24d071611d412d82c308920ce47fc881928ae04e40ac81530462404c6ad836104921c3456682f30912214461a4249843e04e412485270d96291c7dc86070c79092627e85690c8a0924a198bd285871c2c695825b08ea1c2479c425b9c2e0936161838b203a0cec911825b204a090470d8e7907160b0c80e8ceb0a520cec911825b204a0694379835f1c36434436d824d0e1a0cac620424d85860e2c294901d19d60cec9119025034a1bcc1af89cf0462386c33b870f0d963f3c1c2918d148e1594136826909fa09341ad8df91eca29945ad83151751096e1c5835f098e1c34161901d04860cf423a833b2446386c09c8241043e3bdc73c856b05e6) (q (ReplayFast.packedGroup 6 0x25aa413c1fb19e60a1c192871312a231d44a1817f0f0f34cc2e68d5c8ecf07ec2d2884f177231d47d58f871cce1734092896b1dfd017e0fd84fd00be224c4d98fdb0732260202fc4fd17d2017a21bc39913290cb627e85a514160d947998bb91df2241c1c5425b8a22049c9098a031a32261211dc265085e098412e943304b608ec195c27105d709b4a4b425b8ad210bc365838702b6055401d9335214a0caa11dc265085e50cc2b486cb04c2242c12d852b05d6465c868832d12d60d5c5018383079a516411d432d84ca09841438d71108e38344b0805905a205843208a0285d7242c21786cb096601640b093fb1b8604949098a0323f60f34777425b84ca10bca19856904ba096c11e89ee84b7099412e842f286615a405f8fdf12c902fe299856880bf07ec2d2884f1772359c72381851301004e132842f04ba228c02f84fd286615a4009827104da4be405f807d2046056c0aa852b039a020c9e080e117f6313c21189cb04b60d64293850705d63e0442a42eb94fe343c776425b8d960bfc7439054817f4be413682710ad213f405f83c1282e14ac02a842127f6020c40a8bfb13963d5412d40bf83f64be4136842f0d9613f490385330b4a213c35a8c750e0202fc5dc8fab04b73bfc7008f870f0e3e8205fcd7d136e184430d8a1912ed004e132842f286615a428e86cb09fa098412e80bf04b61f740ad81550a560a1c01d8be9200a10dc19683d7114203840848bfb0846073400982eb06b60d6417f8d6c85d735ac781884900863e2a12dc26504c209743b38e1d12e625d412d82eb104e007205fc265085e50cc2b484fd04c209740fd88ad0fba0f0405f852b050e10845f4832d14be43445fd801312a231d455d8aac92a33a6c6e68eb90f0e3af2456c1fb04ca10bca1985690d9613f412e920717d214cc50589950d623f6c4ce837906c5228e1328709085d01f6a0981d080bf017c97c8fbf00be4be4132842f286615a412e89ef096601f44b0484f9d863d54760405f84ca10bca19856904c2097402f884f0fba0a1c196811720a1213e365826504c21d9c4b98533003a30ac1b188278d620e9478842159c8a38744e78e65042a076c0ea81e11d1e3afc7bc81a31e6d10be2b7884e80bf098412e805f0fba22b202fc6cb04ca242c21081fb04c2097402f8533144e4ee435885a5173e209c7888363074a228c4178fdb247a10bc4ab89510c363eaa02fc26104ba0a1c196810900bd283e0ad8d249417169427e8665247a3e82502c4d10cfd280e1a2903a93ef395c66e405f80be27ba4f3c16b1f51273e2d28fa7247a2e3c0a38c27186d258ea37896291831ab446042159cca359410a8e452492047493f49cb9ec63c0470182c517b126e678b84c51e3d228e4518176936f390c71f84291c8126562d2867706b62ee47d649838dd62652483cef909ca241a195c0b51afe0cac0e682ff148d25be059896e92b725ac16c442f92b610bc4c149b3a2ae503c21083e10b15269ea078e750951269610f91d2933b2a644139397050926566718fb31fe6337a4c8c8830bad26164498eef101a249a4bac191049d25ce3658a270dea093c9dc841492df13e4259496da72e3c2a095c6d10255096612c862a92c33f0427e4955878218d2256c341239e20648fd83c5127a12b41928d50928b099447b493d8b8a067c6ad896b015e17da497c26501ce1fdc928941505051e36056878c923f248c81c817692170f049d748518da2039c37a884510a22b6c3fb89ee908b1b4437a82650ade1754422896500761fdc29749058ade0ed47eb48b991721bba1a9c34306a523de91289c091bf056c90348cf844a3f72432c26510ca4f0458488cd8d96230635886b525c122ce43288a1a1a23872449d3c1102921961328a4b140a0dfc4c78a308cdb481c28891e502aa0cac01d4359a40e056c0aa8d5b06b1091e36582650b7e180c33692e106820f34123485fa3ca3762429c5d51b9e056c29a485184ca1b44010807f26ae0a0c35a81908fef0d1409287f6908b008429686b526ad20f65308611151520c61a091ce90574064258482985aa0a0a21bcc4f086d20661a083c7239d00c6018803a86a708bc1a942438486337a40ac5111611203e36291128fef099450247dd80ba093a10dc47d04351eee36783c706c504ae0958a048b830d042e0478197ee190c26b8df68ecf0a0c1438261065a4014a3347418d3212ba015c2a500551cee05784148e0702bc11e807f02b6017a37ac035068609749ab46f38a5a27dc29a46db890212a236bd0e100f51b1e127821122711ae60cf83ae8d471724319c4810075187686588e0846308c431986b10c3908c60d182308d3f13dc828467d8a221684466467188fa134425446458c8a020a337c9651ad9191608890508c6f03b4537904a8c67120c61c461da66e35ec6ef4613824a1562294d02b10a6416a1e4c2a90bee02cc05685dd011e30ec56083c9037a11f432044178f7e4492115c48303ee2f9c3588528827b05ac4dd85df18c2039c09e8d8d02d619140b589bb157905668e789e726c504f60738d8d045604f40b58617283a04e4903861302d60f1c1a086d90dba0eac34f841715b2056230bc16b072331cc36e413d845605ac3198c9f02d6414c1c98f0f259650746cb822902720fac90386370a4a1b6435f8a0b11ee31f462f813d1879) (ReplayFast.packedGroup 6 0x271c06f8a0b0f7e01bc0308001001a34ec0878f0d14323c6424c845d08e60af416282c10c4e3bac8e58f049433018469d80812031282e4e389791e3603bc501c7cb13d3139c4f3c49d1e29279678e89cf887a3c524e5ce39130a3c624e3c9791e363c8421f8f14936f1cf44d9c1d303aa267673f8995a78239724c9c4471e4126160d781b31cfe049c9a849798222045c14248c583b2075c78f88c51e2525de69d8ea312eb23a44b9c7f9030a255a4b6c7f912af434471c49519efe38e212cc5b104b1253e33b8fae839f073c1448b4e929b068c68c49458e1221961c78864846308c400e425f845e097a483c5bf14490f061e089a891ef19fc19d867a91af29640df48cd815251d441c48c3a16a087c1e8944f228122ce84693d3245522b60f3852891470a8416d488f94de4cd23e2c1a50f89215e9e7862c848b3eb47838e6a828709144e38143155109164f4824513c921562c393f090a30f6c24d875911ae027a427c4cf01d92126579860d15d92116011943c907b022c8b747b7a6961eda413c405104e09c413b8f251e023c8462e8fae904f35ac2f28d688fef1a14274476d8eda1d8409181990fe715cc2d2477d8076370c598476782b625921cbc38f0d960d8a009c76716be0e5c5e28013177a1df45e08fb50e122f0a3bec3970e162f121cbc013177a0e5c3288bbf0efa45ec5dd439780260e5c587877d177645ec3fb87f31632209c5e0883d17861b2c372877d1776004c33b838f0a3608fc781483d802632045de48278e1a092c5e147f78fee087c3be8bbb23a62efc0098ff317791fde3f98b1900260e5c14486ed076648b23f9c013072e0ee4376877d1776004c5de8651177e16e62dc93eb21691df60098bbd0b9636745e283970efa2c645af8fe317861fcc3868bc08fe70ee47a9477d8efa2efc00985cb1b3a2f147658bbc8efb004c2e58d9d178a0e5c5de877d21762f0a3bec70d0b9636745e28b5f00262ef45e0860d0c9a2a0c52e8013177a172c6ce8bc5121e19161d988308027191436992c51b3a230c073838f00251d9e0738aaa8cdb0e3c19b4645a58a36745e2864517822eec96c8bc28c8b4b145dd870d1786172c6ce824b178918161c7807c8587007c16145c18db2414c35e8be48b0b0aa45a2432386462a7a2aec11d260d149e35586b3253a3bba291cab3143d1216033808d097e1cfa23ac2e5268910de30683fe885f07440e681272829106e50c8b8c878328745c843999a1a17021bbcd611ace15d468f435981be07fc0e8432d803a395a195c21101ce093a18fd2a3043e2eaa18dd1fb0d6607da175c6491b310b5634685230c55042e085870b0a050aee24e90030acd09f625b849721c5096e21487f284af040c83190e9057a125444542498746490a123c7530f6614fc2628605264908ee022807528e603e47524215989e07fa107cd9d17ba11d45d64173a2e607420a9d2ef273d02fe7198d2902f6395204ec955084101f610a80131b3a027438587090ade0ed405f884500fa1fdc5a3941517da4524934407d9b3a01f47c28bed24d2264c266939f184502fe0fd8ebf10a231d466181531869027600987090e1610ba02fc7090add004e00980bf00be178480683b51e3a3cbc460809d0fee223c0d784a302ce494428f8f85007a3bf46ff820f092a05cca0a8d6482e7095c07894770ef9027680683b51e5e482c72288b3129d017e05f8013013a04e40b983b500be3cbc46089b30a4e14b47c2820f1c4e2fb402a864482e702fca19412b878205846e18e82813b50cc1da8f2f013a26cc7c840bf802615bc2b486cb0e1a02fc1238945057604ac359894d146229b420d9440817f004c2b786cb0ad205cc05f807d00aa0554041935701be0d04124407da5f201f205fc1730ade1b2c00980bf282e01541e08e2482e7004c2b788cd04b61b2c37a870d0ad208ec15d827d02b6055401d93570d660d0476f82d5112619b41ac848506fe13f433b83cd0b524b541cc831f26e60d6c0ff8f61038a35ac7cb8e6b109205cc70242d5850a0a0c19282d512da258421b42bb919a14ca11dc0130ade1b2c11d83c104fa0a0c4b583571d0509f636586f50fba09f447b90d11f9a432205fc0bf0add096e441842313fe03ac124c3cd11ed08ee2b78013017f233405f401380260856369856f0aba279a009c0130e16004c11d832705d61c342b783b5064e3d7c15e8f2f0d060994130825d1aca03ec10a805f0b0a26cc64c8527079a3de4173831b0f2a42ac7c28bed008a01da02fc3b50ade017c1e084211f210856797920b1c8a08544a7423b80261c341da856f04ca08ec138826d25f23ea49ca883d151108ee009870d076a15bc797826504ba08ea04ed20b1c8a027442b423b876a15bc4d98f9100be214c42b809d1c8a1f7477e8bed17ae2f6a04ecab71606101ca34405f876a15bc0fd8ebf12f231a480082491431004e132842f00261c241958265085e50cc2b486cb047613f415e826104ba017c0d7825b0a56056c0aa8be9013a224c4d983590a4e19dc15d835b079a35ac7a38f971cd63e947be8f8b008a03f404582ed09720784873409d89fa16945058995177235b46b38f871f420ddc02280fd00ee399c39387190e660274700425b84ca10bca1985691c3a481c196405f885e50cc2b486cb09fa017c1e08be913021d9c449882704b6)))) (q (q (ReplayFast.packedGroup 6 0x3600189c712f23c6c0948ea3065a3c540698d3b057e08ec02287250e4e1d7c399810f1cfe00348a58fd1082e3772006c2bb0019043e78a89c712f204a406982bf1a7608ec39287bf021e000c78d813303524d440f742bb9e2a271c4bc812901a60afc69d823b0e4a1efc0878ea300063c6c0d982bb1cfe3c6409981a908bb15cc9b7441782123c341e790291e2615cc1ba819902463972087c1af1e2a25e478d810f1a760afc8c0800c821f06bc78a800302523a8c19689c712f23c6c077810f020a3c346ee849d22961cdc39c87710faa1e3c79187b7219e3c4a196c1d703aa3c4c1ba8e5c857706dc15d42bf8252000c35986af12461fe2094c1291e2905b6384856a8253036c07080df1b6e3c346d48ddd021a34ec00186af0d6a271c4bc8f1b01de127415f8e7f02da460440581b5057a0b1471c8eeb0252017444c859f07ae172c996416d81be03846d48ddd021a34ec06d8db71e1a000c35986af0d6a248c72e817b1c7240a4094816d057a0b141608eeb1e0a084c44c835705663ec4196416d92f23c6c24e816c857f037c0708da91bba25e478d849d01b636dc786810d1a7606243fa87310f7e40a42ff81ef8ae607ba0c4c0030d661abc35a80df057a0b040c441efa6de3c620c4c3a71e09046669d89c721b5000e006855501b6038406f80031d4636dc78681ef1a76046478e89c712f23c6c0c488e910161cbc15e82c505821f547758f050eee472c79186390c3a12dc78c418983de34ec08c8f1d1e5606244ab40039e2a07bc69d81191e3a00fc4e3818b0e5e1f54393873312f23c6c001849d229609f47bf89ca8577261471c41ef8006034e4e389791e3603bc082810d1bba3a8c78a849d01a606bc0db81b31c7239fc4c2871f1e3215cc25b841726dd034e0828ddd12f23c6c78a849d021e3c344e380ef22961ce43ea80d309d9066e38f8e7e8233000c4bc8f1b01de0afc78b80670972187c6ee8119021e04347868ea31e2a1274025819b1e263c84345825b0f9e1f3485187c10e66159c32c8f250ae6200a0cdc10d1d46043c7868087138e25e478d80ef05ce075c06990e88233187c69d8ddd138e2874001861f01b6038406f82bf1e2e04647518db71e1a1f3c4bc8f1b057e3c5c25c89c708b904666ee8d3b007e25e44e381e7057604642c187350ec61dbc3e1830d11d21c9404389791e3612e403380ef205215cc32c84991e32161c73f81b303a607bc0cd90a10fd919660778f7f013e23f44e5461f938e04140838d3b1d46160c86d89791e36000c15f81071d46042478680e10e4a1cb43f387990c3e3c8484c8f130b521b943828f231e4a196230fc1091e1a25e40698f1a8b073a8c4b98d3a857f0afc006c00d1bb90afe07080031e423c544e389791e3603bc24e82bf1e1a044c0878d3b0b06197c791861f281e239478c86ff100e1a0c7ff465f897a1fda30fc0030bf22fec38283808b073a8c3e787cd21561ccc4b68950857f000c78a89791e3612740708f21138e0c34345861f08aa34ec30e85a3057e12f478c8f23281e160c8c9461fa2ae1e5c5e885f90d3518764e389791e3603bc79088e10d1649320b6c9c70c3a1fd2001cf1f00063c5c0068ddd02da3a8c0868d3b007e25e478d84bb138e4bec2aac97913ce3c6a0b6c08700ce25e478d84bb138e03bc0ec816d0aaa1cfc15d8d3b021e034c786416d82da25e478d84bb138e187c69d810f1e1a0b9c1718f131e0a22543e787cd21461f04399865f1e320f7424c92b30eb211c429f8e7f0ae639741d281ac8cbf25e478d80ef01be18e44f38d731dd608448e5865f057a0e9450580a28c3f25e478d84bb138e03bc15d87cf13d10aee03881e7138e25d20b6cf2302da3c340878d3b02263a8c03389c712f23c6c30f82bb21ba1f3c4bad0ab12e90aee4bc8f1b0976271c077864f05763c5230fcea3010e25e478d89c700de1c944bb416d810e019c4bc8f1b0976271c07782e919261f2c3f68baf03c62672069c68b1e41003608481050509000e4bc8f1b1e3e12ec0018ddd020a042469d8f0d112a1f3c855816c80073c7c4bc8f1b0976271c00187350e7242ac3ea88951e1a044c0878ea31a7623a44b681851c71000e78f8003001a3c641ef80db01a634ec087810d1e1a3a8c17482e31e463c145f18639092a30546b98f7f1dd638e4a2c82110c3d034e06989791e3612ec4e380ef144e3c340898ea3143238e40c281b70e5223a2513c9c7112a1f3c50ed0ab11c128664bc8f1b0976271c077896d0e5e1f544f44a0b836639fa4b6c071138e2864474400d92f23c6c25d89c7001a1f3c3e690ab0f821ccc5058f0d0212044c0878ddd1d4634ec24c8f7f12da23a250cd0d10ff1282e4bc8f1b05ce0b8c7898f051416377478a936f229615cc2ba81af1a9a39fa505c9c7020a041c69d8ea3120601cc4b6416d82da3c52006c9c712f23c6c07784e709323774084845d1e19000e4bc8f1b1e3e12ec4e3800d1bba041408481071e1a117469d80611d4625e478d84bb138e03bc3e58003175e1fe4501d3c11cfd000e03087cf0f9642ac037800300e922564e3897908ba3c6a006c9791e363c7c25d89c701de021c0068e5d00c6078c3f68a02801b25e478d8f1f0976271c07780e101be036c0068ea3021a256469d8f0d007e01dc39787d508bb2254790400d810e25e478d8f1f0976) (ReplayFast.packedGroup 6 0x42c77582771e1a1a2c38589a8821717342e1896280bf000428e80431e3614ac78a805f021612540fa8d3b01ae3c8478b82570ace3c9402485650416086484284d711d61c2c124823a84af0f643da90a30e421f3c9b48eeb04ee3c34081868b04b5086610c89af1361082e10593d7170108663078f6a83eb07d402480fd008a51cc393872f0e421f546a383fd08063c5c1eb83db1e323c8404a940f0cbe17347918eeb232a17e444c405f8432125402f421980863c6c78a81f50a3a01240008a231a760114a3987270e42351c1fe8f1707b6081e80c8f1883eb000421484411e2e035c69d410b821605ee0248996821715240218f1b0092017c2b2810b23be2622085cf1502163c5c25c80670aca109c0248001093a3774047871900b21c4c05d8ea3035e07140aa8e7f0112074c0fa8d3b02f63c844be82771dd617340b589b083eb074c08080490e5251ca085c5651e2a14ac79080270216127424b8ddd1e3201641ef93ef0cce503a085c04902d6262202fc0431e3601242b7870d0cc9010e00081f51e2a08640219145253e3c7c8f0810b116e4afc02f8bb882173c7c78b8f1d085614dc0094043840e3c5410c8f1907b607d428e8049116e159469d8f2100863bac12b810b22f60aca085cf19009205ac4c489b5093611b46ee89a123c2168408542b39e423c6438593a9181e0a1424d824d1bb9095e11d919723c109264498e5d0a7e16a478f421984323c7402481f50002132c27f8f210aca05ac4d5423b8092169491e8f1e843307d4265854924364dc4296421382d632e2108c1711cfd07d624a81f51d46081c28e88b71a763c544c980f90422011402480750e4e1c846a383fd1e2e0f5c8a44211808a0124213845100ea3c5c104c7270e42351a0fac4950a3a01240fa84271e2a1bec8688e5d040e115c2288d3b1e423c5c0228d470f521ec43d982470e5e205c78f89031e4618247864207918214b20fac5d903ea39dc9cf41f589963cec813415382a638f42b841538e1a054a0f9c24d050507be751800103fd01260008049036707fc75141a79b5a0a120cdc70d17a1062617e84d722e9061e07b86bb013d04ae21f8f2080071ec40014109897a12ec79186091e3d012600080491a76042472e818102f23c7471c80d700aa22dc78b8f151e360f6421484b901ce04040958e7f030e37740d98118830f042472e81791c72012469d80550002060478e8f15116e3c6c06b8f1707b210a40738101025639fc0918089097207540318167030e04bc0bd9100830f042472e81791c72012469d80550002060478e8f15116e3c6c06b8f1707b210a40738101025639fc09180891e42018c13b8eeb00a24da43d487b30e2223ac2b3820704121b1429e86a882cf3c84000849501760af40bd827724de059c7758f0507ea0fdc102877482f73c84786827f0d16095c1698e5082cf09dc9378eeb1e0a01442e68205080104be0448f211e1a09fc345825709d20b9c17187cd1e263c143b0821105a644cc81a412b824e05840b381af038a14746ee8129893a1fc2084d3c1009234ec8688e39030e028c78e41059e2e019c25c800102d6034c6d3881b1e2641fc78240d39e2e3c8c79292370d0a1892051c00102ee008404184551e2e019c22b8f1b097204047908427026200dc01780351e2a39fc71c811f0362074c04481e7023237740518f1306fa034c786827f0d16095c17182e91e0a3c8c169903681a73c840738f151c7209dc77585cd039614cc2ef8968814702241d9936120fe3c3478282f705a2522c62d82b28143039c0b2404980e2079c4b9400d81ce059a001c72f11c1000606d80030d5e028475180011bba041469d80d3035e00340c28e3906720164095400d800237740828d3b00c20424786800d1e3e028475181d912f23c6c09784bb0006271c07780a31e0a012415e90db06321c94395872f1e261dc43ea824903ea437473f8311175d028e03081d909762b2c85590da809300046ee81051a7601840848f0d001a3c7c0508ea303b225e478d84bb00061acc35786b501de037c10c82b3074e0e8473f8f1301120f3c83d4001801a3c7c0508ea312f23c6c25d89c701de021c2aa84e70f9a1f2c3e887330ee204a40f9809f0002012401f806f1dd634ec13b8f0d061e028a094c1291c720284751812f035e06cc0cd412992f23c6c0068f1f01423a8c25d89c701de06dc09440a1801a3c7c00180e101be36a40898ddd1e1a028471c817b0ec6069c15e82c103123c1473f81df04320acc0da811f2265069e0bd873501be03846d48ddd12f23c6c8ce8f1482f7028471c80df01c236a46ee810d1a76000c4e390ab11d205ec0878e5c814304bc0068f1f116a39fc0ef80030142084c06f80e11b523774043810d1a7600fc0898f0d12f23c6c0068f1f0976271c4708bb10e4e0b9c17482e30e663c4c7918f0510120e841598639057a344c78c40a181be03846d48ddd021a34ec01f81131e1a25e478d89c701de3bac47082c50e4e1ccc4f380a0825f003400186b50b1a034c0d7800302660d040d340d381a637744bc8f1b001a3c7c25d89c701de04a678a8119893a28ac8a5410f825e05da069c9791e36003478f84bb000603bc0828109020e34ec7868ea300c2034c1ba8f13079e0b9c0f9876b175e280a069c1071d4604140778e5d0ff21e943b790ab0231)) (q (ReplayFast.packedGroup 6 0x43bc023426788c60be40068e391e3a012407981d9036e011c0f8876f1e2a428c468826685f334ec078816283e7129c80c84531a7603ec0f98f0c82c73c7478c800d1c7234ec020804905f23c6c22580750e4a1ecc78a88d102c63c5a196c7b31e32012426984d71e2e3c8c29b8685082217ac36c856085f33c740068e391a760104024800109960be427f842700ea1c943d98f1d001a38e40248f150a42234478b8ffd2416262a17cc00d1c7201040248001092a129c6ee8f15088a05ec0d781b7030f07f47514129823e280a023cf1b1e2a04ac78d8f1522961cd43a58049230234ec0068e39008e0be478e81290a3a0c240a681871e2e11542b44187a2961cd43d690a30e6212740438067030e0f642b383ff0e220c6611193be8613003471c811d023e2672094d14b0e6a1d2c07b80470252005c0a742f9a2961cd43a580f70a4244ec00b8128830f12e424e8429030d0bde0068e391cfe06d469d80f10092000478a91810e923c6c78e84cb19e2140c78b92bf07b223a479087250f6604dc34a8f22858b003471c8b2b0eaa1ccc7bf849b1e290aee25382bb1bba1cd4399808701e61d2c17b8e7f11760b1217bc00d1c72115c02491531ba10b161628587201d0b1678b806700023c7c4dc81d90e7a0b8470642c18996000416282c11a750b161628f170996003471c8049000201c403987250e561ecc3b882f7035e06dc6ee80b9235e4e2c0128587257e123478f82471cba469470682a915d50bde0008f151e42205c79188c505563832039c00d00e638e2162c00d1c7201241628d3b008203e417b876f21564afc03a42f7858a34ec07c800d1c7239fc0e981b1009207c2162c4cb00020b0622b84fe857f003471c81b1023e012478e913b1e290aee0068e39092a129c7bf8ddc8567000470684cb001a38e43b1911b05663c346e082fb07290ace0e9804901fe07c2155c04905fa0c2478682491e2509f63a48f1484cf22ec78b424981fe441211dc8d1055644ea10cc53f1329084600084d11b6105b60248001088251cc07e81b30e5e3c643ea8095281e438c27584951e4205b49f741f5832a0a120d9d47321c209f20b8c4d9281e21842c393a90b5505b63428e5f1e45058e23081f481a73c7402fc4431e41010e022818a801b0124021805f084e034c78a8163043206bc0b68495094e3774025817b1a7622dc229800d1e3a3c8478b8e5d07b214ec0d9809f0e6a1cc48518757048e48dc0b88f1f1e4639fc37c93668367017c0698049084e08640d7816d092a058c2538ddd1e2a012c0bd8d3b08a63c5c45b8f1d0086003472e853b018e03cc97f8ea30f72070480f821082f723a4078917c82db034c0b184cb0002140c021816d02f63c720b6c8b71ced058e78a805f084e010c78c816d024a003469d8f210366058c02c805d047637720d9cf15008605b40068d3b008a3c6402f8427009206bc0d98ddd11d203c424d917c836705b4092804301ce147a0b6ce5d1e323c5402f84271e4205b478e81b300b2015402e8ddd1a7608ee77585cd265505b678a80d300be012445b84511a763c5c25f8aa501a6017c2288f17008614fc78f84cf02da16a2105c7ed040f0b8407641b39cba034c02f8043036614e429d8f1f1e2e133c22982070a922f84179900d0849081e69d85491e323c540218049035e0be46ee81c505e640542ed86e28367397478c8f1501a6017c21380490366114c78b92b30f6a1ee4399901f02e239fc10381af038207147518ddd009603cc6a142078092017c21380d308a63c5c95987b9203e05c473f80431cf106ce72e8f191e2a017c2138043009234ec02281b303f21c943a981711cf239fa0fccd3b009201e20d9cf15008a017c2138049035e0be46ee81c7038a3a8c73f8d21031505ee38682f281a7034c78a41198202012436b40d381a63c7478d805f084e010c02481b31e3e12ec0bd8ea3023239740068d3b28e61da439781af0faa0924871411983b2040425d80490a7207e42cd8573023239fc0918ba7110e1d740d787d50492139a08cc127035206bc0e281191bb907e608080490f561f943e8877309ce082c3d2417b83663c7c0698f1d1e3607e472e853902f507e60218001001a07e20d9c001047606ca0fccd3b040e07e211dc0d300be010c11d8e5d08c200360928055001908ee11d8d3b03aa034c78e8f1b008601240738165282a06bc09394191cfe1db438482f284773c6c0808043009251cc39587710f4a06bc050420b835e092206bc4d90bfe3c6422e85a281a73c6c02f842700860124000820b1d463c5411d8d3b01ae3c5c79080e707b2009c0b29415035e049472e82671e3e15ac36980d31b4e4892133c101048e1dac3d2423b84760862124c001092a12743898ddc8477012478a94730e561dc47518101035e46046ee81c51cfe074c0f8421980860282105cf1b1e2a017c21380430002082c69d80d71e2e3c8407383d9097205940d781c71bba012c24e914b030e095c39a85670f5a10da105c1fb040f01240d781c723023772085d0ab21a63c8202fc05f0086099c78e405f8ad2010e02480431e36017c78e810b139e26020fac04928e61cbc3ea827d040d042e02f804302163c6c0248f15243611647fe8f19092e261a085cf2100be3c740218f1b009214b490d921f155e1ab411d8f1508c21b8c0738d4f266a) (q (ReplayFast.packedGroup 6 0x2ec78b84d3281e030c72e8f151a7651cc8558f1b1a7603f40308001034e3c4c0f082850212370446d8f04818707d48ba40bb80923c540418d3b28e61cbc3ea87250f6642ac07e806100de37740008567017639740bb93c1004239fc04480c303be077478f8f1309aa0db41e585a8818712e478a809500021cfc17080ed09ae3c8c41e864f05d23c1412d8f0d092a49ba05dc4b90612012478a80831a7651cc3928753215603f40308001264a3c7c2ff836d1cfe0b8404481db0e7d020e0378ddd1e2a006404a800100a6020c21384551e2e3c8403383d9097202ec12b8309081e3c9426b8df701863c4c3a980fb1e1a040c34582e7276e0af497387231cfe06bc0ee812e81f7025402480010312182472e93251e3d030e1ec800d1c72013c3d487cb26d20ffc775860d04ee096c0818f0c81770064000806f1bba014c04184551e2e12e478a83d900ce3c842138095001a38e424a80b9113a06bc73f8089023e059c06181df020a3c7a037c019001a38e40378e7f036a011c05d80fb084e406495f40fb801a006471c806f1cfe06d402380bb1a763c54027804902f6125417b40bb88ae054a037cf15001a38e402493c11cba04742ff8f1f00de02ec78b89b9264a14fc3ae87bd22c203de2168f20817733c400c406f80324f0472e85ff1e3e078c0068e39023a018c0438f15009e01240008f1b01ee01bc25d8f1709a64064683842708aa0b8482f81f880df10a425c93250a7e1d743de916080333c5405d81af01f60f7c269806f1cfe006478f81df001a38e408f82671bba3c740248521227614d43a387510ebe1f7c0cc8573091630542538f1b087a157c2ca940f28ba30da05dc2671bba02ec029806f1cfe3c740068e390092000405c84a70a6a3c6c78a843d0a4204cc2b186d3025a148a099c00d1c72047c02487d920de44ec096c1b1057d03ee1338ddd0176014c00c8f1f1e3a003471c80011e2e14dc07d80b9092a129c78d8f1511d651ec8da40fb80323c7c78e8f17001a38e40378e7f023e01240d7823b1e2902ee00c8f1f04ce377423180011a76058c13e80fb1e363c3426584a70d32140a00cc0bb04ce377400c80b5001a38e40378e7f000204b40d88186825b099c6ee80bb003202d478a800102663a8c3c4836c8033003471c8f1d04ce377405d8f150a42013c2538f1b087a14d424a806f1cfe047c0248001025a02dc0d7913b02661d1c3a787510e9a42bc3af87990f621cac1b6840307fa51cc17085cb003234ec09e827706563c347828f2102060a5c34583d3063904f600682671bba02ec29a8f15000238e40378e7f023e12542538f1b025a02dc0d780491e3a44ec027843d0a421d443d884031dd61734790412d801a38e478e8521009e10f4024805300b634ec77594730e4e1c84837840302a208944af40bb89aa003471c806f1cfe047c1338ddd1e3a01240008f15025a02f405d888b035e009469d913b0e92122c3a380c30ae64532096c00d1c723c54027806f1cfe047c04482671bba3c740248001057a04b4012805300b62dcc69d8eeb0c4e0184222836d05c20a8c782820505321e2c855871728e601d41ec8f1b03e63c5a096cf1519ee13540068e3900de39fc08f82671bba3c740248001017206bc89d87470ebe04b424783e70ae606640ed81dd1cba0df47894133801a38e478e806f1cfe047c024913b0e96074c3ad82b31e3504b631381af19ee135473f809500020db41518f0522da3c4c6d386fd16124082037c2671bba3c7404a8001027a3c6c0378f1f09aa161c07682e11e2a10f409681af26a206ac0108037026602e405b888d239e125415e8da705f63c8c78684bd0bcd04b609e8f1b1e3a099c6ee806f1e3e13542c38f15087a003471c8521009e000404a80ed009204b472e811d22761d1c3a890af0f661ec49678f171ffa218424a83fd00320a740d581c317363a8a14ec62705c20e4c157829d1e0904b60378f1f0b0e135404a8001025a06b443689c080df04f478d82671bba3c7417c833903863a8c78a8101009207640f887730faa1dbc3ed874b0ed60254231800d1c72000421e87a321ba002c007832d040e01ba19cc2f91e3a003471c80491e2a14d4290895285f3099c6ee8463027a3c6c13e80531e3a12ec04a800d1c7200040d791a9092a3c540278521087a0be427387cf21461d5c3d688d111aa0ff478b8e5d07ae134c8d28d4b1b861b5217cc13d1e3606bc231827d02020afe8058ea284fb34ec07e8162827b099c6ee84630002129c13e8f1f027a06bc8d48d3b02c603e40c3413d857e0034905800104ce377413e8f1f094e132c78e84631c72383417c91a90cf234ec0b18f15027a03ec29089fd1e1a1c3493a42f9857e00041338ddd04fa3c7c25384cb1e3a025423181c323b63a8c0ec82f9091a0ce469d80f902c50ce631382e100a6222c01d82bd054608046028f05053243e415542f9801a38e402483d707be3c5478b8521085614dc3c242bf8002099c6ee827d1e3e129c2658f1d001a38e40248ffd09163c5478b83d70a4210ac3c1427d894e02542c3885506e200dc01285c520aa02ec8ea81bd216d099e13e8ea304ce3c7c1ca827d1d46003471c81b7008e0acc3a582be85671dbc159427d9e3a003471c83391a7603c417c8e7f036a09f217cc46306720be42ff8f1e872b17fc73f4339a14a) (ReplayFast.packedGroup 6 0x30e0418f1d001a38e402480ff1e1a3c8413b8eeb0bbe3c542e685350a42263205bcf1f002a3c8c26e80bb1e26075c0418f1d00323c6404680010e7a1d0c3f687330f321dac0678ddd011e014c06181af016e0af407682fd0f263c32061c1d700323c64046873d0e661fb43b580cf1bba1cfc3d6804904923c3479080c31e29033e0eb800d1c7201240db80471a06092415e80cf1e19005600a8f1481a7018482f818a802b02ec78982f503ae020c78e80191e3202340068e390a42010c69d801500c6002c0338e5d1e2e034c07484971e3614d422988be81d3006478c83db001a38e4027804907fa1ea43d787bf0e9a11c40a78573035e06c463c8e7e81a7020c069401581063c7402f801481af51fc39e401580323c6404680831e3a02ec78981d705ea010c69d800d1c72148400a810101e603fc78d8ddd1e1a3c8406187a90f66205c78b845304ee3bac2ef85350aed030e00c8f1907b6003471c8521009e336c1fe85cd092a0934775401580323c6404681d705ea010c69d83db001a38e4290804f00921cfc39e91c10e961eb4847876b07fa125424d8ddd00a646a444581af057a092489d8f0d002a49bc69c8f048087018422280f920be010a05dc0831e3a3c7c00c8f19001a38e400080bb099e36c47828f15009e14841ed80c31a76018422280f900861c9439390ab0f7e1c841fe849b1bba023c6d38f23107a435c0e981d50ae639fc72e886d0359030e0068e3901063c7478a85211e3e006478c80490002030c791934b1b4e3774048849b1a7e047c73f40c3801a38e478a804f1e3e000405d84cf1b623c1404181e700323c6417780c31b4a02440478e7f039220bc6ee880109361dea061cf0d1e0a0bbc00c8f190c52191c0068e391e3a3c542908f2108861a1c0618f1708a614d43208bb28187205c2f2839e8177020c78e8f1b00023c7c0238ddd011e369c79189e5020202ec78b80191e320f747908685246e428c3e78812817700040478da71e46006478c84d901da36c417d8f051e1a1a242a88f148173426446e8790810702e478f80831e2e03dc78a40b981723c7a023c00d1c7206dc02340b98172006478c80831e2e0f7425f8f150186103c06b80bb01f203fc7868847104d02ee06b84cf00323c640418f17097e0f7405c8f150176019c046800113661cf417080e9011e03b2074c00101ae133c00c80b9096213fa06bc0191e32020c78b84bf07ba02e478a80bb0f9a030c2078067011a3c6c0808497100e26dc34185e1001a38e402780191e320b843278f2309ba19ec33f86271b3a172c97a40c38172006478c80831e2e0f7425f87b501771c843e0800d1c72013c00c8f190002030c78d84cf09fe125405d847081871c843e0849726de02ee1ff85730b9636742d240b980323c640418f17097e019c046804900023c5405c84cf08ae34ec79080f9235a434c0138f250e4a231410540b981063c5400c8f191e36125c0808f171e4202e412d87cf0f9a428c3e0856726de3c942b980e88173009c000868b0d0a3c347598f228107006478c808d001a38e402480011e2a013c1ed80831e36040425b84970172109c22a8d3b1e4251cc99687250e5e17343af87bf0faa3bac23980d70ca6189c73f8f0d059e047c0e9911b21aa1c541488f048173136498f856e81071364228806f8a0a107431a93308033003471c801900de3a8c0418ddd036e011c67880831bba01bc751800d1c7206dc0238f15009e006402482c1092a0aec69d92bf02f5020e04184a71e3601bc75180c31e3e12ec05c8f170202125400c80bb2032139c22a81191a75030e05c8f1700de3a8c00c800d1c7240640b8842708aa503c73f8d3b0f4215cc60a93a90b4902f60248804817301bc7518083094e3c6c24a800d1c723c5402480bd1cfe022408f81d30362030c05c80950002081a061c42909720f640338101009e1fb439f90e920fa1d1c3d490a3029a0ffc18c8566817b17fc04184a71e363c5421484b900de3a8c0808495001a38e40248f1f018607640f884e703621f3c73f90a3043223aa05cc083094e3c6c78a8429097201bc7518101092a003471c804909aa11ec78f80c303b207c427381af03621f2c73f824718f23972041c06f1d463c540068e39009200040418f1b020202f425a84d309aa135c78b8f1f01863c8c21481d903e206bc0d891a9017239fc69d802128e646b408c81a90e4a43742b987e10c9a167205ec0bd01063c6c0378ea30032003471c80bb01f63c5c7fe901925c615cc22a8e7f0f4234ea07dc0fb1a7646a405e806f001a17fc0e540fb81063c6c78a80bd0b2601bc751800d1c72118c02494730e4a1ecc3af88eb0bfe39fc08f81d303623f840cc40bd80de3a8c0418f1b02023c540068e390092000478f84bb03b2030c0f881af036246a405c80bd1cfe34ec012844128e60464245848d21ba1c942b987b30fc2167407d8f17048e159c72e890f0c8a469207dcf1b02da3c52061cf15003201243b790ab28e634ec0618d2f1e2d030e3b580bb00923c543b790ab28e634ec8518f1f00de3a8c00c800d11d6086412380a38146397205dcf15084e10a480c8f16810701bc751801919e20b02037c00d1c723c540278019000201bc6ee80830996129c44f90f10a063c5c21384571e421a5479188171a76012488140838002012404a8f1b0106))))) (q (q (q (ReplayFast.packedGroup 6 0x50482681b923fa2d0a062c3e91961030e0a08a1e817702ec2b289aa817b008c6f440bb8a92477c4cb40b7a58e1444903804927ed028e4c7838881071b043628c8280e7293c54883b914b5008e03980e70106028c011834115fa02dc2c3829e816f020c05180730e160a6c11884a909621a6427c872300b628e457540838e16120c7e180828147039c03982310146065a053cf25166d028e3858b35053d020e385829b0906020c68e82b10d2a029c2804083890622943eb86210c821f14331850109f23612039c70b00e616a4193807309ba13c434d407585be0b5c05982a5007501ce95b807327f24adc2c5851700ea02cc0184075895e1d0445184f880e708ac073829e80df192c12c40619cbe419202fc88b085d014e2c48fe68093016409381c502c1011e2868ed2803302d40e78d9a802700e4012824e801b00340738ac700860064534870d071e30cc009870914d6099461b8c2d0fc6087c730827f18620c344ec93e08027010c3868c33071e039c563800d003229a461780130e1230b461b8d750c9a253a006c043001a010c00c8a6916de011c1d983b9164e1c341a0866d106230cc1d48c2f1fee30c2023c0e7158e010c023838f07a21bb418686a10d820d3c617821f1c69011e021870d13a230ca021cc3502d61b6435f8c2080332dbc00ac015186200645938043008e30cc18a80e7158e0f441d9866d185e004c8bd8c2c808f1c34021cc3502d6414c61b80e7158e3c3c616870b18661b6454186bd0c8e28d46174019802a30c400c90b5043e08948e98c2c8033039c5634015802a00643868015802a0a3c619831501ce2b1c85a85fb194a087c6169343185d005600a870d003330d4125805e802b189c15e8e99186627cc7f4898a80272dbc30687e3043e0894534930b186a004c593834102b20bac6184013a3e200363848c36800300040f7400b874a4e42000cf150002011c6ee800b1e36006478c84c103b2012424b81b31a7604ac08084e70fa21dc40f881af1a15000600581d900323c640068e3900923c54027801500260004213845708a234ec78b80f900ea42ac24240019e2a002c0ec80191e32003471c8049000201bc6ee40018026000478b805326f24afa000c0430a3a00040094053802a003471c8f15009e002c0ec80191e3201240308485214642ac03a92b300e634ea000c001099a4cca021c00d1c723c54027800b00323c6402480431cfe047c0d8857500a6053a037c49b1aad018600980f301f237749bc8d3a80bf1c2c61b4043802a3c5400c8f19001613040ec808d0092010c02f8083014601bc69d806102161cfa037c06f1bba4de400940a383da2dba041c0430092017c4a9406f802a3c5400c8f19001613040ec808d001a38e407981b7093602f406b405f801a345c29940438026079c006804326f20742021c015001a38e478a804f00323c6400584c103b202340248d3b01f24352009c0191e323c54005800d1c723c740378e7f0086020c02f80128087006478c808d1e2a002c26081d9002a010c69d800d1c7214841ed8049084e114c3c18f168107164c00c85371e2e13348a4842307c248fc2c582fe80df047c0d885750f46014e6c788ca802b014c69d800b002a01bc000807304663c5a039c00b001a14dc10c853f01463c72037c45308ae3c5c29b8f1c80a70314170800d1c723c5402780191e32002c260804900de109c03a872500e63c5c8d682471cba014c7908f0d004e04d4792407380021334790802701d901be78a899300e2020c0068f15001600040398f17099a01ba039c049001a38e402780c500ea1c9417080191e3213040008405235a091c2f08e5d00a63c3403984d10d2e281447b8d9c80e73c947904015818a3c5400a8d3b00e6264c00940839a763c540068e3900923c7429084450a6a25fa039c00d1c723c5402780191e32002c2608049084e01d4392872b0f661e748b08f1708a2491c78e401580323c6478a83db0016003471c8049002a109c22984571e2e339c78e4015802a39740068e390252005472e80531e1a01cc78282ef108e3c8a039c0151cba014c78682e11e2a002c00c8f19001a38e40248093108e3c8c3fd8f1700e608ec78e93791bba126c7908f7f2376205a039c00d1c7206bc0db948b1bb9014e00082e705c60ba47898f051e46024c88f401581a20b8400c8f191e2a0f6c0068e39009e002c26081d9011a012408e8b2b228e1d543e080151a760b146ee805300e63c32029c0530402006478c82771dd6081478282d124de0ad424a862708e501ce17382e305d23c4c78282111e45005680f872b00e5002e78a8f1f0106006478c800b096e3c6c2618f23002a3c740068e39016e34ec020818b0e561dc439387210e4a42bc06a84b5000214841ed83fd092a126c2338ddd011e206c07681351e0a0aac78681af247219e477540b79e3e020c00c8f19001612fc78b84b71e36005478e800d1c72114c78a852122ae452480692f71e4205ac5da40159e3a017c78a400b9e2a020c78e805f002a3c8c05d8f1303ae020c78e8f1f00323c64046800d1c7200040058d3b008203e406780d28017005479180bb1e263c7c00080c3001602dc067c81b1269002e0418f1d00323c640068e3900c6002c72e80cf1e363c54290849701d1033e0338f171e3a003471c845322923c5497b8521117d) (ReplayFast.packedGroup 6 0x6e6046808b123624848fb8930836f4c0c82a41878d6214542888513030e131c39d803a836b0264234802c836703ac10d4189895212cc05881888363141c4fb41ab828600b20d4c0b512c24cd20d3c11712c102fe68080be830f00e42e382a7030d065e75c8ec30b9a3a6a0c5c279083d062604a8632830f18fc4ea864282f73dbc4d541719eb63dd41e78eba82db14d429693050ecd059e0d4903082c714d402a86f282a7255420e41518c0644aa0a7c60d0c222f420a6c2d9042e0a020a2cc290a9205ac0738b6918e5050e8158098827b039c016413b9cda35e40bf8ed0826b186465c4133828e4f1a097d0b5013104ae0738a9e8253416c0d8902a8233117c65a40c5818a070c813410b871e039c1b7807c817b02f4758410599f2332a041c6bd010503f60ed943881f72ac458640098cd6002207bc6fb06cd03566758a9280d72f2c023c5d701aa011c1a5806b0bbe087c1aa81391a7a050a023c5df0b6e45ec33b835b0d5603540238341047e03dc07d8faf1eca05ac1348cb911063bca07dc27504d63dc40b58cb90e02350207bcbd101ee2d9418a8a6081ef05ac2e040d5808e45ec2ef870d071e4b141ad8bd10d96087c11f851b07660d3c35086ed16ce49645314047808e45ec1c78bd516ba03549eb82b901322f445e78a5f0c960a3c7a392c50ced035638680478bbe087c85a8b2104962c7a016c02d15e2046457980fd15ee192c0978aed008e2afc0948aef01aa03ec4a2861915e903560168af1008e2afc57280fd15ae2e3c886402d805a185c57a402d8e122bdc085812915de16fc016864704ca229a016c02d1b5e2bdc8888ad6805b011c0948aef0b7e00b46ac91d503ee0aa463b8af70c8e04ac82e8af50d920d044ff89c926e1014e4368830808f0464579812915de00b4438805314d62bb430c861b15ea2ab406a80b5008e159496b885310e61ad4153825e808f0034029811915e604a4577802d14d62bb430c8af501aa50cc4a28549008e2b9206ac05302322bcc0948aef005a29ac576861b155a186457a8aa3071e0dbc497896713ea07ec00683bf1c55014e0828af700a62bc408c8af30c9600b40948aef14d603dc576405395ee04a4577905315ea014c4328ae480a72bdc095905315ea04a457785bf023200b443880d501320d044ff91fb03ee12b402940d5a0a62bd4313812902662bbc01682bd0fde0e3c06a4133954600b41ce818f032627349e98e70825304a40b58af5025e1c34424412fa7ae00b2094c5e1025204bc5468af4825f1c34579812915ee2a8c8f8890f013204ac1a08aa115e103de03780f6825700b41d988311b5d04a6384935915e900b608c8af3005a2bbc30b8af501fa2bdc360864d0dda0ecc1cb8dae805b03f409493e9005904a6016865d15e62a8c30b8af514860e3c92c83b3066e36ba016c11902562bcc5788aef02522bb40168a42825b1c244a7412b8c2e2bd408c8af315e21c2457b864b128a2b5c5718ae482534b1409440fd8c2e03f2094c61715ea0e3c5778ad70d8a04645798af10c9216d4521861715ea1c2457b86771f5e18545568ca3001a1bb4316850b07660a2414786a91586026208cc61716ed042e1258af4821341ac34684970b9d0416384810881f703ec082810987222bd2082d2b906de2ab207dc8c7001903de56b89cd01ee03ec00640f795ae2c4c57a870915ee1b0c37586ed171e3bc428880f70b5a27fa07ec70915e903ee95e896681ef1bac2c987d30c5503a64a4839b240a165c353820d1fd6208a06bc321114503561328000813303545a1809906de039c54b800d01ae25c206ac16b13762cba04cc0e7152e0264074800d18e225c204cc0991636087c07b8b4101aa18549a18b3c81ef087c074809926862cf43868b430aae20d206ac21f1682035459e93430131035606a821f01322c6c8e98b3f0c922c546528a830d1a0a2452684e51b362c8a06ac0d501d2003458d80f70a962cba07bc9db043e03dc5a180fb01322c6c9a18b3d0e1a18545a040fb81d200344ed814901ee2d0c07d8e4d0dc2392207dc0e90696059207bc0e9001a155c073816b071a2a5a074c0e9168603dc0738a97180e0262074c09916361c341c792c513222cf40748cfb165d03de58d89710aa62cba04ccb1b01ee2d0c04c8b2e81ef039c44b860481d32cf45a0894b0c1a18545a18b3b19462c6a06bd393165d03560738a9681a34e4c00640cf99ca0ee45d140c58386368a05dc565191a159406880c50e16039c05d8af517260f4c06783d5061a035c06a92ef0b4620642a78869127d035e38183b30aca31a428780e715ea2d0c85a902b043e04e490a8c0b01ae164c7668c2a81af1b3c2b2892b0e0e0b5c32382891fde32fc1a989ee81a30314385856519862a148ae8b92818b15940738af50e16159405d8cc3125603445428f6f01ae4dd410f82250189035e3678a85003a153c43d83c717260a241b1831504d617ec8e98cb081a3159405d81e701a23dbc06acc690a1e0354442813901ce01241aa854f0f76087c56f40d5925648ac0e581d11072302c0c7819f015e47bc069c1bd1b4103462b280bb18d2143c494892503ce2d0c198937501a2302c1a881390276050450f814501a6072c1028b4e81a70cc41a88139057a14a40e5818f239a3fac2bf82ed2179034605d85651ede27e41a840cf943e)) (q (ReplayFast.packedGroup 6 0x642f0835b008e1b0437683b3045600642f0835b039a1b2c02386c1071e01ac1c0814f04a1019605c822b00321784118835b17a2011c36085b50c5a1bac37682ed03ca01ac0a79009254621d4347806526ee41b40f940b9845600642f0823106b6039c02386c115e23b2c19186ec808f08ac5ea4019808e08ac05c8b6700320d040ac812b1796073410f93bf0335006605c822b01ce2ae40958bcb11a6011c0e68b2106621c345e893bf28220d4410f813901d20064066820e81d3039c55c80e9130104ae6ba8046817302e41188bd10c9a1b0402380e70dda0ecc4188322817308c405c814f17a2193436093bf10ea1bb4375822303ca4024347806505e207cc83682528173011c6ba8bca808f02e48bd81cd01721c34023812b0456178433b835b039a1c345e885cb01ce0e3c0358ab9194e073436580e71efa146c191412b817208ac2e580e700d628f205ccbcb0456073411980b90256298a05ccbcb046a213402381cd0e1a2f440a782190c9a1a3c487887d062e02e41de906d030d08d65e5823302560732119c04701ce08ac55c8a3d04622f440a7900684631c340e64047839a29440238bcb01ce2a7c095c5f30e1a053a023c12b008e08ae38481cc843715246548980843316bc32686c10bde131499041098b620422108c0a9015e20c41a0886d23f631dc0cf8d5a839b015c5e94089a16a087c1468088815702ac37b81cc833b18e40ce40d3868e346a064c2a904220b746008325047a034c18d80950191034e154821105ba08f460083250122034a108c08f015202bc06480d3833e034a106c099143e030c8268c8c8187030c016420b817615aa103cb4b044a2a72102d3b90fba001a100d2ef22e907e66c08e6f02fe3b52045c08b000104be097802c83ef008c05e829f08f2168a0fac32928f907ce08184bb030d02e6360864d0c1a16bc9df84750be1002e00580b883e3002c40841ef801641e20f0c00b0ad9077e00588dc81bb002c06e41db8016182a0e9c00b1e59036600580d8839f002c83e41c3801621ba0dbc00b24e506b6005871a8037002c00d41a780161fb20c3c00b0e8505ae005871c828b002c38b410d8016418a074cb6713d605041a8902b065e056459040dfa43e4b149eb8d8b107615ba06ac99f03d62e0a066c1870a65032e3848c8c801f016c00740c18a6a15bc03f89ee811b02347b2868b1f49023634286871eb9022e7d585e91f2502269a18cb8810f512c9189220810b04e400c406188fa19c431e400b8016015e0b581450db9002e00588af0112021c0dd81eb1039002e41b89290e12002c47f8089011a24c42c088ee805708940164011828e0032005c0cb00160074365838f06820214044808d010e449c0d183c51d1636ec1d784871b520ac431d87451991003e253920e80171c2406080610056021c046808b1bd6002c0078e0725aa36c2007c08d0056021c03080111c2a003c0f0401180c2021c046802b001624444c78e070182074c0d68db5001e384415e80e90a7e14e47058e0f1c12015c00892c50699015e043808d011637ac38688248023021c046808b1bd6004406685e10bfa378470985cd04aa376c3bf908124ca1e543928df523661e4c67a8dd300ae04348c240c183a6002c030802b001e1c24043808d01d624440d68db51c220f3470380c109b6037c70540c1811a021c0f7402b8016074c06080eb0e12135c1e680d5005606dc921936d0c76274a060c00f0016074c03080c101aa1c24043808b010a263c6f381a71cb64b020d3c08b010e22c40d68db31bde3ff454d80df8a7e03a206ac06100161c2406a90c905b503560438061011637c400787091bde077c6f340c18d96002c0e98c490e1247ac015924326da24dc0db402b801e1c240308089010e371c6e481df1b79003e0e987090b49002e0e9806103861c24386800b0b4e01840e981c30e121c340058089010e022c0078db91ce20aa434083e513fe4bbc503400f838601840d780c1001e021c045802b074a4b046f78de522e60da43708dcb1b66221c6f6402b805601840e981c30e121c3400593d7034e037c07587c701aa366c9608e7b05fa3b8424841a780c2074c0e19335010a223c384870d0016132c1c381a7242a300402e8a0710fe27fa005d3d7010a0234043808b095e37ac4888d49054a0a8400582351c0e38547fd8e110dd2073a0e1c1c303b507be70a81e19c22077e374893083b70184043808d071e37ea0e1c1d300c2076c38481c3010a0aa463b893d1161076e042848f1cb630020e9c0610196068c4a681cd25de074c384881483a702140d189110112022c0438db9054a076c07380852402068c4888b4716e6074a0edc1a324021c2423d847f067e20542d481d38346073490091db0b1a494435a82df1b5a0eaa0e7c08d0116251a065c709019506e61dc809881d322a447c83b9112101863848060819347ec1a480d280c31c34044808b126201840e788ae80c3018407480b511fe06e4064859511dd06e605480af010a47ec15486b306921e041d640e9811a022c4908931019625348fb891a819724c445780890116073a064c08911b2246c14988fe80c31c3438481b90e121c3405480b5057a030406480cb019a021404488af11b2248449881d311fe03a404c8061122a0c1447741d3915e022404581a3039f481404c41c38e1a) (q (ReplayFast.packedGroup 6 0x39c022816308aa09cc76a8ee50bd23aa2022cecf0a3a12542138d2d008a01a402480591cfa1bcc60880ad03f239641ec8d470f521ec43a987bf0e5e4ba444d840b1dba11cc2538eda80d33b3c02284950962375ca0788e104123b5202ec0e70026001c422890b0df60dbc21385e10b7e1b44a2e8265180601a42d2865700ba01640bd81fb1a5a3aa474f8dd701e2080a003c0e700260dbc4d5853503f605ec00380ad28ba169432b8082800f0dbc009800300ee039c0bd81fb1356001c0618e2e80ef14cc35a85350df6115c13c8273018212cc4f08722800f0dbc299851501ce004c0bd81fb1356147421380c31356189c716817707b2125467e80451a8e1ea43d887bf0e5e238403b889b000e031c05f8473094e38c2038cae102822822001c0e706de26ac001817b03f6030c715400386de039c00986fb121626ac28e8495084e04e404785490a5605ec0fd8eb9000601640b08667023604940568ebb014601c40c640ad88a251e2051cd23008a393c6a387a90f621d4c397913f1136399c8078ebc80073ae428e8495084e12cc6e6845708a2012c69180031d75023e073890b0a5a058c46082652255000e0018d468107030c71b401380260dbc041817b017a26ac073820c8107039c009808312160dbc4d580bd112605ec0fd80a30d561b442eb802d015a20ec04740ada40e144442e80ad024e2052056c6fb01ce21ac4b5807f00b24f9c33b884b1d923a84774813b0b9a20b2051c0e70026020c37d81fb06de05ec2889207017a3c9c23d88451126486c48580ad27ae028c07b84b308a20534074904527220f34a2c82fb12b50536132821710d2212c740895b04de3b12074cf57197219dc42585ed1db203a475640f781ce224c024805926e6247474a904515f1028e9eb80e70df6224c288920709ea4f9c19380590d36247474a85f5014502b6073801301060dbc0bd920701ee4f9c431804917f64dca041c013017a0dbc0bd8083015a1c2c07bc0e701ed02b605684b309ee053c33e92070d9e1bec86886371cb609841e5814d06ae0e22056d3d7240e1b3c37d80e700b202b448e8e9521a20994a3283cb0c6d020e073801306de1c2c0af88bc80270dbc0b6844f00260544105401382da4f9c0099207038a2052009c36f0df605b427a933510f2039c84280bd0b4a195c60a845b010606c47a18fab1f0e0d742e68eff04ee004c9d540838cae13d413d93b3274e191c24984ab010632e20b6c36f02da1c3a041c083130505b61b7815102da27ec37d836f02a205b475586cf01ce02f415b820b0a5a14d442986b10272097410e8187843e0d54016416d841617520a8c6cf0d3e1bec90d920711be061c31b826107960e2435983431b863db423f84510b9102f61b78151017a02d499a8d7f27ce219c3878675041502f6073834102a24f5c1b7890b017a1c3c0af86cf078e481c68a81e90f35057e4858b9f0166082c379415186de039c00e890b117a02f605e908481ef00b4047c36f240e04e42888a8519860dbc55d915d103e2e62030c18706de039c35686b50a561444289851500c203dc03f816302da27ec1c193570dea1df400e903504da023c0138fa92636057a07bc52b0a2603dc03086b10d5a061c0ed84ef09ea44ac132934d02a2510437d867283b714ac23040f7810213dc23040618d621ab4073806110ee1a7ca1d40618a561ac40c380e700c21bcc02c80f701d609849a68db1290d01863588cf900c21d9c076825d055a521c9a6416d8d6a1ac4356818701ce09e403f808104f609cc0b1934d242a05b40308cf91b620cf20b6c01d20ce1bec0b64187a1a205dc28a8532829f12cc258845710cd032e68688310552014c6d38f3c817320ac2668ae8802b2e0c00a813c8043185400c401581960084112899f18e200540c389010171008662b814f0042310c4cf818702160342065c0cb190a053e9eb8a7a8197032c0a78c8f062a0f441dc83b3030e1b2c1c783630131053e1078c950196323c15e8187258a326c109814f22f6076c6504213992a4f2c010420f8e1a061a0f9c0b527ce15bc07383b706a6214a0f4c2651d09079611286e683b70a3c3288ff2839b0d044368d87075106ae277948883370fcc00c410d81fe0432010c1870e1a00820c3c057191903564e29228804300844cf80e7005a28340a081aa80430d0402b80d5142a1b2c01081870399008606a8c8b0196323c1d980211426192c37686c3140100861d980d513be322c065802124b226f2010c3b31066323c1a091fb0b0a3f9c01080370cce243c50840d59916032c6478057068203540cd8b891156295c0f283b303b62e1c8fd85851fce008401b8667121e2e120edc64b0dda1b0c5bc419b80ae0d0464686cb0336322c06580d514f6240464783410766076c64491fb0b0a3f9c01080370cce243c64341db91f6192c1e984a107a21bb40f681e906221b0c37884c103b50796365834103350736224838283370eac63c838f0705035606a915d1705032e02b80ca830f0e3c50a414f8e1a2ce209ac2a9098e00dc5a2412b801a4f8c01640e98bd2084a066c60d0269019624d8c0e803300645e68065258a2f2a032c8c900ca073405cc5cb021501ae1dc88c280cb07341c781cd027a00645e6800d04364032023c35f13f50066023801904622f4405c806516c647c458e83410456) (ReplayFast.packedGroup 6 0xaa41d680230e1d02d638780b50547083c0118155054620c405f42a388da27b411941fd85463e620a7c649030d035e0ba81fc816b02d438580d7051613e499a40cf8dca053c06780e7043622cc07d41799cc605e475e42a39f4215d4746429f816e14ba060c25f018209ba14ec2911f450946128815480f3109c03c407b884e01ea126c42704990a6e213840e8533109c20640198852006214bc43300310a4e2718018852310d400c428f889a0062146c43b00310a06216801884fb111c00c425d8886006212ac5530031094e20380188423186c00c42018ae6415200ac58d002907f62c7801483ef164400a41f5890600520d6c4870029069624480148347069400a4175834600520b5c5170029059e28c8014826b4ed4100406180c2097a06fc70d01bd041e0258850820b4f9411840cba58a097a049c06b0281020e80f81ac80eb0fc400c405ba576097a011c70b004500c607380748047008c018805381ce059a018c0930e164aec12f8d0d006230042fb83291b5609a406581050a0217143208303090e097479440318126008c385805306820ebc68682110a4a020c02d8bfb020e47840d284890061041e011809300a634341088341075e05d469e8134810719e42924053a576097c001801900a6087c9eb891304dd008e04994510046024c041917b04de4aec12f85af043e055c2e940838046087c05f93d7010502a61a486b8810709bc1078dc50019008e073809300464b0434c816a8047008c08384f501060c9c34d9135053e12a2041c107015245ec1db84f5064e1e3404141078126041c648826e820f00640498107017e4aec0fb825e80a707d402941f78c2216bc2e783f30019041e313870b03ed024e19382a9017e0e9414481070dca4f5c1378093002a29cc8e3864708c64e9434d40938552024c9eb826f017e0a2482b820e8127041c372809300320aa41d280a91ce2039c0fbd3d700ea09bc016800d00ae0fcc9e341078e160552049c0e7055202fc14493d704de16c404984f503ed024e15480bf27ae09bc2d883a50602024c14480bf0c5a18c4323869b09f6213c4cd801508da083a054c32701521c2c79b40a9a7ae09bc0548c0105b602fc14485b103fe04540fb40a9820e02a40ff410783fa045408382db18020a2405f93d704de16c40fbcac90c5905ae75b81f72481059e0b381550466095436186ef076607a20b3c59316aa0972059c253046501d69eb804700460edc2d2829f096202cc254869902d600d401c816700e905ae00189650945011e023816b0046169414f8d7e82d705ac02341a1834200520b5c099008a00b2023c02d017e4f5c13785b1008e09f4009816b069e0d4410f8139064e0b5c1449299014509f6023821d04f701ac04c4047a7ae02fc13785b1008e2d8400a825d04a7143c7fa820e808f02fc10b815f0462011c035823506822d8400a825d04a64a64573857c84f307ac13341ef87760ef41d9850d035e0eac0c79261238a3fb437483cf0d22074c08087c903de23d409942758b2a4f9456e903e80af015ca38426f80ae32c2009c057002501c602b8070840f015c103408980ae0222061c0570185099e02b89aa819f015c067417b80ae05ea039c05700e5097e02b8cb88487015c121415780ae055a12ec0570cad096e02b88ec84b3015c684425780ae0daa12ac0571275094e02b8a1a84a3015c421424d80ae188a125c0571249092602b892a848f015c479423f80ae309211dc05718fd08d602b8b328467015c634423180ae2b82115c057162d087602b8b928437015c5d1421980ae2fe210bc05717fd084e02b8b6a841f015c605420d80ae27c2105c057146d082602b89c28407015c55341db80ae2a720e6c057151d06c602b8a84831b015c52d418980ae2a420c3c057198505b602b8ba482d7015c60f416380ae2d620afc0571905055602b8cc682a3015c527414f80ae2d5a0a6c05713c5050602b89dc8277015c51d411780ae29da07bc057149103a602b89d6818f015c50440c18c22006205fc057197d02f671483b08177476c00a40b78a220052058c3410d6d02b63bc816a8147481c00a408f91021ada045d215266a045c34c81a8810b108480c945480a734342a682a900a6032c2ee830b08fa198427884de81070aa40298aeb0cc214c203bc58b002901a69b9801480c31c3465b405d87de006202cc54b003101260f5814111ad011e02b8b7e808b42d4815821f0109004e588833116b1003e55d802c800f0d0400e80b50e1e1b3c33a80468007015c07380130df6000c05b81ab06de011400384a916e21b6c755800f19721094024870b08b6169432b80590d622d341b0405980b214cc0aa818904ba3ca431c821d04f2022a02cc6ad12ca097437a8f2904f218e410e4049816e02ec387400f88c600541b7945d0cce195c2848578800f01140098451120e0114228845709ea039c00986fb000602dc0d5869f039a45ec00385330d6201244f7825d06a63f4c14080bb0d8e0cac00783591e21012607380b701621052003c13902aa056c6ad86a301ce09741a98fd3000d011629680610a69001e0c382808007004c07380b7002601241b786271356000c003805d197205ec0fd80450cae082c073805d1216058c895404980ba039c009890b009244ac1b7820b0b490126073816308ae12a423e85a2808b)))) (q (q (ReplayFast.packedGroup 6 0xd2059c0e7014a010c00380030e1609bc1338255005a05ec0fd856f1dc609641088257205502960218007000602946a980a501ce001c00d804300061c2c137825f00da0274059823104764efc6cf821f0792045a059c2670086001c00180c2814b099c003801b0086000c38580e704de02fc052825f00da027405980c384a6095499e40b38b62001c385823b0c920b52057c7f31f4102b605b8afe812716a403bc1f5007702dc03b40318076068c018402b816e00aa044c0930275013685a804c80eb0c5c0f683d480af0ee445693da809b075c1aa82c7059a052c17680f3013e0f0c3cf8730808704f41338043028e0bcc9e44043847e099c9c98042805705a401840078e16061c073800700ae0af401580bf005a083c1258249205642d4026821f011201d4073802d000e42d4815820f005602fc2d885cd015a05cc006894104cd02b62368e19093d01d6073802d000e42d410f902b009a04e4124820f00ae00ac05f80ad25a604240ab93ed00ea191c12f86cd014602cc2c9826508321c1c23b897a815b087c124824b041e0af4044c26f2686097c65292c3052a11ac4be822d023602b202bc02b017e001c073802d0362015c044826e80af00b423481b08057053c073802d000e40ac09c805704de517412f80cd014600aa02bc0e7005a001c85a821f205604e40a782490186015c46681ff015d015e00380e7005a40ac0a7817300ad053e061800701ce00b40a7825f1aea09bc06685af005608cc4e2880e829f20fc30386008187039c01681b1018609bc876945d04bd030e2dc80078e16001c04c801b041e061c0d89107043a026c8ee828910f5001e0ad809901ce00b405f870b000e21ec1448857014a053c12f4007800e030a0b9c1390145030e07380c304cd056e40c8098815f072c41c81d103420cec05791f5180a04fe0d2803a824314ac0e081fd00ed02e680c80b9095104361bb82911f263a242ba8f8c817302e427e40d381a60a3414b8d6281a70a746b440a5878e07a2018c1f716e60052011c0e7014a1c3c05f815500621ad4550825f004607a2018d3d704de029405f80070e1e00c4016805302aa008c6259107001a0d049808ecb28620ea40d1825f041e0a844b7839880a71c3c0528052806300c4069815480631c3c09080a50061034e10e800d0e1e008c1a083a905124f5c13780a5017e034c0c78a730caa16c4318846f0d060af493085990dd2092c1e8810d07a50486151870e81a71c3c0119300814b1c3c01180071dc2198462585011b56029460040c984e209b49b140a585520ea41a483ad17ce0294a1581a5187502d613c83d2815701d47de40659cc63e7c0c181811ac6408c75e403d836a09ba01cc46904dd00d623481cc8057055c993401b800e4f2c004c0b504de002401a803d00ca034c073803902b600aca4c824b041e00b40aa834f1b3e4c4c37386a102420ccc1f5801b0a6a094411987bd0a921bac40b8542805700ac137403981ce00e201ac009000e007407380ab0e160a2c069803502e600e6006826f016a0874064802c806b00d401c85c7027d05ce13780b5051600b44b28aba8157019438740098156019406982510fe6002400189048013000c032870f000e0a2c00e80c100124aeca2a82b10902217c35686b50f2e4c220b5c09503ed04fe01d82b117ee190c26b8d36820b0894082411381ce080a076d3e5022d035e0ba83aa8193035c1d980c881af034c112850d068203241e983d10dce0d541a781e701fe0c3c1fd83ed027204fc0a385210d420ccc06b83af031e49848e281d9098208e40f881cf0a8a091a06bc289074a36549cc40c98682034c00381af07560ea40c78289019209bc11286e70bf649841fa83fb07da0c4c8e29399003a130404f862711cd02ae003801d01ae044c09e8065051645ec13781b1001a0894373819b015606ac07640d7827a001c00e80d300ca063c387917b04de06c400682250a1a1b9c2bf819b08c64212069c17500ca0a2c0328007003a044c06981ad01ae07dc26e8ad082271f1c1d783ad0d66521a069c007003a05ac06981130e8a316c61d803b075e02ec5fd8db082271c3c08985a901ad044e0768113022a001c00e81731fb245a20b9cfd9075905ae0b581a503ed032600393ca816b001c0d84065800e00740738885078e02d4032802c816b20fc2ff8e5280cb1c2c4428175000e007443d82b11a1a02d40cf86cf068219bc144818f078e153c1b1827304d6283c8e991e50a1201942bf40b5800e00748bd8885031e05d43678007078e0d0405a893f17ea1424073870b003a03242bf8e5310f60a240168065836209bc12f85f32732019431740c99a1a06f40ce887a816b22140ba818f0b2649840064007816a001c43d82a5051222140ba818f1a1a03241538647127e164c10c8173015e07144f74173a7ae02d406486cf068222140c7817510f60a2400382a70c8e24fc2c98219054a067c68683c70c4e05cc0128a47231a378c66a89ef0b92247c77785270a9e09ac16f41739a1a02d41e3887b054a316c442819f12d602d4442800710f60a241538647127e05d4064818f0b2608640ad817305bd001e05a80c90c4e1c2c0034219a4c2311410c42a7a7ae09bc53980c9816a032405f40b5a7ae09bc15380bf0b6202d40ba870f00460eac35a81f708c628ca153c0b502ea) (ReplayFast.packedGroup 6 0x32cc0cd8133135900d60168a21006a00340a493c900b231aa01ac1fb006a32ec0018933258a181201ad4050bc2027401a825318d500d676b8021198900c61c78002801f0dec007402b8e1a000a008c0110059008e078895c80371c24001400981a600247ca401982862e2c657890d0682006400e8a7f06a2189c18a92590d420f541d981ef01ad00661a08b8b195e0d441aa86a50d42087c04381591959004e5c58caf121e0ecc0098cad23e202644188a7f0092268a009c14920563b2c04c400f81ce07ec1e081651c55002e91989ac80130a3c7c7400784a616540fc400380064f5c004400381ce08740038003001e010c05b800b0012175c8bd85df0b7a16ec69e8191006200aa007c0430012001c05b8879001702440b540078006002c003820f04be003c4df80be801f45ec0044007800e0552005d2c50011000e00580030361002e00480df0085000e0058003003601b410540038012000c007821f2686474c12f8b05017d000e021800300120084065400f862a0b34349809709c212ca005c13d01320cc4004804306a23a5c85a400980ea00d401185950a1e1b0c073800f0026002410e800b003209bc9f288590af215ec1de807303b6081c1aa89090a8e047c01e402381ce003c0098009006a087403a801904de00e408b82350462041485a401381ce004c10e8075001e00d42ca850f0af6063c01183b9076601149808150808b00d413780750026165410e850f0af61b0c0058547024624247f08023077a00b401ec063044a4c4c373834f02fa013c1ed8333010605ba009c21d00ea008c1dd83bd001e09bc01a80130032091c10b8117018e039c1188225291a0794420834f07f20c4c353833304a211942bc4023807a003e09e8047006a003c00c8023008a01d2023c0190046087403a804704f600b2023c15d008501160dc821c8027004c11981b101ce00b40218019006a0944001800b04de08946cf86e7069e097499d403982be0ee411a40138032008c01c80130372055201cc043003200d4128800300162dec0b687ff2321004e00c80230026039c0168035007201140aa809910b2031a01ac0e70086006401a8053005a02dc1378043157606c201ac13d0032055404c80350772087201ac0350d8608ca01ac0710069011602d8098801f00640118039001e016c0b193e5046900e600c8b7b029a05b442d822a802704f40048043000600640098039008e015c05c804480af01dc04984dd0365011e01c8013001200640218047012619840d940478086000c00980090072314c0428045801600643f982510ade0ed47e440138026015c1a580090086000c00c826f017e0114023806f019d0116137800901320ee4022846901d9011602180b70945004e004834b003209bc0b18013008a24640c44057801208ac137803908d2063201cc04300320d2c38781f3008d002e02b8043001600e409e834b003201ac38180a3008e13cc1a9803900860064005813d0696011c10e80430016310c044801902aa0ee49f288b90136164c0d0813f007501ae01c813d0696002c00c804300d6028c27980468147006438740578112002c09e801916f6015c0af406b811200e409e801904be090c129806b16f502260058009013100e600580090132022401c813c81371b0c37785930b2a01a2044c00b001204f400c804300e6054408b81890d861bbc2c9859500d201c60c7905a80170064038800a80b704a41e9400f80460222005c00f003209bc021803d0016016c04d8b7b029a05b410d821301ce080c6cf8225015a21043438ae28137039c00c83b304de01b409d820b01d20ee418a8d9f028217ec0668341051202f2036c26703d6457402480fa80b70064005803d076609bc0c68073022e06240e6820907760ef407380f703d2019c12f80cd08161024036400b836201d401e800f04de010c00580c7041a039c0748225015a0d3c0f289ed0b2a4e1419a833309362ca43b293988017002c007820e801709bc03a80430016026c01e817b037606fc0ee81390146064c10e823301320eec1ea831315c609d40f08d9f0059002e341803d00ce09bc05281d7094a12e4080800b05920a2417681a70f9602cc969932700b602fa059c4b920c20a5a052c03d04de026c03384a511c612e41ee81bb037e077408f80a5044e0884112814501660f5408940b385ce040c24240a5894a0b2c42085d324be040c2d990b080eb00640aa403d803205540d8821d04de010c05a80c727ca039c05b8abb01d1003e03a81b1007a09bc11980430032039c0aa93e5016e003a01ec03d00ea09bc09e8d9f036100f603a83b3007a010c00181e9018100f60738019007a01ca03ac01900e3055400c80230132441c10e80e7122e00b2036c7e3044608a403a948d039d00d602190c700d10066137804301ce1c2c0038003006a097c03685af00e202cc1298231047602942e785eb00321a32059c0350e16010c003800300da269c05983b51f9502ce02180030add029619880d480e3029404c4035814a1c2c073826f006a2dec1188235047601c43348117119e02fa038c23501ce08c4059902b00e2099a059c00701ce011411840358086001c00180b3006a030c6a980be8187001c385826f0086000c12d85b1063d00d60528043000e000c385826f0cd204f405f803515a606c201ac2590422)) (q (ReplayFast.packedGroup 6 0x5d2017c0e702ca003c9df80088023001c00c8039002a000c2e5826904ee2304008801701ce1a749c380490b3d009e01c8197020203e40008457004b1e1c6b44019a2e6001c9778019084a07fc040811508b500660038017276a004c013802b042a00e40fd80150006172c0738b47003230aa010cfaf1f161734781401f9ec63d642e68ef4803300949778017018a4294a09845b050e503c47283e307c2167c1a08cd08027001c00993c10022001c01c801501ce184c0e54013a5de4294a098177006e463a008c007005600e400a800301ce059400780090c1a392401c8007002a039c095400983f6039c2f18046800f00ac00380010006172c00b80e70dea012c03e804d0122007c0178033012a0b0c979810c800f000c2e580e709fa40f403e4003802200e4073802d000e000c01a80091359001e008800700720184009856904a645ec0158677008232f47cb901922ae39d47ce84a9048200ea009c02b1352039c0224009802a0342001c0e7005a0044003802b002e00e40098569003219dc01f8003147e177c2eb821f001209a40468451216a02641b18379232e0912004c6b1002e0e1452293c1001100668bd80068027001c8bd8039002a001c01586770082000c4c88f9705023e2a008c007005600e46318c6b18ce19340088015004245ec001401181ce265c01680390a92003400893c8800f001c0158039002a32ac0738cb3005a00344d180110026006450b4007800e2084073807c800f039c003893900f9001e655801701ce1bd4025804d00fa007c017803301b6038c07282c311e24bcc84d81ff000d013601c856901ce01a4048807c8097039c69a807c809320a41424045808a00e400a800c8017002c5944047883638aa022d3930059010e3448f62808300d401fc1190c9a2ff201ecf731eb20f3c75c4027870a4c5c1bf4003825a000a011c5410005005e3658002802b15940014009802a2bec0fb4001802e504c001801700121c2401180e70002259c7d18027007e3e840208043013250cc1b78455007a3e0c7c780bb0ab601149e0853f1cc501164cc85cd2169010e00180410012005c03f87090046039c0ba803d0aca0a7c0d181608083000c01f87090046039c034803d0176156201fc0031d7a4c7c001870900460104731817702624f0401f80148083000c00b8009286611547c780671f060f6438680411c8612d4075870903aa04743fe80470eba1d5c7ae87bd01ba0a6414d8fa50a7e178490c8fa08083000c00480170e12008c073800306de505405081a102ce02ec01fc4d503ed005e00180090e12008c073800112ce358c2308565002e3e8401e80bb007e3af42ac80f9278205d403d8e6301321c9419887530aba0d4201fc003002e0024384802308c215947d0803d0176358c00092ef02ee398c01f8e430082157483a8078807f000c2b280e7125e2d1c8c7401780061c2400b8f891d79005e001803f00121c24821870d08c215946b18fa30002039c07c807b0e4a1ecc3a98043125e2d1c868921922b6398c7d28f8f03aa05bc00b81368087390c70e87fd1cc500fe001800908c2159401ec0e70002259c0b28e4327c6262a011c001001602ba004c00100123e8c80c8f8304fa358c97c84a91bf2261a004cf8f1f460a047c140018002358c011803d2032002201ec03d1d7a008c01f800106ca01942b481fb25de14ac09081c1233207da01fc03d1d7a00046b1802302ee00dc977841d001100f60008d63030a13248688e428047000c0008d630e123e8c0138043008a07ec97785a9035e00f47d080491cc60d940f181c1038e3a346fe8123007e3e0c01181070e4a3e643af81990966181a024c003276a4bbc4ac86cb01ea043c47240458006039c0008d631d7a06142648e4327820dbc092855902c9010e000845a807b00046b180ef01e203e46fe8ebd026a071c1b240018006039ca098ebd007200f4731817903aa390c021856508aa1c247d180a11f0650545298f8f035e0f6408d81271d1a01146fe870d008e3d7407f804b04da00042f482e5009207842e58fa5040a39c416986df1e82484c13192df159d012e0018e8d07b206bc7d187091df609fc2e680490bc217947d283070cfe486426b81fd0175012612687eb0fd21d843d980fd082602ba023c3d91f4609dc1388efb0002173402885e9036e1fa41264045812e000ca0980e7007a05e472180390086159421780a08087000c07392f91bfa00e4a09803d02f2390c2b48f83009614ac02a8e1f1eba288c07780e10586398c0318ebd0e123e8c2d482811f423e3c20e842302a6406401b86c9011e06bc01d8df91f3207f4100809f09820e8c39881df1eed00f607390d11c86004400193c100724344a098ebd0aca0b0c97c810b03921c3496283c1083600847d14039a866000a01ac0030e1a039c662803d196608445ca802d125a00d4543822515060c548ae83d10d260bd414981d30f4e17442d785b10cb500d60018cc5007a32cc01a8039135a084449980431afe4cd404581a909964e7c117823d022222846f186e119e5010e662821109fa0e2c0558c0c807b00d401c8933086245ec9f5802d06aa04bc09c8237003900e601a81af005a33140068039007a01749eb8a87258a32ec0108cc5172a0c5492c8a830c92457466089a5009900f60068c6b00b240ca01cc00d005a) (q (ReplayFast.packedGroup 4 0xa0c07a800521920df41ba85bf27824df2002c0171691000e0008003000a00e400a8455125e09945128e1d124d000e01c80e7000e0054006802d007215240738002800f0004002c0e705864b1403e400382564f22000c0190026000c0058943032e075403180030032001c00581970026250c013801701ce0004012817f12ce01ec39287530ffa05bc002800907660d8c0a1400980060064003800b032e004c4a18039002a00ac00481af221d00060098017000209c4460892706fe02c48644001800e00e422b80010102000c00c800b032e00ac00a80e704fe007c01483b306e60044011886d0012003c33b801d057a070c010400f819206ac02f400981ce05940078009121e5012014c00b000e09fc1308003003e00e422b800100fe115400c8197004e005c37a801300560e0c7778345005e0084014867f2036222476f402f85d203640b8803d079e07847bd40118016203413f400b800e004c00b802b00720044005845708aa062c13680011182249c0589045087244f40538c63196e09143428042804f001c00c80030072009c008800b08ae33fc000400b8022087c00380170dea0064009802b0072005400185cb01ce0a14130802f18861a749c3824f05a6002c5a3851f1b8602a41e683828017039c0e58fdb031e259c85a80990016) (ReplayFast.packedGroup 0 0xc400d80030002099407a8195000a0dfc52583cc800b000413288c10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35583 : (runProg 6 (evenMask 217) (s35583,get4 s35583 0) p35583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h76 h79 h84 h91 h96 h98 h107 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3898,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R Z5021 u107 107),Z811,Z811⟩,⟨Z1736,(R (R Z5725 u48 48) u112 112),Z1736,Z1736⟩,⟨(R Z2660 u116 116),(R Z6998 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u84 Z186 84),Z4308,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5293 u48 48) u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1903,(R Z5815 u107 107),Z1903,Z1903⟩,⟨Z2877,Z7325,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4624 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z5409,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2079,Z6743,Z2079,Z2079⟩,⟨Z3255,(R (R Z7529 u28 28) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z553,(R (R (R Z4842 u48 48) u76 76) u112 112),Z553,Z553⟩,⟨(R u91 Z1389 91),(R (R Z5624 u96 96) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6866,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3503,(R (R Z7742 u28 28) u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4028 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,(R (R Z5041 u48 48) u112 112),Z871,Z871⟩,⟨(R Z1815 u107 107),(R (R (R Z5754 u48 48) u107 107) u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2689 u20 20),(R Z7060 u98 98),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z270,Z4416,Z270,Z270⟩,⟨Z1051,(R Z5342 u96 96),Z1051,Z1051⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5832,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z7410,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4663 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1212,Z5531,Z1212,Z1212⟩,⟨Z2151,Z6772,Z2151,Z2151⟩,⟨Z3327,(R (R Z7595 u28 28) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z632,(R Z4881 u76 76),Z632,Z632⟩,⟨Z1484,(R Z5648 u96 96),Z1484,Z1484⟩,⟨Z2441,Z6892,Z2441,Z2441⟩,⟨Z3609,(R Z7760 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4112,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R Z5199 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,Z5778,Z1831,Z1831⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7130 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4474,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,Z5367,Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R Z5849 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),(R Z7450 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z452,Z4708,Z452,Z452⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5569 u48 48) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2209,Z6815,Z2209,Z2209⟩,⟨Z3386,(R Z7647 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z679,Z4933,Z679,Z679⟩,⟨(R Z1578 u27 27),(R Z5677 u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2547 121),Z6925,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7822,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4260,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5256,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R (R Z5796 u48 48) u107 107) u112 112),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2854,(R (R Z7249 u28 28) u98 98),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),(R Z4556 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5388 u107 107),Z1129,Z1129⟩,⟨Z2030,Z5869,Z2030,Z2030⟩,⟨(R u128 Z3116 128),Z7483,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2267 u48 48),(R Z6842 u28 28),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3443,(R Z7694 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4988 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5699,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6965,Z2613,Z2613⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3984 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z821 1),(R Z5027 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1779,(R (R Z5735 u48 48) u112 112),Z1779,Z1779⟩,⟨(R Z2664 u116 116),(R Z7010 u98 98),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4372 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z1914,(R (R Z5819 u48 48) u112 112),Z1914,Z1914⟩,⟨Z2888,(R Z7355 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),Z4640,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5413,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z6754 u28 28),Z2083,Z2083⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7572,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z561,(R Z4857 u76 76),Z561,Z561⟩,⟨(R u91 Z1393 91),(R Z5630 u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2339,(R Z6876 u116 116),Z2339,Z2339⟩,⟨Z3519,(R (R (R Z7746 u28 28) u98 98) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z5045,Z884,Z884⟩,⟨Z1819,Z5762,Z1819,Z1819⟩,⟨Z2735,Z7070,Z2735,Z2735⟩⟩,⟨⟨Z287,(R (R Z4435 u96 96) u107 107),Z287,Z287⟩,⟨Z1058,Z5353,Z1058,Z1058⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5837,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7420,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4667 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,Z5545,Z1224,Z1224⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6788,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3353,Z7615,Z3353,Z3353⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z4886 u48 48) u76 76) u112 112),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5660,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z6896,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3632,(R (R Z7764 u28 28) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4200,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,Z5206,Z908,Z908⟩,⟨Z1835,Z5782,Z1835,Z1835⟩,⟨Z2826,(R (R Z7135 u28 28) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4488 u48 48) u112 112),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5376,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),Z5854,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7460,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,Z4720,Z459,Z459⟩,⟨(R u121 Z1280 121),Z5574,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z6819 u28 28),Z2242,Z2242⟩,⟨Z3413,Z7659,Z3413,Z3413⟩⟩,⟨⟨(R Z700 u110 110),Z4941,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1594,Z5685,Z1594,Z1594⟩,⟨Z2556,Z6931,Z2556,Z2556⟩,⟨Z3670,Z7827,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4276,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5270 u48 48) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1876,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1876,Z1876⟩,⟨Z2862,(R (R Z7255 u28 28) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z329 71),Z4568,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5393,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z6714,Z2053,Z2053⟩,⟨Z3231,(R Z7488 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z492 u76 76),(R Z4793 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1373 91),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z6846 u28 28) u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3449,Z7722,Z3449,Z3449⟩⟩,⟨⟨Z761,Z5000,Z761,Z761⟩,⟨(R Z1706 u98 98),Z5704,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2623,Z6975,Z2623,Z2623⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4004 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5031,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z5740,Z1790,Z1790⟩,⟨Z2669,Z7024,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1034,Z5312,Z1034,Z1034⟩,⟨Z1922,Z5823,Z1922,Z1922⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7360 u28 28) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4652 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1191,Z5417,Z1191,Z1191⟩,⟨(R u121 Z2115 121),Z6760,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z7587,Z3317,Z3317⟩⟩,⟨⟨Z606,(R Z4865 u76 76),Z606,Z606⟩,⟨(R u84 Z1435 84),(R (R (R Z5635 u48 48) u96 96) u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6884,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3545,(R Z7750 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4084,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),Z5051,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1823,(R (R Z5770 u48 48) u112 112),Z1823,Z1823⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7076,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z291,(R (R (R Z4444 u48 48) u96 96) u112 112),Z291,Z291⟩,⟨Z1067,Z5358,Z1067,Z1067⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z5841 u48 48) u112 112),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R Z7434 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4671 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5555 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2186 u98 98) u122 122),Z6795,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3372,Z7627,Z3372,Z3372⟩⟩,⟨⟨Z653,(R Z4892 u76 76),Z653,Z653⟩,⟨(R Z1499 u125 125),Z5666,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2512 57),Z6900,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,Z7786,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4225 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z5235 u96 96),Z917,Z917⟩,⟨Z1849,Z5786,Z1849,Z1849⟩,⟨Z2836,Z7195,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z312 7),Z4510,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5859,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7467 u98 98),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z464,(R Z4739 u76 76),Z464,Z464⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5579,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2250,Z6824,Z2250,Z2250⟩,⟨Z3420,Z7672,Z3420,Z3420⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4947,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5690 u48 48) u112 112),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6939,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3692,Z7837,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4288 u48 48) u112 112),Z141,Z141⟩,⟨(R u84 Z1002 84),Z5275,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,(R Z5807 u107 107),Z1893,Z1893⟩,⟨Z2866,Z7295,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z335 7),(R Z4600 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R (R Z5399 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,Z6719,Z2059,Z2059⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7505,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z515,(R (R (R Z4819 u48 48) u76 76) u112 112),Z515,Z515⟩,⟨(R u91 Z1377 91),(R Z5611 u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6856 u98 98),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3472,(R Z7732 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z780 u48 48),Z5010,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1724,(R (R Z5710 u48 48) u112 112),Z1724,Z1724⟩,⟨(R Z2635 u179 179),Z6981,(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4020 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z5037 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,Z5748,Z1797,Z1797⟩,⟨Z2677,Z7048,Z2677,Z2677⟩⟩,⟨⟨Z265,Z4400,Z265,Z265⟩,⟨Z1046,Z5334,Z1046,Z1046⟩,⟨Z1928,Z5827,Z1928,Z1928⟩,⟨(R u128 Z2924 128),Z7400,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z386,(R (R Z4658 u48 48) u112 112),Z386,Z386⟩,⟨(R Z1203 u20 20),(R Z5523 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z6766,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R Z7591 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z621,(R (R Z4870 u76 76) u107 107),Z621,Z621⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5641 u96 96),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2417,Z6888,Z2417,Z2417⟩,⟨Z3550,(R Z7754 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4096 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,Z5055,Z899,Z899⟩,⟨Z1827,Z5774,Z1827,Z1827⟩,⟨Z2761,(R Z7097 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z295,(R Z4456 u96 96),Z295,Z295⟩,⟨Z1074,Z5362,Z1074,Z1074⟩,⟨(R u7 Z1984 7),(R (R Z5845 u48 48) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R (R Z7445 u28 28) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z440,Z4692,Z440,Z440⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5563,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2196,Z6806,Z2196,Z2196⟩,⟨Z3380,Z7634,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4903 u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1557,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1557,Z1557⟩,⟨(R u121 Z2538 121),Z6920,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3647,(R (R Z7801 u98 98) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4240,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R (R Z5240 u48 48) u96 96) u112 112),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z5791 u107 107),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2850,Z7199,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4527 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R Z5384 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),Z5864,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7473,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z483,(R Z4746 u76 76),Z483,Z483⟩,⟨(R (R Z1336 u94 94) u122 122),Z5586,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2257,Z6836,Z2257,Z2257⟩,⟨Z3427,(R (R Z7689 u28 28) u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),Z4951,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5695,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6950,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3726,Z7850,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4300,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5284 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1898,(R Z5811 u107 107),Z1898,Z1898⟩,⟨Z2873,Z7301,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z339 7),(R Z4619 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5403,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,Z6730,Z2072,Z2072⟩,⟨(R u128 Z3245 128),Z7516,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z547,(R (R Z4836 u76 76) u96 96),Z547,Z547⟩,⟨(R u91 Z1384 91),(R (R Z5617 u96 96) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6862 u98 98),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3495,(R Z7737 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5017,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1731,Z5715,Z1731,Z1731⟩,⟨Z2656,(R (R Z6993 u28 28) u98 98),Z2656,Z2656⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3966,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,(R (R Z5732 u48 48) u112 112),Z1738,Z1738⟩,⟨(R Z2661 u116 116),(R (R Z6999 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z189 u76 76),Z4309,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5294 u48 48) u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1905,(R Z5816 u107 107),Z1905,Z1905⟩,⟨Z2878,Z7331,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),Z4628,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5410,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u112 112),Z6744,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3256,(R Z7530 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z555,(R Z4846 u76 76),Z555,Z555⟩,⟨(R u91 Z1390 91),(R (R (R Z5625 u48 48) u96 96) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2332,(R Z6867 u116 116),Z2332,Z2332⟩,⟨Z3505,(R (R Z7743 u28 28) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4036 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z5042,Z873,Z873⟩,⟨(R Z1816 u107 107),(R Z5756 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2690 u20 20),Z7061,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z271,Z4420,Z271,Z271⟩,⟨Z1053,(R (R (R Z5345 u48 48) u96 96) u112 112),Z1053,Z1053⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5833,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7413 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4664 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R (R Z5535 u48 48) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6783 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3328,(R Z7596 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z635,(R (R (R Z4883 u48 48) u76 76) u112 112),Z635,Z635⟩,⟨Z1485,(R Z5650 u96 96),Z1485,Z1485⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),(R Z6893 u98 98),(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3610,(R (R Z7761 u28 28) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R (R Z5201 u48 48) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1832,Z5779,Z1832,Z1832⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7132 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4480 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,Z5369,Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z5850 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),(R (R Z7451 u28 28) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z453,Z4712,Z453,Z453⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5570 u48 48) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2210 u171 171),(R Z6816 u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3388,(R Z7649 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z680,Z4935,Z680,Z680⟩,⟨(R Z1579 u27 27),(R Z5678 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7823,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4266,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),Z5257,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1871,Z1871⟩,⟨Z2855,(R Z7252 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4561 u48 48) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5389 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,Z5871,Z2036,Z2036⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7484 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4782 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1368 91),(R Z5594 u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2268 u48 48),(R Z6843 u28 28),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3445,(R (R Z7695 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R Z4989 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5700,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2616,Z6970,Z2616,Z2616⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3988 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z5028 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,(R (R Z5736 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2665,Z7016,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4374,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,Z5305,Z1027,Z1027⟩,⟨Z1919,(R (R Z5820 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2897,(R Z7356 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z364 71),Z4644,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,Z5414,Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R Z6756 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7577,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z564,(R (R (R Z4861 u48 48) u76 76) u112 112),Z564,Z564⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6878,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3521,(R (R Z7747 u28 28) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z5046,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1820,Z5764,Z1820,Z1820⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7072 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z288,(R Z4440 u96 96),Z288,Z288⟩,⟨Z1060,(R Z5354 u107 107),Z1060,Z1060⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5838 u48 48) u112 112),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u121 Z2955 121),(R Z7421 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4668 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),Z5547,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2166,Z6789,Z2166,Z2166⟩,⟨Z3355,Z7617,Z3355,Z3355⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z4887 u48 48) u76 76) u112 112),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5661,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2453 u79 79) u107 107),Z6897,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3633,(R (R Z7766 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4204 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z5207,Z909,Z909⟩,⟨Z1836,Z5783,Z1836,Z1836⟩,⟨Z2827,Z7158,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z308 7),Z4494,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5377,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2007 71),Z5855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7461 u98 98),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z460,Z4724,Z460,Z460⟩,⟨Z1288,Z5575,Z1288,Z1288⟩,⟨Z2244,Z6820,Z2244,Z2244⟩,⟨Z3415,(R Z7663 u98 98),Z3415,Z3415⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4943 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u91 Z1597 91),(R (R Z5687 u48 48) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,Z6934,Z2560,Z2560⟩,⟨Z3689,(R Z7828 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4278 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z5271,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1877,(R (R (R Z5801 u48 48) u107 107) u112 112),Z1877,Z1877⟩,⟨Z2863,(R Z7256 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),Z4580,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5396,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u48 48),Z6715,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7491 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z493,(R Z4794 u76 76),Z493,Z493⟩,⟨(R u91 Z1374 91),(R Z5606 u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6847 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3469,Z7724,Z3469,Z3469⟩⟩,⟨⟨Z770,Z5001,Z770,Z770⟩,⟨Z1718,Z5705,Z1718,Z1718⟩,⟨Z2630,Z6976,Z2630,Z2630⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4008 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5032,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z5741,Z1791,Z1791⟩,⟨Z2671,(R Z7025 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4388 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,Z5328,Z1038,Z1038⟩,⟨Z1923,Z5824,Z1923,Z1923⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7369,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4654 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R (R Z5512 u96 96) u107 107),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z6761,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z7588 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z609,(R Z4866 u76 76),Z609,Z609⟩,⟨Z1447,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1447,Z1447⟩,⟨Z2401,Z6885,Z2401,Z2401⟩,⟨Z3546,(R Z7751 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),Z5052,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1824,(R (R Z5771 u48 48) u112 112),Z1824,Z1824⟩,⟨(R (R Z2745 u61 61) u181 181),Z7077,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨Z292,(R Z4446 u96 96),Z292,Z292⟩,⟨Z1070,Z5359,Z1070,Z1070⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z5842 u48 48) u112 112),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7439,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4672 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z5557 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z6796 u28 28),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3373,(R Z7630 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z654,(R Z4896 u76 76),Z654,Z654⟩,⟨Z1553,Z5668,Z1553,Z1553⟩,⟨(R u57 Z2516 57),Z6905,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3642,Z7791,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4226 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5237 u96 96),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1851,Z5787,Z1851,Z1851⟩,⟨Z2839,Z7196,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z314 7),Z4512,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5381,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z5860,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z7469,Z3071,Z3071⟩⟩,⟨⟨Z472,(R Z4741 u76 76),Z472,Z472⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5582,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2251,Z6826,Z2251,Z2251⟩,⟨Z3422,Z7677,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),Z4948,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5691 u48 48) u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6940,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3694,(R Z7844 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4292,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),Z5276,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1894,(R Z5808 u107 107),Z1894,Z1894⟩,⟨Z2868,(R Z7297 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R Z4613 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R (R Z5400 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2062,Z6720,Z2062,Z2062⟩,⟨(R (R Z3237 u61 61) u191 191),Z7506,(R (R Z3237 u61 61) u191 191),(R (R Z3237 u61 61) u191 191)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4824 u76 76),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1378 91),(R Z5613 u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2295,(R Z6858 u98 98),Z2295,Z2295⟩,⟨Z3475,(R (R Z7733 u28 28) u98 98),Z3475,Z3475⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z5014 u48 48) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1726,Z5711,Z1726,Z1726⟩,⟨Z2651,Z6983,Z2651,Z2651⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4022 u48 48) u76 76) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5038 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1803,Z5749,Z1803,Z1803⟩,⟨Z2678,Z7049,Z2678,Z2678⟩⟩,⟨⟨Z267,Z4404,Z267,Z267⟩,⟨Z1047,Z5336,Z1047,Z1047⟩,⟨Z1931,Z5829,Z1931,Z1931⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7401 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z387,(R (R Z4659 u48 48) u112 112),Z387,Z387⟩,⟨(R Z1205 u20 20),(R (R Z5525 u48 48) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2131 u107 107),Z6767,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3323,(R Z7592 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z623,(R (R Z4871 u76 76) u107 107),Z623,Z623⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5642 u96 96),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2423 u48 48),Z6889,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3551,(R Z7755 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4100,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),Z5056,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1828,Z5775,Z1828,Z1828⟩,⟨Z2764,(R Z7108 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z296,(R Z4460 u96 96),Z296,Z296⟩,⟨Z1075,Z5363,Z1075,Z1075⟩,⟨(R u7 Z1986 7),(R (R Z5846 u48 48) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R Z7446 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z443,Z4696,Z443,Z443⟩,⟨(R u121 Z1268 121),(R (R Z5566 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z6808 u28 28),Z2198,Z2198⟩,⟨Z3382,Z7636,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4921,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1562,(R Z5674 u107 107),Z1562,Z1562⟩,⟨(R u121 Z2541 121),(R Z6922 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R Z7808 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4244,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z943 u27 27),(R Z5245 u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z5793 u107 107),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2851,(R Z7205 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4528 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5385 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z5866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7476,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z484,(R Z4748 u76 76),Z484,Z484⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5587 u96 96),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2258,Z6838,Z2258,Z2258⟩,⟨Z3428,(R Z7690 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4972 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5696,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z6953,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨Z3727,(R Z7852 u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4302,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1013 84),(R (R Z5285 u48 48) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1899,(R Z5812 u107 107),Z1899,Z1899⟩,⟨Z2874,Z7303,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4621 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5404,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2075,Z6732,Z2075,Z2075⟩,⟨(R u128 Z3246 128),(R Z7526 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z548,(R (R Z4837 u76 76) u96 96),Z548,Z548⟩,⟨(R u91 Z1385 91),(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6863,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R (R Z7739 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z5018,(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1732,Z5716,Z1732,Z1732⟩,⟨Z2657,(R Z6995 u28 28),Z2657,Z2657⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3973 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5023 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R (R Z5733 u48 48) u112 112),Z1765,Z1765⟩,⟨(R Z2662 u116 116),(R Z7000 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z194,Z4310,Z194,Z194⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5296 u48 48) u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1908,(R (R Z5817 u48 48) u112 112),Z1908,Z1908⟩,⟨Z2884,Z7342,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z361 71),Z4632,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5411,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u112 112),Z6748,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3257,(R Z7568 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z557,(R Z4847 u76 76),Z557,Z557⟩,⟨(R u91 Z1391 91),(R Z5627 u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2334,Z6868,Z2334,Z2334⟩,⟨Z3506,(R (R Z7744 u28 28) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4040 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z5043,Z882,Z882⟩,⟨(R Z1817 u107 107),(R Z5759 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2691 u20 20),Z7062,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z285,(R Z4422 u96 96),Z285,Z285⟩,⟨Z1054,(R Z5349 u96 96),Z1054,Z1054⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5834,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z7418,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4665 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z5540,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6785 u98 98),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3351,Z7612,Z3351,Z3351⟩⟩,⟨⟨Z644,(R (R (R Z4884 u48 48) u76 76) u112 112),Z644,Z644⟩,⟨Z1487,(R Z5652 u96 96),Z1487,Z1487⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z6894,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3611,(R Z7762 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z5203,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1833,Z5780,Z1833,Z1833⟩,⟨(R Z2771 u125 125),(R Z7133 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4484,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z5373 u107 107),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R (R Z5851 u48 48) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),(R Z7452 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z454,Z4716,Z454,Z454⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5572,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2213 u171 171),Z6817,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3390,(R (R Z7650 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z683,Z4936,Z683,Z683⟩,⟨(R u91 Z1590 91),(R Z5679 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2550 121),Z6928,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3666,(R Z7825 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4272,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R Z5261 u48 48) u112 112),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1873,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1873,Z1873⟩,⟨Z2856,(R Z7253 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4562 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R Z5390 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,Z5872,Z2042,Z2042⟩,⟨Z3211,(R Z7486 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z489 u76 76),(R Z4787 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1369 91),(R Z5596 u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2282,(R Z6844 u28 28),Z2282,Z2282⟩,⟨Z3446,(R Z7696 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),Z4992,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5701,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6972 u28 28),Z2619,Z2619⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3996 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z828 1),(R (R Z5029 u48 48) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,(R (R Z5737 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2667,Z7021,Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4380,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1030,Z5308,Z1030,Z1030⟩,⟨Z1920,(R (R Z5821 u48 48) u112 112),Z1920,Z1920⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7357 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4649 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5415,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6758,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7578 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z4862 u76 76),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u91 Z1424 91),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6879 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3522,(R Z7748 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4068,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z5047,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1821,(R (R Z5768 u48 48) u112 112),Z1821,Z1821⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7074 u98 98),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z289,(R (R (R Z4442 u48 48) u96 96) u112 112),Z289,Z289⟩,⟨Z1062,(R (R Z5356 u48 48) u112 112),Z1062,Z1062⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z5839 u48 48) u112 112),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u121 Z2956 121),Z7422,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4669 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u96 96),Z5549,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z6790,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3357,Z7622,Z3357,Z3357⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4888 u48 48) u76 76) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5662,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,⟨Z3635,(R Z7767 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4205,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,(R (R Z5228 u48 48) u112 112),Z910,Z910⟩,⟨Z1837,Z5784,Z1837,Z1837⟩,⟨Z2830,(R Z7168 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z309 7),Z4498,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5378,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2010 71),Z5856,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3055 121),(R Z7463 u98 98),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z461,Z4728,Z461,Z461⟩,⟨Z1296,Z5576,Z1296,Z1296⟩,⟨Z2245,Z6822,Z2245,Z2245⟩,⟨Z3417,Z7667,Z3417,Z3417⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4945 u48 48) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5688 u48 48) u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2576,(R Z6936 u28 28),Z2576,Z2576⟩,⟨Z3690,(R Z7830 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4284,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z5272,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1879,(R Z5805 u107 107),Z1879,Z1879⟩,⟨Z2864,(R Z7271 u98 98),Z2864,Z2864⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4594 u48 48) u107 107) u112 112),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1143 7),(R (R Z5397 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2056 u48 48),Z6716,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7502 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z500,(R Z4796 u76 76),Z500,Z500⟩,⟨(R u91 Z1375 91),(R (R Z5608 u96 96) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6850,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3470,Z7727,Z3470,Z3470⟩⟩,⟨⟨Z772,Z5006,Z772,Z772⟩,⟨Z1720,Z5706,Z1720,Z1720⟩,⟨Z2632,Z6978,Z2632,Z2632⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4012 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5034,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,Z5744,Z1792,Z1792⟩,⟨Z2672,Z7026,Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,(R Z5331 u107 107),Z1041,Z1041⟩,⟨Z1924,Z5825,Z1924,Z1924⟩,⟨(R u128 Z2912 128),Z7382,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4655 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1197,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z6764,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,(R (R Z7589 u28 28) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z615,(R (R Z4868 u76 76) u107 107),Z615,Z615⟩,⟨Z1461,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1461,Z1461⟩,⟨Z2413,Z6886,Z2413,Z2413⟩,⟨Z3547,(R (R Z7752 u28 28) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4094 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z5053,Z895,Z895⟩,⟨Z1825,(R (R Z5772 u48 48) u112 112),Z1825,Z1825⟩,⟨Z2757,Z7078,Z2757,Z2757⟩⟩,⟨⟨Z293,(R Z4448 u96 96),Z293,Z293⟩,⟨Z1072,Z5360,Z1072,Z1072⟩,⟨Z1977,(R (R Z5843 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7440,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4680,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z5560,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z6803,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3375,Z7631,Z3375,Z3375⟩⟩,⟨⟨Z657,(R Z4899 u76 76),Z657,Z657⟩,⟨Z1555,Z5670,Z1555,Z1555⟩,⟨(R u57 Z2518 57),Z6911,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z7798 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4228 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R Z5238 u96 96) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1853,Z5788,Z1853,Z1853⟩,⟨Z2840,Z7197,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z315 7),Z4524,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z5382 u107 107),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5861,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3079,Z7471,Z3079,Z3079⟩⟩,⟨⟨Z473,(R (R (R Z4744 u48 48) u76 76) u112 112),Z473,Z473⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5583,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2252,Z6828,Z2252,Z2252⟩,⟨Z3424,Z7681,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),Z4949,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5692 u48 48) u112 112),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6942,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3696,(R Z7846 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,Z4296,Z163,Z163⟩,⟨(R u84 Z1007 84),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1895,(R Z5809 u107 107),Z1895,Z1895⟩,⟨Z2869,(R Z7299 u98 98),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z337 7),(R Z4616 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R (R Z5401 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2068,Z6725,Z2068,Z2068⟩,⟨(R u128 Z3243 128),(R Z7512 u28 28),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1379 91),(R Z5615 u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2310,(R Z6859 u98 98),Z2310,Z2310⟩,⟨Z3488,(R Z7734 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z783 u48 48),Z5015,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1729,Z5712,Z1729,Z1729⟩,⟨Z2652,Z6986,Z2652,Z2652⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4023 u48 48) u76 76) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R (R Z5039 u48 48) u112 112),Z859,Z859⟩,⟨(R Z1813 u107 107),Z5750,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2680,Z7056,Z2680,Z2680⟩⟩,⟨⟨Z268,Z4408,Z268,Z268⟩,⟨Z1049,Z5338,Z1049,Z1049⟩,⟨Z1937,Z5830,Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z7407,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4660 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z5528,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,Z6768,Z2136,Z2136⟩,⟨Z3325,(R Z7593 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z625,(R (R Z4874 u76 76) u107 107),Z625,Z625⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5645 u96 96),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2425 u48 48),Z6890,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3559,(R Z7758 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z4104,Z35,Z35⟩,⟨(R u84 Z902 84),Z5196,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1829,Z5776,Z1829,Z1829⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7128 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z297,(R Z4464 u96 96),Z297,Z297⟩,⟨Z1076,(R Z5364 u107 107),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R (R Z5847 u48 48) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z7448 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z446,Z4704,Z446,Z446⟩,⟨(R u121 Z1270 121),(R (R Z5567 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,(R Z6810 u98 98),Z2204,Z2204⟩,⟨Z3384,Z7642,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4929,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1563,(R Z5675 u107 107),Z1563,Z1563⟩,⟨(R u121 Z2542 121),Z6923,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R (R Z7810 u98 98) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5249 u107 107),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z5794 u107 107),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2852,(R Z7217 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z319 71),Z4540,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5386 u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),Z5867,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7480,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z485,(R Z4749 u76 76),Z485,Z485⟩,⟨(R Z1338 u122 122),(R Z5588 u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2262,(R (R Z6840 u28 28) u98 98),Z2262,Z2262⟩,⟨Z3430,(R Z7692 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),Z4977,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5697,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z6961 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3729⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4304,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1017 84),Z5290,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1900,(R Z5813 u107 107),Z1900,Z1900⟩,⟨Z2875,Z7304,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4622 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z5406,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u112 112),Z6733,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u128 Z3247 128),(R Z7527 u28 28),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z550,(R Z4838 u76 76),Z550,Z550⟩,⟨(R u91 Z1386 91),(R (R Z5621 u96 96) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6864,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7740 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5019,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1734,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1734,Z1734⟩,⟨Z2658,(R Z6996 u28 28),Z2658,Z2658⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3976 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),(R Z5025 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1773,(R (R Z5734 u48 48) u112 112),Z1773,Z1773⟩,⟨(R Z2663 u116 116),Z7003,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4312,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5297 u48 48) u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1911,(R (R Z5818 u48 48) u112 112),Z1911,Z1911⟩,⟨Z2885,Z7352,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z362 71),Z4636,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5412,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u112 112),Z6752,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R Z3263 u125 125),Z7571,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z559,(R (R (R Z4852 u48 48) u76 76) u112 112),Z559,Z559⟩,⟨(R u91 Z1392 91),(R Z5628 u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2336,Z6874,Z2336,Z2336⟩,⟨Z3517,(R (R Z7745 u28 28) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4044 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z5044,Z883,Z883⟩,⟨Z1818,(R (R Z5761 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2719,Z7064,Z2719,Z2719⟩⟩,⟨⟨Z286,(R Z4428 u96 96),Z286,Z286⟩,⟨Z1056,(R Z5350 u96 96),Z1056,Z1056⟩,⟨Z1954,Z5836,Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z7419,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4666 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),(R (R Z5544 u48 48) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6786,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3352,Z7613,Z3352,Z3352⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4885 u48 48) u76 76) u112 112),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1490,Z5657,Z1490,Z1490⟩,⟨(R (R Z2451 u79 79) u112 112),Z6895,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3613,(R Z7763 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4192,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,Z5204,Z907,Z907⟩,⟨Z1834,Z5781,Z1834,Z1834⟩,⟨Z2825,(R Z7134 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4486 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5375 u48 48) u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),(R (R Z5852 u48 48) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z7454,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z456,Z4719,Z456,Z456⟩,⟨(R u121 Z1279 121),Z5573,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2215 u171 171),Z6818,(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3412,(R Z7651 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z689,Z4940,Z689,Z689⟩,⟨(R u91 Z1592 91),(R (R Z5680 u48 48) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2551 121),Z6929,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3668,Z7826,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4274,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z958 91),Z5266,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1874,(R (R (R Z5799 u48 48) u107 107) u112 112),Z1874,Z1874⟩,⟨Z2858,(R Z7254 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4563 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z5391,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u48 48),Z6713,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3228,Z7487,Z3228,Z3228⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4792 u48 48) u76 76) u112 112),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1372 91),(R Z5597 u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6845 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3447,Z7717,Z3447,Z3447⟩⟩,⟨⟨Z758,(R (R Z4995 u48 48) u112 112),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5702,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6973,Z2620,Z2620⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4002 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z5030,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5738,Z1788,Z1788⟩,⟨Z2668,Z7023,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4384,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z5310,Z1032,Z1032⟩,⟨Z1921,(R (R Z5822 u48 48) u112 112),Z1921,Z1921⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7358 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4650 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,Z5416,Z1184,Z1184⟩,⟨(R u57 Z2095 57),Z6759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),Z7581,(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨Z599,(R Z4863 u76 76),Z599,Z599⟩,⟨(R u91 (R u84 Z1429 84) 91),(R (R (R Z5634 u48 48) u96 96) u112 112),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6883 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3524,(R Z7749 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z5049,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,(R (R Z5769 u48 48) u112 112),Z1822,Z1822⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7075,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z290,(R (R (R Z4443 u48 48) u96 96) u112 112),Z290,Z290⟩,⟨Z1064,Z5357,Z1064,Z1064⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5840 u48 48) u112 112),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7430,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4670 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1235,Z1235⟩,⟨(R (R Z2185 u110 110) u122 122),Z6794,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3359,Z7626,Z3359,Z3359⟩⟩,⟨⟨Z652,(R Z4891 u76 76),Z652,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5665 u48 48) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z6899 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3637,(R (R Z7768 u28 28) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4224,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,Z5233,Z915,Z915⟩,⟨Z1838,Z5785,Z1838,Z1838⟩,⟨Z2832,(R Z7192 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z310 7),Z4506,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,Z5379,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z5858,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7465 u98 98),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z462,Z4732,Z462,Z462⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5577,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2246,Z6823,Z2246,Z2246⟩,⟨Z3418,Z7668,Z3418,Z3418⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4946,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1614,(R (R Z5689 u48 48) u112 112),Z1614,Z1614⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6938 u98 98),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3691,Z7831,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4286 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),Z5273,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1885,(R Z5806 u107 107),Z1885,Z1885⟩,⟨Z2865,Z7275,Z2865,Z2865⟩⟩,⟨⟨Z334,(R (R (R Z4595 u48 48) u107 107) u112 112),Z334,Z334⟩,⟨(R u7 Z1145 7),(R (R Z5398 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2057,Z6717,Z2057,Z2057⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7503,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4797 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1376 91),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6855,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3471,(R Z7730 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z779,Z5008,Z779,Z779⟩,⟨Z1723,Z5707,Z1723,Z1723⟩,⟨(R Z2634 u179 179),Z6979,(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4016 u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5036 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,Z5745,Z1794,Z1794⟩,⟨Z2674,(R Z7043 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z247,(R (R Z4396 u48 48) u112 112),Z247,Z247⟩,⟨Z1044,(R (R Z5333 u48 48) u112 112),Z1044,Z1044⟩,⟨Z1925,Z5826,Z1925,Z1925⟩,⟨Z2914,Z7387,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4656 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,(R Z5519 u96 96),Z1202,Z1202⟩,⟨(R u121 Z2126 121),Z6765,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,(R Z7590 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z620,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),Z620,Z620⟩,⟨Z1464,(R Z5638 u96 96),Z1464,Z1464⟩,⟨Z2415,Z6887,Z2415,Z2415⟩,⟨Z3548,(R Z7753 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4095 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z5054,Z897,Z897⟩,⟨Z1826,(R (R Z5773 u48 48) u112 112),Z1826,Z1826⟩,⟨Z2758,Z7079,Z2758,Z2758⟩⟩,⟨⟨Z294,(R Z4452 u96 96),Z294,Z294⟩,⟨Z1073,Z5361,Z1073,Z1073⟩,⟨(R u7 Z1981 7),(R (R Z5844 u48 48) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7443,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨(R Z1256 u27 27),Z5562,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2194,Z6805,Z2194,Z2194⟩,⟨Z3376,(R Z7633 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z663,(R Z4901 u76 76),Z663,Z663⟩,⟨Z1556,Z5671,Z1556,Z1556⟩,⟨(R u121 Z2535 121),Z6917,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R Z7799 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4236,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5239 u96 96),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1862,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1862,Z1862⟩,⟨Z2848,Z7198,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4526 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5383 u48 48) u107 107) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z5862,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7472 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z476,(R Z4745 u76 76),Z476,Z476⟩,⟨Z1322,Z5584,Z1322,Z1322⟩,⟨Z2256,(R Z6831 u98 98),Z2256,Z2256⟩,⟨Z3425,Z7682,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),Z4950,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5693,Z1659,Z1659⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z6943,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,⟨Z3725,(R Z7849 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4298,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5283 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1897,(R Z5810 u107 107),Z1897,Z1897⟩,⟨Z2872,Z7300,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z338 7),(R Z4617 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R (R Z5402 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,Z6728,Z2069,Z2069⟩,⟨(R u128 Z3244 128),Z7513,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4835 u76 76) u96 96),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u91 Z1381 91),(R Z5616 u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2313,(R (R Z6861 u98 98) u116 116),Z2313,Z2313⟩,⟨Z3491,(R Z7736 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5016,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1730,Z5713,Z1730,Z1730⟩,⟨Z2655,Z6991,Z2655,Z2655⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4024 u48 48) u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z5040 u48 48) u112 112),Z864,Z864⟩,⟨Z1814,Z5752,Z1814,Z1814⟩,⟨Z2683,(R Z7058 u28 28),Z2683,Z2683⟩⟩,⟨⟨Z269,Z4412,Z269,Z269⟩,⟨Z1050,(R Z5340 u96 96),Z1050,Z1050⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5831,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),Z7408,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4662 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z5530,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2140,(R Z6769 u28 28),Z2140,Z2140⟩,⟨Z3326,(R Z7594 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z631,(R (R (R Z4876 u48 48) u76 76) u112 112),Z631,Z631⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5646 u96 96),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2427,(R Z6891 u28 28),Z2427,Z2427⟩,⟨Z3606,(R Z7759 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4108,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z5198,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1830,Z5777,Z1830,Z1830⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7129 u28 28) u98 98),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z298,Z4473,Z298,Z298⟩,⟨Z1077,(R (R Z5366 u48 48) u112 112),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R (R Z5848 u48 48) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z7449 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z450,Z4706,Z450,Z450⟩,⟨(R u121 Z1271 121),(R (R Z5568 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6811,Z2207,Z2207⟩,⟨Z3385,(R Z7645 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4930 u48 48) u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1574 u27 27),(R Z5676 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2544 121),(R Z6924 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,(R (R Z7813 u98 98) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4252,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z947 84),(R (R Z5251 u48 48) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1869 u116 116),(R Z5795 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2853,Z7247,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z321 71),Z4548,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5387 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2024,Z5868,Z2024,Z2024⟩,⟨(R u128 Z3103 128),Z7482,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z486,(R Z4774 u76 76),Z486,Z486⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5589 u96 96) u107 107),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2264 u48 48),(R Z6841 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3441,(R Z7693 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R Z4983 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5698,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z6964,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,Z3732⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4306,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5292 u48 48) u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1902,(R Z5814 u107 107),Z1902,Z1902⟩,⟨Z2876,(R Z7322 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4623 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5407,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u112 112),(R Z6738 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3254,(R Z7528 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z551,(R Z4839 u76 76),Z551,Z551⟩,⟨(R u91 Z1388 91),(R (R Z5623 u96 96) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6865,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3501,(R (R Z7741 u28 28) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z5020,(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1735,(R Z5723 u107 107),Z1735,Z1735⟩,⟨Z2659,(R Z6997 u28 28),Z2659,Z2659⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35583 ok35583)
