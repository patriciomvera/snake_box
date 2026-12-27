import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s21486 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 83568521084952) (lf 286731) (lf 286731)) (node (lf 11879637129) (lf 1035933474257109050) (lf 11879637129) (lf 11879637129)) (node (lf 5973385241) (lf 107761266884616) (lf 5973385241) (lf 5973385241)) (lf 3440925)) (node (node (lf 139275) (lf 8855464059666025971736) (lf 139275) (lf 139275)) (node (lf 35737416605713) (lf 1080989262411497556) (lf 35737416605713) (lf 35737416605713)) (node (lf 7181492323) (lf 7010456383720266088468) (lf 7181492323) (lf 7181492323)) (lf 3441003)) (node (node (lf 84023517546408279781031942) (lf 1008926169741606940) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559221) (lf 1080989263351119972) (lf 12953559221) (lf 12953559221)) (node (lf 1941733) (lf 972865486348484640) (lf 1941733) (lf 1941733)) (lf 9329164316)) (node (node (lf 6375596055) (lf 8412580087702768582708) (lf 6375596055) (lf 6375596055)) (node (lf 14698537163) (lf 1130525563401519142) (lf 14698537163) (lf 14698537163)) (node (lf 8523800631) (lf 972881979022901310) (lf 8523800631) (lf 8523800631)) (lf 136348770959418))) (node (node (node (lf 872488965) (lf 6715425574329711493144) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438154) (lf 1080989262411497530) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6376087627) (lf 8191237149027105013768) (lf 6376087627) (lf 6376087627)) (lf 3326251)) (node (node (lf 927837190414745734) (lf 981883680853491740) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16174686353) (lf 9150566962934502342742) (lf 16174686353) (lf 16174686353)) (node (lf 1099004218327990436) (lf 7969849205141493235732) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3449251)) (node (node (lf 48929945346057) (lf 1080990361923141660) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 16845438984) (lf 1581121) (lf 1581121)) (node (lf 131407411994831) (lf 11140726822) (lf 131407411994831) (lf 131407411994831)) (lf 98959939239947)) (node (node (lf 105563922038928) (lf 9150593965840568942644) (lf 105563922038928) (lf 105563922038928)) (node (lf 6376005711) (lf 2056262) (lf 6376005711) (lf 6376005711)) (lf 140754200461528) (lf 119852807913483))) (node (node (node (lf 7231862348606289805445) (lf 819738703521300504) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1116998268757901376) (lf 95119232770189) (lf 95119232770189)) (node (lf 794653) (lf 693631313126834188) (lf 794653) (lf 794653)) (lf 3424567)) (node (node (lf 792721505079361672) (lf 100064014286876) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387137825643986964) (lf 8855446081551400173658) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7584145509) (lf 7010483408616565243930) (lf 7584145509) (lf 7584145509)) (lf 83572212531224)) (node (node (lf 720660063086346376) (lf 1026915279751823404) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 16845553686) (lf 14161584323) (lf 14161584323)) (node (lf 140753663541424) (lf 111062486171696) (lf 140753663541424) (lf 140753663541424)) (lf 100064886734902)) (node (node (lf 8338730055520019054755) (lf 8043645207327418089526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430134467) (lf 1130525565817438282) (lf 14430134467) (lf 14430134467)) (lf 17249018097) (lf 1035947770123173978))) (node (node (node (lf 106507) (lf 1035911484024717336) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 1080981565829988436) (lf 7449468971) (lf 7449468971)) (node (lf 122610177982670) (lf 7010555458514021908492) (lf 122610177982670) (lf 122610177982670)) (lf 3547567)) (node (node (lf 29139004497941) (lf 1053947873035026460) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503480342) (lf 1026943868799320160) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 13355938164155175485482) (lf 7969903251635556663322) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 119856096296988)) (node (node (lf 18143888236557) (lf 819754092120686644) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436399625) (lf 137999044706330) (lf 5436399625) (lf 5436399625)) (node (lf 2056403) (lf 118760812511306) (lf 2056403) (lf 2056403)) (lf 105557411708939)) (node (node (lf 125905692565637) (lf 8486484158687564480566) (lf 125905692565637) (lf 125905692565637)) (node (lf 1108007568621101266) (lf 7231817306008113594376) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3195149) (lf 125352782102539)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035911484024258584) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 123151745450042) (lf 96768164659336) (lf 96768164659336)) (node (lf 66526963769369) (lf 118756383326216) (lf 66526963769369) (lf 66526963769369)) (lf 3244321)) (node (node (lf 385035) (lf 9150666008041444212760) (lf 385035) (lf 385035)) (node (lf 11216124835161333678096) (lf 1080990361923141716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15369789603) (lf 6493974571253223391252) (lf 15369789603) (lf 15369789603)) (lf 3244399)) (node (node (lf 118209782145171) (lf 1026943867054456860) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 9150666050922397696102) (lf 1564735) (lf 1564735)) (node (lf 62129856929895) (lf 8781415881189735350308) (lf 62129856929895) (lf 62129856929895)) (lf 94567328596012)) (node (node (lf 35736342732825) (lf 1008905279020630068) (lf 35736342732825) (lf 35736342732825)) (node (lf 15772377291) (lf 1130507971483648042) (lf 15772377291) (lf 15772377291)) (node (lf 16712130791) (lf 8781623061066245931070) (lf 16712130791) (lf 16712130791)) (lf 105562445086784))) (node (node (node (lf 2483200005) (lf 8043591147639215128600) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 126452293746746) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033349713947) (lf 972852292208951304) (lf 50033349713947) (lf 50033349713947)) (lf 3457325)) (node (node (lf 2214731785) (lf 1053941275965161500) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 8855446079352376918102) (lf 3691421747) (lf 3691421747)) (node (lf 6913024071) (lf 87970996813846) (lf 6913024071) (lf 6913024071)) (lf 3416479)) (node (node (lf 48930482233353) (lf 1117024657037197340) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926222913568) (lf 137997836746760) (lf 175926222913568) (lf 175926222913568)) (node (lf 8855513644349823500462) (lf 909818389160575014) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 98965375320116)) (node (node (lf 1008911880453030032) (lf 8855473082258443518004) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 7449862223) (lf 16846143582) (lf 7449862223) (lf 7449862223)) (lf 2056429) (lf 128649974677515))) (node (node (node (lf 581639) (lf 1026904284635545624) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 8634085138372831739968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 69825498701915) (lf 6493974566855176880140) (lf 69825498701915) (lf 69825498701915)) (lf 3440955)) (node (node (lf 1812127763) (lf 123151745237020) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 1026940570264436826) (lf 99517816152213) (lf 99517816152213)) (node (lf 925799) (lf 7010510430214329516058) (lf 925799) (lf 925799)) (lf 98959536390155)) (node (node (lf 972865490711117960) (lf 1008900880974118956) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1613893) (lf 137998776270870) (lf 1613893) (lf 1613893)) (node (lf 811091) (lf 107764890763326) (lf 811091) (lf 811091)) (lf 981884783653765174)) (node (node (lf 55528894275589) (lf 864791192469504054) (lf 55528894275589) (lf 55528894275589)) (node (lf 981902380672499858) (lf 1130525566756962392) (lf 981902380672499858) (lf 981902380672499858)) (lf 17248952513) (lf 1117012563684425818))) (node (node (node (lf 1155211) (lf 83571340115992) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1026940568519524436) (lf 11879702699) (lf 11879702699)) (node (lf 53332689952801) (lf 111060070252556) (lf 53332689952801) (lf 53332689952801)) (lf 3293515)) (node (node (lf 83418980732527781374738436) (lf 117653516222492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974220161190) (lf 8855491120846208843872) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224444023324234498250) (lf 10737991712) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 125353654517788)) (node (node (lf 18143888187405) (lf 8412535051706494795828) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973352517) (lf 1130507970812559392) (lf 5973352517) (lf 5973352517)) (node (lf 1728691) (lf 122060286967896) (lf 1728691) (lf 1728691)) (lf 117657073008698)) (node (node (lf 10846928735012479320070) (lf 9150593966940080570422) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1108007568621101206) (lf 7010510420318724866056) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3244303) (lf 126453166358630)))) (node (node (node (node (lf 1597573) (lf 83571339657240) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 8456405050) (lf 1400875) (lf 1400875)) (node (lf 136903762043033) (lf 7453340364479616499720) (lf 136903762043033) (lf 136903762043033)) (lf 3260711)) (node (node (lf 1187979) (lf 1026915279751708700) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 1117021358502264916) (lf 16174686383) (lf 16174686383)) (node (lf 15772442819) (lf 7969714097152671875092) (lf 15772442819) (lf 15772442819)) (lf 3482023)) (node (node (lf 963870386017198214) (lf 1117015860944044060) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 69823216705591) (lf 1117024657439916144) (lf 69823216705591) (lf 69823216705591)) (node (lf 69826438324327) (lf 111061680865316) (lf 69826438324327) (lf 69826438324327)) (lf 1008900883859898412)) (node (node (lf 53328528744465) (lf 1080962874132299828) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624713357) (lf 1130525563669954602) (lf 13624713357) (lf 13624713357)) (node (lf 16577781943) (lf 972885277557784644) (lf 16577781943) (lf 16577781943)) (lf 1008911878976176192))) (node (node (node (lf 11074084997) (lf 8855247886883911794712) (lf 11074084997) (lf 11074084997)) (node (lf 11068262641749675245580) (lf 131949851967546) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1126021967331868826) (lf 7010429357724455305228) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309873)) (node (node (lf 5436088337) (lf 100059450884124) (lf 5436088337) (lf 5436088337)) (node (lf 3691405331) (lf 9150611998930776129622) (lf 3691405331) (lf 3691405331)) (node (lf 6912794663) (lf 10066903062) (lf 6912794663) (lf 6912794663)) (lf 3441023)) (node (node (lf 119307280507029) (lf 8412526040109193527340) (lf 119307280507029) (lf 119307280507029)) (node (lf 141300197630113) (lf 1130534357749841932) (lf 141300197630113) (lf 141300197630113)) (node (lf 1974385) (lf 7969786166841337839658) (lf 1974385) (lf 1974385)) (lf 981883684142137396)) (node (node (lf 2886000675) (lf 963870381587251254) (lf 2886000675) (lf 2886000675)) (node (lf 130856783569098) (lf 138001460625470) (lf 130856783569098) (lf 130856783569098)) (lf 2007229) (lf 136347495596039))) (node (node (node (lf 1122313) (lf 8412580072309605793816) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 8634103152771341254720) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 69825364418591) (lf 90169349013516) (lf 69825364418591) (lf 69825364418591)) (lf 3244351)) (node (node (lf 14161191059) (lf 136347495383068) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 8855491117547673960538) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 991333) (lf 111061009776666) (lf 991333) (lf 991333)) (lf 3892543499)) (node (node (lf 85231410240267290920763402) (lf 981879285223211052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6912925767) (lf 1130491477735243802) (lf 6912925767) (lf 6912925767)) (node (lf 2007267) (lf 118760007204926) (lf 2007267) (lf 2007267)) (lf 1026920777309929483)) (node (node (lf 125906229436579) (lf 1026920777310175286) (lf 125906229436579) (lf 125906229436579)) (node (lf 48934106488855) (lf 7969660047360073564168) (lf 48934106488855) (lf 48934106488855)) (lf 3252619) (lf 1026943867054456843))) (node (node (node (lf 1155085) (lf 8265123213309972791320) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1026943867054456916) (lf 11745452199) (lf 11745452199)) (node (lf 140752589668568) (lf 7453340366678639755276) (lf 140752589668568) (lf 140752589668568)) (lf 3211615)) (node (node (lf 83572884127876) (lf 126450682986524) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 1117015861346893920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224444022773874507946) (lf 7969849211738563002400) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 128652189450268)) (node (node (lf 10477894764999764770828) (lf 981883680853540916) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 565257) (lf 1130534359092019232) (lf 565257) (lf 565257)) (node (lf 2007221) (lf 882809985938522174) (lf 2007221) (lf 2007221)) (lf 125351036928007)) (node (node (lf 12282290339) (lf 1026920779055136822) (lf 12282290339) (lf 12282290339)) (node (lf 6510288983) (lf 93467615510536) (lf 6510288983) (lf 6510288983)) (lf 3162391) (lf 1117024658312331376)))) (node (node (node (node (lf 1335443) (lf 774702704428941336) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1053962166686400570) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1117015867454570648) (lf 8781505937789120135176) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3195179)) (node (node (lf 1695883) (lf 98959939239964) (lf 1695883) (lf 1695883)) (node (lf 16174686381) (lf 136347898544212) (lf 16174686381) (lf 16174686381)) (node (lf 1603336999258325028) (lf 9932685332) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3252619)) (node (node (lf 13745439023113) (lf 1080989262411497500) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886466742) (lf 1130491476527284232) (lf 12886466742) (lf 12886466742)) (node (lf 132507192090831) (lf 8781415882289246978086) (lf 132507192090831) (lf 132507192090831)) (lf 1080958477897957420)) (node (node (lf 106113677861009) (lf 9150566944242804670516) (lf 106113677861009) (lf 106113677861009)) (node (lf 129755929673868) (lf 138000521101360) (lf 129755929673868) (lf 129755929673868)) (lf 1153058410315284696) (lf 1080969471201902603))) (node (node (node (lf 13221601413) (lf 7084369463003828371480) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510409228) (lf 1008911876090396736) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 794715) (lf 6125012663782550487052) (lf 794715) (lf 794715)) (lf 3473717)) (node (node (lf 11879456909) (lf 1026920777309929500) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1080981566769725526) (lf 12282388643) (lf 12282388643)) (node (lf 130857387704486) (lf 6125039693076896153626) (lf 130857387704486) (lf 130857387704486)) (lf 83564762955787)) (node (node (lf 88520954912905) (lf 8412535047308448284716) (lf 88520954912905) (lf 88520954912905)) (node (lf 1153027620231053472) (lf 1130488178931875862) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 140753663541484) (lf 7231979454286396899370) (lf 140753663541484) (lf 140753663541484)) (lf 1080962874132037643)) (node (node (lf 15235063971) (lf 1035927976698921014) (lf 15235063971) (lf 15235063971)) (node (lf 5839167571) (lf 16844980294) (lf 5839167571) (lf 5839167571)) (lf 1720444884563640414) (lf 9329164372))) (node (node (node (lf 10268778629) (lf 963853888913047576) (lf 10268778629) (lf 10268778629)) (node (lf 4228259887) (lf 9150639008433912496192) (lf 4228259887) (lf 4228259887)) (node (lf 123710025162959) (lf 7010528436916257636364) (lf 123710025162959) (lf 123710025162959)) (lf 3408193)) (node (node (lf 12013756563) (lf 981890277923356700) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 1117012562812010586) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1630363545429098570) (lf 7969849208440028119066) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 5637373963)) (node (node (lf 10403070090) (lf 8855491092258906521644) (lf 10403070090) (lf 10403070090)) (node (lf 581701) (lf 16845586458) (lf 581701) (lf 581701)) (node (lf 2023651) (lf 13556596806) (lf 2023651) (lf 2023651)) (lf 1080963973643681803)) (node (node (lf 12148056197) (lf 100064014532662) (lf 12148056197) (lf 12148056197)) (node (lf 103367511405016791359471638) (lf 7453160220494521352200) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3547567) (lf 123154631475296))) (node (node (node (lf 9731940485) (lf 8855446045267516456984) (lf 9731940485) (lf 9731940485)) (node (lf 16040452263) (lf 1117015860944044116) (lf 16040452263) (lf 16040452263)) (node (lf 140752589619360) (lf 7969669061156398088212) (lf 140752589619360) (lf 140752589619360)) (lf 3514795)) (node (node (lf 1237015) (lf 8456405020) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 8855491123045232099428) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15906726061) (lf 972865486348402720) (lf 15906726061) (lf 15906726061)) (lf 136347495137287)) (node (node (lf 2080595991) (lf 1116991671687921716) (lf 2080595991) (lf 2080595991)) (node (lf 729097) (lf 1130507971215212582) (lf 729097) (lf 729097)) (node (lf 8121147479) (lf 104458973921342) (lf 8121147479) (lf 8121147479)) (lf 128649974464523)) (node (node (lf 15503646887) (lf 1116992771602710582) (lf 15503646887) (lf 15503646887)) (node (lf 66526426882073) (lf 8191120055436793167880) (lf 66526426882073) (lf 66526426882073)) (lf 3326231) (lf 810731499300290584))))) (node (node (node (node (node (lf 286739) (lf 963853888912588824) (lf 286739) (lf 286739)) (node (lf 11879620745) (lf 1116998268757737530) (lf 11879620745) (lf 11879620745)) (node (lf 66526426865689) (lf 9127378952) (lf 66526426865689) (lf 66526426865689)) (lf 3522845)) (node (node (lf 253969) (lf 9150611964845915668504) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 1117018059967332436) (lf 62126769446957) (lf 62126769446957)) (node (lf 15504023779) (lf 693635711173345300) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 100615582834835) (lf 1026940568519524380) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559213) (lf 1117018060370149476) (lf 12953559213) (lf 12953559213)) (node (lf 15906676909) (lf 93469494558756) (lf 15906676909) (lf 15906676909)) (lf 810742494416699403)) (node (node (lf 6375858207) (lf 8486367063997741006900) (lf 6375858207) (lf 6375858207)) (node (lf 15772278987) (lf 1130534359494672422) (lf 15772278987) (lf 15772278987)) (node (lf 7986798679) (lf 999903577189777470) (lf 7986798679) (lf 7986798679)) (lf 8456192011))) (node (node (node (lf 1409359877) (lf 810731499703140376) (lf 1409359877) (lf 1409359877)) (node (lf 1053936882281627786) (lf 125352782102586) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6376087579) (lf 74772159971336) (lf 6376087579) (lf 6376087579)) (lf 3375405)) (node (node (lf 1187857) (lf 1008905279020367900) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 981902374967394390) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003074083391570215076) (lf 972858889278636052) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539321)) (node (node (lf 18143619751945) (lf 1117019159478976540) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 1130507969201946632) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411994799) (lf 118758396592166) (lf 131407411994799) (lf 131407411994799)) (lf 98965375107124)) (node (node (lf 123156108083344) (lf 8486529193584326639668) (lf 123156108083344) (lf 123156108083344)) (node (lf 5302214727) (lf 16845979722) (lf 5302214727) (lf 5302214727)) (lf 2056427) (lf 119856096297044))) (node (node (node (lf 73735) (lf 864774695634288664) (lf 73735) (lf 73735)) (node (lf 103915728511141) (lf 105561572671552) (lf 103915728511141) (lf 103915728511141)) (node (lf 696349) (lf 7453178237092054122508) (lf 696349) (lf 696349)) (lf 3522871)) (node (node (lf 1204243) (lf 105557411708956) (lf 1204243) (lf 1204243)) (node (lf 169328347742228) (lf 9150593986731289870426) (lf 169328347742228) (lf 169328347742228)) (node (lf 8121016421) (lf 720660607472500762) (lf 8121016421) (lf 8121016421)) (lf 94560953008139)) (node (node (lf 972865490711134356) (lf 864785692092792876) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235326147) (lf 1130511268676403222) (lf 15235326147) (lf 15235326147)) (node (lf 140753663525040) (lf 118759067680816) (lf 140753663525040) (lf 140753663525040)) (lf 864791193341919286)) (node (node (lf 1351717) (lf 8412580088802280210486) (lf 1351717) (lf 1351717)) (node (lf 14430134419) (lf 1130534361910591562) (lf 14430134419) (lf 14430134419)) (lf 17249018081) (lf 1035947770391609434))) (node (node (node (lf 221195) (lf 1053925882802634776) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 1117010363385823316) (lf 4228243495) (lf 4228243495)) (node (lf 1843297) (lf 7969786150348663422988) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 46731190542357) (lf 1080969471201902620) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 8634112177562782056544) (lf 105015642841239) (lf 105015642841239)) (node (lf 131407546245347) (lf 8781623041275036631066) (lf 131407546245347) (lf 131407546245347)) (lf 123151744991243)) (node (node (lf 15944730714125) (lf 7084369478396991160372) (lf 15944730714125) (lf 15944730714125)) (node (lf 729159) (lf 1130525562596212762) (lf 729159) (lf 729159)) (node (lf 2056371) (lf 122059347443786) (lf 2056371) (lf 2056371)) (lf 105562444922938)) (node (node (lf 125906229436549) (lf 9150566945342316298294) (lf 125906229436549) (lf 125906229436549)) (node (lf 999917878962176150) (lf 8191047997842755108872) (lf 999917878962176150) (lf 999917878962176150)) (lf 3293453) (lf 125353654730852)))) (node (node (node (node (lf 1138821) (lf 1053925882802176024) (lf 1138821) (lf 1138821)) (node (lf 11141415048) (lf 125351037141050) (lf 11141415048) (lf 11141415048)) (node (lf 8120901657) (lf 130851011411976) (lf 8120901657) (lf 8120901657)) (lf 3162407)) (node (node (lf 647179) (lf 810742494416699420) (lf 647179) (lf 647179)) (node (lf 11879702701) (lf 1117019159478976596) (lf 11879702701) (lf 11879702701)) (node (lf 15772475619) (lf 87970862596116) (lf 15772475619) (lf 15772475619)) (lf 3285391)) (node (node (lf 819738705199775878) (lf 1035951066443415580) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35738356244535) (lf 1117019159881777254) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826572574827) (lf 96768029491236) (lf 69826572574827) (lf 69826572574827)) (lf 94563637493771)) (node (node (lf 53328528777241) (lf 1026919677798547508) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314800843) (lf 138000118366250) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130775) (lf 8781650082664010203198) (lf 16712130775) (lf 16712130775)) (lf 963875882702389312))) (node (node (node (lf 4630683653) (lf 8412526029114077249560) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 1080992560946430010) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610245066955) (lf 8781650052977196253192) (lf 122610245066955) (lf 122610245066955)) (lf 3178801)) (node (node (lf 3288473609) (lf 1080962874132037660) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 9150593984532266614870) (lf 3959857203) (lf 3959857203)) (node (lf 7449927751) (lf 7453223278585886048278) (lf 7449927751) (lf 7449927751)) (lf 3359103)) (node (node (lf 10330573015638421454856) (lf 131949851967516) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115691421873) (lf 1130525561388253192) (lf 106115691421873) (lf 106115691421873)) (node (lf 1080995317913600174) (lf 8781559997477323096102) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 963869282075574283)) (node (node (lf 1335331) (lf 9150639001836842729524) (lf 1335331) (lf 1335331)) (node (lf 14966972619) (lf 16846274670) (lf 14966972619) (lf 14966972619)) (lf 2056381) (lf 128652189450324))) (node (node (node (lf 1122439) (lf 83571339903000) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 9150593972437638709312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 69825498701911) (lf 7010483400919983849484) (lf 69825498701911) (lf 69825498701911)) (lf 3473723)) (node (node (lf 10134659219) (lf 125351036928028) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 8634112174264247173210) (lf 103915996881045) (lf 103915996881045)) (node (lf 991335) (lf 7010528444612839030810) (lf 991335) (lf 991335)) (lf 98965375057948)) (node (node (lf 1269787) (lf 1035922479140995116) (lf 1269787) (lf 1269787)) (node (lf 15369543875) (lf 1130522263792844822) (lf 15369543875) (lf 15369543875)) (node (lf 679987) (lf 12751257662) (lf 679987) (lf 679987)) (lf 1008906378532012043)) (node (node (lf 11611185315) (lf 963870381587464246) (lf 11611185315) (lf 11611185315)) (node (lf 5973385237) (lf 1130534363252768862) (lf 5973385237) (lf 5973385237)) (lf 17248821441) (lf 119855828156506))) (node (node (node (lf 1269899) (lf 8043744270026546003992) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1080983764853276756) (lf 11879702695) (lf 11879702695)) (node (lf 6510288929) (lf 118756651761676) (lf 6510288929) (lf 6510288929)) (lf 3408215)) (node (node (lf 99516071190675) (lf 119852807913500) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 1053965466563592288) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224444023324234498218) (lf 111061412429856) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 126450682527755)) (node (node (lf 2214830101) (lf 8486322028001467220020) (lf 2214830101) (lf 2214830101)) (node (lf 663621) (lf 1130514567882424352) (lf 663621) (lf 663621)) (node (lf 9224480056518695862450) (lf 130856380121176) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119852807700491)) (node (node (lf 10847144907794593103878) (lf 8634103147273783115830) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108007568553951382) (lf 7231871349203642138632) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260687) (lf 1080992562758418538)))) (node (node (node (node (lf 1204363) (lf 6641602569237720039448) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 981902372551442490) (lf 58827831877675) (lf 58827831877675)) (node (lf 136904298930329) (lf 855758701360300040) (lf 136904298930329) (lf 136904298930329)) (lf 3309863)) (node (node (lf 1433745) (lf 1035922479140667420) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 128651317035092) (lf 132504104607919) (lf 132504104607919)) (node (lf 15772442787) (lf 93468420816916) (lf 15772442787) (lf 15772442787)) (lf 3391859)) (node (node (lf 963870385950048390) (lf 123153758814236) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96111964126363120197550110) (lf 1130480481410842632) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69826438324271) (lf 7231979450987862016036) (lf 69826438324271) (lf 69826438324271)) (lf 1026915279751708683)) (node (node (lf 53330676293657) (lf 1116991671688134708) (lf 53330676293657) (lf 53330676293657)) (node (lf 15839346884) (lf 1130534359763107882) (lf 15839346884) (lf 15839346884)) (node (lf 16577650871) (lf 1071967769371164742) (lf 16577650871) (lf 16577650871)) (lf 1026926277485690944))) (node (node (node (lf 13221568645) (lf 9150395792063801491480) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458404) (lf 136347898544186) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1126021967331803290) (lf 666609715362562060) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3375413)) (node (node (lf 5436219409) (lf 864791188308672540) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 1026938371241181270) (lf 12282405043) (lf 12282405043)) (node (lf 61029808136231) (lf 111060741341206) (lf 61029808136231) (lf 61029808136231)) (lf 3473791)) (node (node (lf 88520954929289) (lf 8486313016404165951532) (lf 88520954929289) (lf 88520954929289)) (node (lf 869299194305052832) (lf 1130496974890811412) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7584211025) (lf 8781442906086034505770) (lf 7584211025) (lf 7584211025)) (lf 1026919677798285319)) (node (node (lf 11208532131) (lf 981884780365168694) (lf 11208532131) (lf 11208532131)) (node (lf 7584096337) (lf 1130525565012131902) (lf 7584096337) (lf 7584096337)) (lf 1941693) (lf 136347495596043))) (node (node (node (lf 1677860873) (lf 8633941001194523066392) (lf 1677860873) (lf 1677860873)) (node (lf 8707709976289488437388) (lf 8855464081656258527296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 105784551419033653416149022) (lf 7010501415318493364236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277119)) (node (node (lf 10403111059) (lf 8456192028) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675319459988) (lf 1053962168028708954) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 991345) (lf 118757591285786) (lf 991345) (lf 991345)) (lf 9328607260)) (node (node (lf 85232590831888008332066826) (lf 8855464070661142249516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 1130494776270176282) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007251) (lf 122058542137406) (lf 2007251) (lf 2007251)) (lf 1026920779927552054)) (node (node (lf 12148121765) (lf 1035927976699134006) (lf 12148121765) (lf 12148121765)) (node (lf 52232641372183) (lf 6272568599774962565128) (lf 52232641372183) (lf 52232641372183)) (lf 3260675) (lf 1053965467436007520))) (node (node (node (lf 80999653353768227677749252) (lf 981868290106933272) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 1035951066443415636) (lf 12819226795) (lf 12819226795)) (node (lf 123709958062240) (lf 7969849200743446724620) (lf 123709958062240) (lf 123709958062240)) (lf 3277151)) (node (node (lf 98966248267922) (lf 128649974677532) (lf 98966248267922) (lf 98966248267922)) (node (lf 34638576050203) (lf 8855473108646722584676) (lf 34638576050203) (lf 34638576050203)) (node (lf 16175177963) (lf 8781505950983259668512) (lf 16175177963) (lf 16175177963)) (lf 131948911755271)) (node (node (lf 2214846491) (lf 1026919677798334516) (lf 2214846491) (lf 2214846491)) (node (lf 729169) (lf 16845668388) (lf 729169) (lf 729169)) (node (lf 2023543) (lf 7969876249829001691198) (lf 2023543) (lf 2023543)) (lf 125351036928011)) (node (node (lf 15503515811) (lf 1035927978309894198) (lf 15503515811) (lf 15503515811)) (node (lf 66526963769431) (lf 7010528434717234380808) (lf 66526963769431) (lf 66526963769431)) (lf 3227927) (lf 131950724497520)))) (node (node (node (node (lf 1597587) (lf 7895981166252251250712) (lf 1597587) (lf 1597587)) (node (lf 129204361715875) (lf 119855223881786) (lf 129204361715875) (lf 129204361715875)) (node (lf 136354006220952) (lf 882780298453483528) (lf 136354006220952) (lf 136354006220952)) (lf 3244331)) (node (node (lf 1433735) (lf 864790088797028380) (lf 1433735) (lf 1433735)) (node (lf 132504104607917) (lf 8412697199984778100822) (lf 132504104607917) (lf 132504104607917)) (node (lf 125909316706469) (lf 111060607123476) (lf 125909316706469) (lf 125909316706469)) (lf 3375481)) (node (node (lf 48929945346069) (lf 1117018059967332380) (lf 48929945346069) (lf 48929945346069)) (node (lf 12886466734) (lf 1130494775062216712) (lf 12886466734) (lf 12886466734)) (node (lf 132507192090799) (lf 104464745218086) (lf 132507192090799) (lf 132507192090799)) (lf 1116987274916986924)) (node (node (lf 123705863905425) (lf 981883683269722164) (lf 123705863905425) (lf 123705863905425)) (node (lf 15839297676) (lf 1130534360165761072) (lf 15839297676) (lf 15839297676)) (lf 140754200477940) (lf 1080969473014235200))) (node (node (node (lf 11074183301) (lf 819738700702728216) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1026926274868314176) (lf 97318390292645) (lf 97318390292645)) (node (lf 745557) (lf 6272586616372495335436) (lf 745557) (lf 745557)) (lf 3522869)) (node (node (lf 10805715081) (lf 1035927976698888220) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 1117010363788755030) (lf 12282388627) (lf 12282388627)) (node (lf 135255434215590) (lf 6272613645666841002010) (lf 135255434215590) (lf 135255434215590)) (lf 83572212072472)) (node (node (lf 119307817394325) (lf 8855256905078282829868) (lf 119307817394325) (lf 119307817394325)) (node (lf 1153027620096835744) (lf 1130494776001740822) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1153054011731837104) (lf 855777392386883626) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1080962875944468532)) (node (node (lf 11476983971) (lf 1080963973643714614) (lf 11476983971) (lf 11476983971)) (node (lf 5839151171) (lf 138003608223814) (lf 5839151171) (lf 5839151171)) (lf 1720444884563640382) (lf 1026938369496236043))) (node (node (node (lf 10268844169) (lf 981868287690965016) (lf 10268844169) (lf 10268844169)) (node (lf 7449485359) (lf 1116998269160849472) (lf 7449485359) (lf 7449485359)) (node (lf 123160269373654) (lf 7969759128750899150860) (lf 123160269373654) (lf 123160269373654)) (lf 3440961)) (node (node (lf 14161240211) (lf 1008911876090232860) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 8486529217773582450784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1630363545429098538) (lf 8191210137324945391642) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9328820252)) (node (node (lf 14631002250) (lf 9150638997438796218412) (lf 14631002250) (lf 14631002250)) (node (lf 4765294601) (lf 1130507970409906202) (lf 4765294601) (lf 4765294601)) (node (lf 2023635) (lf 655430) (lf 2023635) (lf 2023635)) (lf 1080963975456096310)) (node (node (lf 15369412773) (lf 8043744286519220420662) (lf 15369412773) (lf 15369412773)) (node (lf 122610110882003) (lf 6125012661583527231496) (lf 122610110882003) (lf 122610110882003)) (lf 3383707) (lf 1080989262411497479))) (node (node (node (lf 11611021453) (lf 9150593950447406153752) (lf 11611021453) (lf 11611021453)) (node (lf 16040583343) (lf 123153758814292) (lf 16040583343) (lf 16040583343)) (node (lf 1859683) (lf 6125012668180596998164) (lf 1859683) (lf 1859683)) (lf 3539301)) (node (node (lf 47832447000599) (lf 1008923970718318620) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814563866) (lf 9150639028225121796196) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16175177957) (lf 909815091028377632) (lf 16175177957) (lf 16175177957)) (lf 136347495137291)) (node (node (lf 4228112411) (lf 98964502691892) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 137999849930790) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 972881979022819390) (lf 8121147447) (lf 8121147447)) (lf 128652189450298)) (node (node (lf 8486322024707295297670) (lf 105558753935418) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510288981) (lf 8781415865796572561416) (lf 6510288981) (lf 6510288981)) (lf 3424537) (lf 819738698689249304))))) (node (node (node (node (node (lf 548883) (lf 981868287690506264) (lf 548883) (lf 548883)) (node (lf 96768164659336) (lf 105561572507706) (lf 96768164659336) (lf 96768164659336)) (node (lf 8120967257) (lf 111059801817096) (lf 8120967257) (lf 8120967257)) (lf 3178785)) (node (node (lf 385041) (lf 1026904286380720152) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 125352782102612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15772459235) (lf 7969687075554907602964) (lf 15772459235) (lf 15772459235)) (lf 3539307)) (node (node (lf 118207768879251) (lf 1117012562409111580) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058221) (lf 8855491124144743727206) (lf 12685058221) (lf 12685058221)) (node (lf 1941677) (lf 7010528450110397169700) (lf 1941677) (lf 1941677)) (lf 819749693805658123)) (node (node (lf 1318945) (lf 963869282075836468) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 1130500274902138922) (lf 14698504387) (lf 14698504387)) (node (lf 7986798647) (lf 1071961172301447230) (lf 7986798647) (lf 7986798647)) (lf 9329164346))) (node (node (node (lf 1409392645) (lf 810731501447970840) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 1053968763756265530) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107521051) (lf 972852292208869384) (lf 6107521051) (lf 6107521051)) (lf 3391789)) (node (node (lf 2214731789) (lf 1026919677798285340) (lf 2214731789) (lf 2214731789)) (node (lf 8855301943827497320592) (lf 8412724221582542372950) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1099008066820014244) (lf 972858889278717972) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3187075)) (node (node (lf 48930482233365) (lf 126452293746716) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926223028272) (lf 137997836664840) (lf 175926223028272) (lf 175926223028272)) (node (lf 1080995317913796814) (lf 7231979452087373643814) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 864790088797028363)) (node (node (lf 123158188531864) (lf 8855464075059188760628) (lf 123158188531864) (lf 123158188531864)) (node (lf 7449731147) (lf 2007120) (lf 7449731147) (lf 7449731147)) (lf 2056411) (lf 125351037141003))) (node (node (node (lf 188423) (lf 83568521330712) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 981890280339488832) (lf 97318390243469) (lf 97318390243469)) (node (lf 1826911) (lf 7969687071156861091852) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 1543675923) (lf 5637619740) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 1008926171754922074) (lf 103915996995749) (lf 103915996995749)) (node (lf 843877) (lf 7969714100451206758426) (lf 843877) (lf 843877)) (lf 94567328481308)) (node (node (lf 972861642219094152) (lf 8412580083304722071596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161633475) (lf 137998776188950) (lf 14161633475) (lf 14161633475)) (node (lf 974947) (lf 8191210149419573297200) (lf 974947) (lf 974947)) (lf 100061195714571)) (node (node (lf 55528894275619) (lf 8486367065097252634678) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698569923) (lf 138003608223824) (lf 14698569923) (lf 14698569923)) (lf 17249018049) (lf 1053962168901124186))) (node (node (node (lf 352267) (lf 1080947480969510936) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 117656200593492) (lf 7449468967) (lf 7449468967)) (node (lf 6510338081) (lf 104463000387596) (lf 6510338081) (lf 6510338081)) (lf 3195211)) (node (node (lf 46732801155093) (lf 1116998268757737500) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 8855473106447699329120) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407411962059) (lf 8781650062872800903194) (lf 131407411962059) (lf 131407411962059)) (lf 123154631229468)) (node (node (lf 1946378261) (lf 819754093865517108) (lf 1946378261) (lf 1946378261)) (node (lf 5973270537) (lf 1130534358689366042) (lf 5973270537) (lf 5973270537)) (node (lf 1859795) (lf 14496235600) (lf 1859795) (lf 1859795)) (lf 5637619723)) (node (node (lf 8412526040113556504708) (lf 981884782781349942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9076798002144061571222) (lf 87970057289736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383) (lf 1053968765970890854)))) (node (node (node (node (lf 1204357) (lf 1080947480969052184) (lf 1204357) (lf 1204357)) (node (lf 11812520072) (lf 126450682986554) (lf 11812520072) (lf 11812520072)) (node (lf 136904298930391) (lf 7231979435594699227144) (lf 136904298930391) (lf 136904298930391)) (lf 3211559)) (node (node (lf 385055) (lf 94563637493788) (lf 385055) (lf 385055)) (node (lf 132503030849709) (lf 126452293746772) (lf 132503030849709) (lf 132503030849709)) (node (lf 15504007363) (lf 7010483405318030360596) (lf 15504007363) (lf 15504007363)) (lf 3309935)) (node (node (lf 963853893275631750) (lf 1053965465221333020) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823350956091) (lf 9150666053121420951658) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826572574823) (lf 7010555471708161441828) (lf 69826572574823) (lf 69826572574823)) (lf 94567328809004)) (node (node (lf 53330676293661) (lf 1035926877187506228) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 1130514568553513002) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712130743) (lf 107757508804676) (lf 16712130743) (lf 16712130743)) (lf 981890281211904064))) (node (node (node (lf 9463472261) (lf 8486313005409049673752) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 128651317035066) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245001371) (lf 6272559594774731063308) (lf 122610245001371) (lf 122610245001371)) (lf 3211569)) (node (node (lf 5435957257) (lf 1116991671687872540) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 8486529212276024311894) (lf 3959873587) (lf 3959873587)) (node (lf 7449927719) (lf 104463671476246) (lf 7449927719) (lf 7449927719)) (lf 3383707)) (node (node (lf 88520954929301) (lf 136347898544156) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691323553) (lf 1130534357481406472) (lf 106115691323553) (lf 106115691323553)) (node (lf 1080995317645164718) (lf 96768432144426) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 963869285632622644)) (node (node (lf 2617548835) (lf 864791188308705334) (lf 2617548835) (lf 2617548835)) (node (lf 16040714443) (lf 138001460543550) (lf 16040714443) (lf 16040714443)) (lf 2105581) (lf 131948912214027))) (node (node (node (lf 1237127) (lf 864774696976515096) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1008911878103760960) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 69825364451415) (lf 720652910891106316) (lf 69825364451415) (lf 69825364451415)) (lf 3522875)) (node (node (lf 10403094675) (lf 126450682773532) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319574692) (lf 8855473103149164445786) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8121098341) (lf 7969759136447480545306) (lf 8121098341) (lf 8121098341)) (lf 100059182235659)) (node (node (lf 50031738724379) (lf 1116987273641623596) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369543813) (lf 1130525562327777302) (lf 15369543813) (lf 15369543813)) (node (lf 1666396739890462770) (lf 111063425695806) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008906381418037302)) (node (node (lf 12148056227) (lf 981884780365381686) (lf 12148056227) (lf 12148056227)) (node (lf 1761367) (lf 7010393326728413020168) (lf 1761367) (lf 1761367)) (lf 3187075) (lf 119856096591962))) (node (node (node (lf 1400971) (lf 8265105198911463276568) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1117012562409111636) (lf 12819243183) (lf 12819243183)) (node (lf 123710025179297) (lf 130851279847436) (lf 123710025179297) (lf 123710025179297)) (lf 3424599)) (node (node (lf 99516071190661) (lf 123151745450012) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 9150666047623862812768) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224444023324234301610) (lf 118757993938976) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 126453166161948)) (node (node (lf 2214830093) (lf 864790088797077556) (lf 2214830093) (lf 2214830093)) (node (lf 5436383241) (lf 137999447359520) (lf 5436383241) (lf 5436383241)) (node (lf 2040053) (lf 130856782774366) (lf 2040053) (lf 2040053)) (lf 119856096297018)) (node (node (lf 10847144912193109417990) (lf 8855464076158700388406) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1777753) (lf 7453232278088559411208) (lf 1777753) (lf 1777753)) (lf 3293455) (lf 1117021359777448042)))) (node (node (node (node (lf 1335435) (lf 6715389545532692463640) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1008926169741606970) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 136354476007638) (lf 7969849198544423469064) (lf 136354476007638) (lf 136354476007638)) (lf 3326247)) (node (node (lf 1695889) (lf 1116987273641295900) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 1117024657037197396) (lf 12953460909) (lf 12953460909)) (node (lf 8634112179769926238370) (lf 7969786154746709934100) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424627)) (node (node (lf 1253401) (lf 1035953265466703900) (lf 1253401) (lf 1253401)) (node (lf 106115691372719) (lf 1130485978969063432) (lf 106115691372719) (lf 106115691372719)) (node (lf 110620845065368920025317422) (lf 7453340379872779288612) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1053936880133685292)) (node (node (lf 87046200935750735069642768) (lf 98964502904884) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13557596300) (lf 16845766704) (lf 13557596300) (lf 13557596300)) (node (lf 2039929) (lf 118753162035270) (lf 2039929) (lf 2039929)) (lf 1035933476740448320))) (node (node (node (lf 10000375941) (lf 810731504266543128) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458380) (lf 963875879145603136) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1126020317460381850) (lf 7969660049559096819724) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3391797)) (node (node (lf 9731940489) (lf 100061195714588) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 1035945570495938646) (lf 12148170915) (lf 12148170915)) (node (lf 135255904018658) (lf 118757322850326) (lf 135255904018658) (lf 135255904018658)) (lf 3506559)) (node (node (lf 119307817394327) (lf 9150395803058917769260) (lf 119307817394327) (lf 119307817394327)) (node (lf 1153027620231151792) (lf 1103492969312894996) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7584210993) (lf 111062083518506) (lf 7584210993) (lf 7584210993)) (lf 1026919677798285323)) (node (node (lf 11476967587) (lf 1008906378532044854) (lf 11476967587) (lf 11476967587)) (node (lf 6510223377) (lf 1130534361105285182) (lf 6510223377) (lf 6510223377)) (lf 1153058959936815292) (lf 136348770959444))) (node (node (node (lf 9739988966106397196292) (lf 8855301930079440338968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 1026926276613275712) (lf 3288719403) (lf 3288719403)) (node (lf 123710025195735) (lf 7969732107153134878732) (lf 123710025195735) (lf 123710025195735)) (lf 3350935)) (node (node (lf 12013723795) (lf 105558753935388) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 9150666044325327929434) (lf 1499191) (lf 1499191)) (node (lf 1925227) (lf 855768596293861402) (lf 1925227) (lf 1925227)) (lf 105557411463179)) (node (node (lf 85232590957989897477251082) (lf 1026915281496997932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5436399685) (lf 1130496975293464602) (lf 5436399685) (lf 5436399685)) (node (lf 2007219) (lf 130854635290686) (lf 2007219) (lf 2007219)) (lf 1035927979182309430)) (node (node (lf 11611185285) (lf 1080963973643927606) (lf 11611185285) (lf 11611185285)) (node (lf 103367511432038939215151174) (lf 82472499068936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3318163) (lf 1080987063388209163))) (node (node (node (lf 9887580933094851559428) (lf 8486511163792654336024) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 1053965465221333076) (lf 16040452267) (lf 16040452267)) (node (lf 1153045214564909216) (lf 5682272796012252938260) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3318163)) (node (node (lf 98966046916740) (lf 131948912214044) (lf 98966046916740) (lf 98966046916740)) (node (lf 32439015923739) (lf 9150621013826612281444) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906726117) (lf 909815090625691680) (lf 15906726117) (lf 15906726117)) (lf 131948911755275)) (node (node (lf 2214846487) (lf 1035926877187293236) (lf 2214846487) (lf 2214846487)) (node (lf 5973352457) (lf 1130496976098770982) (lf 5973352457) (lf 5973352457)) (node (lf 8523817079) (lf 8781532989073698357310) (lf 8523817079) (lf 8523817079)) (lf 125353654517818)) (node (node (lf 12282355879) (lf 1053942376819408950) (lf 12282355879) (lf 12282355879)) (node (lf 8120901719) (lf 765686708141637640) (lf 8120901719) (lf 8120901719)) (lf 3277079) (lf 136348771008632)))) (node (node (node (node (lf 1597603) (lf 8486276976612030644248) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 1026943867054456890) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 136354476007576) (lf 882780299124572168) (lf 136354476007576) (lf 136354476007576)) (lf 3260715)) (node (node (lf 1695879) (lf 98961684070428) (lf 1695879) (lf 1695879)) (node (lf 12953460881) (lf 8486484176279750525014) (lf 12953460881) (lf 12953460881)) (node (lf 1099008066820260036) (lf 9932767252) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408249)) (node (node (lf 18143619768329) (lf 125352782102556) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935550638) (lf 1130496974085505032) (lf 105565935550638) (lf 105565935550638)) (node (lf 132507192058063) (lf 11140644902) (lf 132507192058063) (lf 132507192058063)) (lf 94567329153068)) (node (node (lf 123708011454617) (lf 8412724202890844700724) (lf 123708011454617) (lf 123708011454617)) (node (lf 1695823) (lf 16845881406) (lf 1695823) (lf 1695823)) (lf 1153058410315284696) (lf 1116998270033264704))) (node (node (node (lf 13221666949) (lf 8412535036313332006936) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1035933474257272896) (lf 97318390292621) (lf 97318390292621)) (node (lf 745501) (lf 84671790792716) (lf 745501) (lf 745501)) (lf 3359031)) (node (node (lf 11879456905) (lf 1080963973643681820) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856932) (lf 8412724223781565628506) (lf 169328347856932) (lf 169328347856932)) (node (lf 135255904018598) (lf 6493974574551758274586) (lf 135255904018598) (lf 135255904018598)) (lf 810731505138958360)) (node (node (lf 119307280490633) (lf 864785690750566444) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033746499) (lf 1130496975025029142) (lf 5033746499) (lf 5033746499)) (node (lf 132507124990128) (lf 8781505956480817807402) (lf 132507124990128) (lf 132507124990128)) (lf 98964502642699)) (node (node (lf 12013887651) (lf 1116992771199549494) (lf 12013887651) (lf 12013887651)) (node (lf 5839151123) (lf 138004682096710) (lf 5839151123) (lf 5839151123)) (lf 1720444884563509310) (lf 1117010364661170262))) (node (node (node (lf 684626317392527492) (lf 1008889885857841176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154468903) (lf 1008923970718318676) (lf 3154468903) (lf 3154468903)) (node (lf 123160269373646) (lf 8781415867995595816972) (lf 123160269373646) (lf 123160269373646)) (lf 3473729)) (node (node (lf 7748434236364146507923) (lf 1026926274868150300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8634103170363527299168) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630363545428901930) (lf 8781505947684724785178) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 117653515763723)) (node (node (lf 119857170497674) (lf 9150666019036560490540) (lf 119857170497674) (lf 119857170497674)) (node (lf 5973352519) (lf 137999044624410) (lf 5973352519) (lf 5973352519)) (node (lf 2023603) (lf 14496235590) (lf 2023603) (lf 2023603)) (lf 1116992772475125814)) (node (node (lf 15369281669) (lf 9150548930943806783542) (lf 15369281669) (lf 15369281669)) (node (lf 122610110881943) (lf 6272586614173472079880) (lf 122610110881943) (lf 122610110881943)) (lf 3227913) (lf 1080989262411497483))) (node (node (node (lf 11610988677) (lf 1008889887871205400) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 1035953265466703956) (lf 1450033) (lf 1450033)) (node (lf 6913040483) (lf 6272586620770541846548) (lf 6913040483) (lf 6913040483)) (lf 3359083)) (node (node (lf 84022336846697872777953286) (lf 1080981565829988380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414162721943142426) (lf 1053967665586847844) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1974509) (lf 8191264183819008819232) (lf 1974509) (lf 1974509)) (lf 136348770959388)) (node (node (lf 6375596059) (lf 864790090139303988) (lf 6375596059) (lf 6375596059)) (node (lf 58829979607107) (lf 1130514568285077542) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523800679) (lf 999903577189695550) (lf 8523800679) (lf 8523800679)) (lf 131948912001035)) (node (node (lf 11879637157) (lf 981890277923356730) (lf 11879637157) (lf 11879637157)) (node (lf 66526963769429) (lf 7010555456314998652936) (lf 66526963769429) (lf 66526963769429)) (lf 3195163) (lf 83566776254488))))) (node (node (node (node (node (lf 548899) (lf 1026904284635299864) (lf 548899) (lf 548899)) (node (lf 11812520100) (lf 119852807913530) (lf 11812520100) (lf 11812520100)) (node (lf 6510288921) (lf 9127460872) (lf 6510288921) (lf 6510288921)) (lf 3211553)) (node (node (lf 647185) (lf 9150638986443679940632) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 1053968763756265556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15369789635) (lf 6272613642368306118676) (lf 15369789635) (lf 15369789635)) (lf 3162479)) (node (node (lf 118209782161559) (lf 119855223881756) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565801316524) (lf 9150639029324633423974) (lf 105565801316524) (lf 105565801316524)) (node (lf 1957999) (lf 7969759141945038684196) (lf 1957999) (lf 1957999)) (lf 94561892663307)) (node (node (lf 35736342749209) (lf 981883680853753908) (lf 35736342749209) (lf 35736342749209)) (node (lf 15772246211) (lf 16845717546) (lf 15772246211) (lf 15772246211)) (node (lf 7986667575) (lf 8191327250706466537534) (lf 7986667575) (lf 7986667575)) (lf 105558753935371))) (node (node (node (lf 2483134469) (lf 7896017195049270280216) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1080990361923141690) (lf 1417261) (lf 1417261)) (node (lf 52232909840411) (lf 8191264170624869285896) (lf 52232909840411) (lf 52232909840411)) (lf 3440941)) (node (node (lf 3288473613) (lf 1035926877187244060) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 8486511197877514797142) (lf 1466419) (lf 1466419)) (node (lf 1892455) (lf 5903651740395191353366) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 48929945329673) (lf 1117021358502264860) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028256) (lf 1130514566271811592) (lf 175926223028256) (lf 175926223028256)) (node (lf 1080995317913796782) (lf 8191210143922015158310) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 98961684070411)) (node (node (lf 123158188531856) (lf 1026919679543509044) (lf 123158188531856) (lf 123158188531856)) (node (lf 7449731143) (lf 2056272) (lf 7449731143) (lf 7449731143)) (lf 2105595) (lf 126450682986507))) (node (node (node (lf 319495) (lf 981868287690752024) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 8412724209487914467392) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332690034775) (lf 6272613637970259607564) (lf 53332690034775) (lf 53332690034775)) (lf 3391803)) (node (node (lf 1812111379) (lf 119852807700508) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995733) (lf 9150612001129799385178) (lf 103915996995733) (lf 103915996995733)) (node (lf 8121098343) (lf 7453223280784909303834) (lf 8121098343) (lf 8121098343)) (lf 98959536390151)) (node (node (lf 972865490711134344) (lf 8855301941074556616748) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15235375299) (lf 1130514567211335702) (lf 15235375299) (lf 15235375299)) (node (lf 974899) (lf 8781650074967428808752) (lf 974899) (lf 974899)) (lf 100064886947894)) (node (node (lf 55528894341157) (lf 9150449851752004452406) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698569875) (lf 138004682096720) (lf 14698569875) (lf 14698569875)) (lf 17248952545) (lf 1080983766665396314))) (node (node (node (lf 614411) (lf 1116976278525345816) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 1008926169741606996) (lf 7449600047) (lf 7449600047)) (node (lf 53332690018337) (lf 9395814412) (lf 53332690018337) (lf 53332690018337)) (lf 3244363)) (node (node (lf 46732801187861) (lf 105561572507676) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 1035951068054077536) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 131407411962027) (lf 104464342564896) (lf 131407411962027) (lf 131407411962027)) (lf 125351036682251)) (node (node (lf 1946378253) (lf 8043600170231632674868) (lf 1946378253) (lf 1946378253)) (node (lf 581641) (lf 1130496975696117792) (lf 581641) (lf 581641)) (node (lf 1859763) (lf 15972810832) (lf 1859763) (lf 1859763)) (lf 9328820282)) (node (node (lf 1368103) (lf 8412724203990356328502) (lf 1368103) (lf 1368103)) (node (lf 1108004270019068054) (lf 6272640657369000624136) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3211535) (lf 1117019160754192486)))) (node (node (node (node (lf 1335429) (lf 1116976278524887064) (lf 1335429) (lf 1335429)) (node (lf 11812503688) (lf 136347495596090) (lf 11812503688) (lf 11812503688)) (node (lf 123709622509721) (lf 855758700689211400) (lf 123709622509721) (lf 123709622509721)) (lf 3227943)) (node (node (lf 81605370723245044590002182) (lf 1008900880973791260) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 1080992560946430036) (lf 12953460911) (lf 12953460911)) (node (lf 15504007331) (lf 720657308937617428) (lf 15504007331) (lf 15504007331)) (lf 3342703)) (node (node (lf 7896026202252887867526) (lf 1080987063388209180) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823350956087) (lf 1117021358905032810) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826572574767) (lf 7969786163542802956324) (lf 69826572574767) (lf 69826572574767)) (lf 981879286095626284)) (node (node (lf 35736342700049) (lf 1053941275965423668) (lf 35736342700049) (lf 35736342700049)) (node (lf 8634058124478159274122) (lf 138000118448170) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781975) (lf 972885277557702724) (lf 16577781975) (lf 16577781975)) (lf 1008911876090232843))) (node (node (node (lf 10000343173) (lf 8633886957998994522136) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1117024657037197370) (lf 26941055082509) (lf 26941055082509)) (node (lf 1126021967331868874) (lf 81373255860236) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244337)) (node (node (lf 3288604689) (lf 98964502642716) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 8855464093750886432854) (lf 3691405347) (lf 3691405347)) (node (lf 7986798663) (lf 107762206408726) (lf 7986798663) (lf 7986798663)) (lf 3408255)) (node (node (lf 84122774184073) (lf 810742496564248620) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557105825) (lf 16845471756) (lf 106115557105825) (lf 106115557105825)) (node (lf 1076488969238724782) (lf 7010555475006696325162) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 981883680853491723)) (node (node (lf 2885984291) (lf 100061195747382) (lf 2885984291) (lf 2885984291)) (node (lf 16040845519) (lf 1130514569895690302) (lf 16040845519) (lf 16040845519)) (lf 2105533) (lf 131950724382804))) (node (node (node (lf 1368199) (lf 7896071238244798824472) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 8486529200181396406336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 69825364418639) (lf 7969714092754625363980) (lf 69825364418639) (lf 69825364418639)) (lf 3211583)) (node (node (lf 12013707411) (lf 131948912001052) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574676) (lf 1035947769519194202) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 925797) (lf 104463939911706) (lf 925797) (lf 925797)) (lf 100064886702108)) (node (node (lf 50031738740763) (lf 8486484153190006341676) (lf 50031738740763) (lf 50031738740763)) (node (lf 125357547602052) (lf 1130534358420930582) (lf 125357547602052) (lf 125357547602052)) (node (lf 2056437) (lf 12751339582) (lf 2056437) (lf 2056437)) (lf 1026920777309929479)) (node (node (lf 15369281699) (lf 1008906378532257846) (lf 15369281699) (lf 15369281699)) (node (lf 52232775720983) (lf 81372987424776) (lf 52232775720983) (lf 52232775720983)) (lf 3219847) (lf 1026943867054456839))) (node (node (node (lf 1663115) (lf 9150548914451132366872) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 119855223881812) (lf 16040468655) (lf 16040468655)) (node (lf 141302345441441) (lf 7231979437793722482700) (lf 141302345441441) (lf 141302345441441)) (lf 3490135)) (node (node (lf 810731505810817156) (lf 125351037141020) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220062870) (lf 1080987064327864416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224435015574619766954) (lf 130852622024736) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 128649974218763)) (node (node (lf 1946329101) (lf 98961684119604) (lf 1946329101) (lf 1946329101)) (node (lf 5973254153) (lf 1130525562998865952) (lf 5973254153) (lf 5973254153)) (node (lf 2007269) (lf 882809985267433534) (lf 2007269) (lf 2007269)) (lf 123154631229498)) (node (node (lf 88859811120685952352403462) (lf 9150611981338590085174) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973401685) (lf 8781397851398063046664) (lf 5973401685) (lf 5973401685)) (lf 3178773) (lf 128652189614186)))) (node (node (node (node (lf 1597579) (lf 7084324427007554584600) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1035947767908483130) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159866687640) (lf 8191210127429340741640) (lf 123159866687640) (lf 123159866687640)) (lf 3162411)) (node (node (lf 1433739) (lf 819754091852234780) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 131949851967572) (lf 11879686289) (lf 11879686289)) (node (lf 1876069) (lf 104463537258516) (lf 1876069) (lf 1876069)) (lf 3506547)) (node (node (lf 18143619768341) (lf 1053967664244621340) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935550638) (lf 1130488177992351752) (lf 105565935550638) (lf 105565935550638)) (node (lf 132507192090855) (lf 765703200816054310) (lf 132507192090855) (lf 132507192090855)) (lf 1080958476085460999)) (node (node (lf 87046201075363972919787536) (lf 8412697181293080428596) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15839346828) (lf 1130514568956166192) (lf 15839346828) (lf 15839346828)) (lf 206716307161176) (lf 1053947875249963072))) (node (node (node (lf 11074117765) (lf 819738698957897752) (lf 11074117765) (lf 11074117765)) (node (lf 1351104630041640972) (lf 981890277923520576) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9224371956382669815962) (lf 5682272791614206427148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424565)) (node (node (lf 10805715085) (lf 1008906378532012060) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 9150666042126304673878) (lf 12148170899) (lf 12148170899)) (node (lf 1108016365720846502) (lf 130851950936086) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539327)) (node (node (lf 119307280507017) (lf 819749695819005996) (lf 119307280507017) (lf 119307280507017)) (node (lf 1153027620231151776) (lf 1130534358286712852) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129856716849) (lf 118758665027626) (lf 62129856716849) (lf 62129856716849)) (lf 1035926879670681652)) (node (node (lf 12013838499) (lf 1026920777309962294) (lf 12013838499) (lf 12013838499)) (node (lf 1728595) (lf 138002265882694) (lf 1728595) (lf 1728595)) (lf 69826438225983) (lf 8456405003))) (node (node (node (lf 9731907717) (lf 864774699795087384) (lf 9731907717) (lf 9731907717)) (node (lf 3288719399) (lf 1035933475868033088) (lf 3288719399) (lf 3288719399)) (node (lf 123710025195727) (lf 93467883945996) (lf 123710025195727) (lf 123710025195727)) (lf 3375425)) (node (node (lf 14161207443) (lf 963875879145439260) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1080983765792981082) (lf 34638307581975) (lf 34638307581975)) (node (lf 61030076604459) (lf 7453340374375221149722) (lf 61030076604459) (lf 61030076604459)) (lf 105562444922908)) (node (node (lf 85232590957989897410068490) (lf 8855473077860397006892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5973270597) (lf 1130500273828397082) (lf 5973270597) (lf 5973270597)) (node (lf 2056439) (lf 13153910852) (lf 2056439) (lf 2056439)) (lf 1053942377691824182)) (node (node (lf 15369347237) (lf 1116992771199762486) (lf 15369347237) (lf 15369347237)) (node (lf 103367511432038939215151126) (lf 7231799291609604079624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3449251) (lf 1080987065200279648))) (node (node (node (lf 9887652990688889487364) (lf 8634085116382599184408) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 1080987063388209236) (lf 12819226791) (lf 12819226791)) (node (lf 140752589668512) (lf 82473304375316) (lf 140752589668512) (lf 140752589668512)) (lf 3342687)) (node (node (lf 98966248267908) (lf 136347495596060) (lf 98966248267908) (lf 98966248267908)) (node (lf 1414164371814629418) (lf 1035953267077333092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1941739) (lf 87966299504672) (lf 1941739) (lf 1941739)) (lf 131950724382748)) (node (node (lf 6375612447) (lf 1053941275965210676) (lf 6375612447) (lf 6375612447)) (node (lf 663561) (lf 16845684774) (lf 663561) (lf 663561)) (node (lf 8121147495) (lf 909831583300108350) (lf 8121147495) (lf 8121147495)) (lf 126453166161978)) (node (node (lf 15503581351) (lf 1080963974583681078) (lf 15503581351) (lf 15503581351)) (node (lf 5973401625) (lf 7453250292487068925960) (lf 5973401625) (lf 5973401625)) (lf 3293463) (lf 774702701744455704)))) (node (node (node (node (lf 7158066364012550996100) (lf 774702707247513624) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 1053967664244621370) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1794139) (lf 7969876220142187741192) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 1695919) (lf 963869282075574300) (lf 1695919) (lf 1695919)) (node (lf 16174817457) (lf 8855419057754612645974) (lf 16174817457) (lf 16174817457)) (node (lf 1099008066820260004) (lf 118757188632596) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424633)) (node (node (lf 48930482233367) (lf 1053968763756265500) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819284142) (lf 1130500272620437512) (lf 12819284142) (lf 12819284142)) (node (lf 132507192058031) (lf 111061815083046) (lf 132507192058031) (lf 132507192058031)) (lf 819754091852234763)) (node (node (lf 123708011454609) (lf 8486511179185817124916) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436465223) (lf 2007110) (lf 5436465223) (lf 5436465223)) (lf 136905708437720) (lf 105562445430848))) (node (node (node (lf 13221798021) (lf 8855256894083166552088) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 1080969471202066496) (lf 103915460059301) (lf 103915460059301)) (node (lf 794709) (lf 7010456379322219577356) (lf 794709) (lf 794709)) (lf 3408183)) (node (node (lf 11879587985) (lf 1116992771199516700) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856916) (lf 8486511200076538052698) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108016365720846502) (lf 87971265249306) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 83568521052171)) (node (node (lf 119307817394313) (lf 981879282807029804) (lf 119307817394313) (lf 119307817394313)) (node (lf 13624713411) (lf 1130500273559961622) (lf 13624713411) (lf 13624713411)) (node (lf 1153054011731837104) (lf 1071950177185087530) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 100059450884107)) (node (node (lf 15235113123) (lf 864791189650931766) (lf 15235113123) (lf 15235113123)) (node (lf 14698602707) (lf 138002265931850) (lf 14698602707) (lf 14698602707)) (lf 1720444884026638398) (lf 1008926172627337306))) (node (node (node (lf 1138699) (lf 1026904284635758616) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 1026938369496236116) (lf 4228243499) (lf 4228243499)) (node (lf 123160269340878) (lf 96766418878476) (lf 123160269340878) (lf 123160269340878)) (lf 3522881)) (node (node (lf 1220629) (lf 1035933474257109020) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 8855464099248444571744) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630361895557480490) (lf 909811792090808346) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 119852807454731)) (node (node (lf 18143888236565) (lf 1080958477025542188) (lf 18143888236565) (lf 18143888236565)) (node (lf 663623) (lf 1130514567479771162) (lf 663623) (lf 663623)) (node (lf 2056419) (lf 13556645962) (lf 2056419) (lf 2056419)) (lf 100064887291958)) (node (node (lf 125906229502117) (lf 963870384271835190) (lf 125906229502117) (lf 125906229502117)) (node (lf 122609976631447) (lf 7010456377123196321800) (lf 122609976631447) (lf 122609976631447)) (lf 3178765) (lf 1117018061242564708))) (node (node (node (lf 774698310208405636) (lf 8486529178191163850776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622125) (lf 1053967664244621396) (lf 35737416622125) (lf 35737416622125)) (node (lf 7181475939) (lf 84672327663636) (lf 7181475939) (lf 7181475939)) (lf 3391851)) (node (node (lf 84023517438318590189256710) (lf 1117010363385823260) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834533905444192282) (lf 9150666049822886068324) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16175177901) (lf 8781559994178788212768) (lf 16175177901) (lf 16175177901)) (lf 8455946251)) (node (node (lf 4228112407) (lf 8043645206227906461748) (lf 4228112407) (lf 4228112407)) (node (lf 12175256455500754599946) (lf 137999850012710) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800663) (lf 1071961172301365310) (lf 8523800663) (lf 8523800663)) (lf 131950724382778)) (node (node (lf 11208532105) (lf 1026926274868150330) (lf 11208532105) (lf 11208532105)) (node (lf 8120901717) (lf 104462731952136) (lf 8120901717) (lf 8120901717)) (lf 3277083) (lf 864774695634042904))))))
set_option maxRecDepth 524288 in
private def p21486 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1612a825716e907b64ab82850c5e1a6430781ed1c1e2dda0f6c95716ea2e2c25881ec8c570ebc22e461784fa020c13d85a31bf20c7c0fc8df70a4d177605a8b3e8ba30aac71945cd842e023c70e8618874f1a6430742898c12090634c85dc8203011404780ab0201020e0418bab172a09042e88b7b074e2cec0228e0104b6158c2ab82ed0632383419082731c4e2dd4032808f0bca2dfc2e685370c560a222e8c24117562e5404185a50b46158c2ab8e0705da18c47028e0d012e027c1398617071e004400d833f1bfa17445a28b4306b60d5c58a8db316951746715804704b62e1c5d08b5903620e9c259817903d6183c2e885e9174e02cc04746178c2e2e8a719c2bd1bae0be2718c6ad0c8938be19f839a8c5b186431682869c5b2cdc5ac4617966e2d645d58083048238341398b8709ae38b41d28067172a096c2d485a70a7e2e9c05985370c2d371e0178dc69c5b020c5bb4e2782f22cdc5a94e0d8ac6155c176831e96af2df42598bb6848309045ab8e0c8bc31a9c2f04e0b9c160a1a706c083175612ac5bd4e0181662dfa5abcbab095a090230bc1b1008e16942d18ad11456185c0a785cd011e18ac2f482890ba20c84307831912bf0b5470746178bca185c047814f043100de01b807e92b3019402381b10d0e085c306860b8d4e18622a7c0470d0d0906120808312ae155c2af84bf02ba2eac5ca825b0b52169c2a78b530d0e182c2e6862b0a7e2d84059853712b1153e04185570abe12fc5d58b950a9e14d44af4b49811e01d42efc5e50d4a177a120cb490106090458ecb1d17160d845c742418b4601b413982210482387a5a4c04d0b56169c2d18b4900da09cc11082250636387c00780b500ba04cc19d4b498106155c2af84bf02ba2eac5ca85a90b4e2d5429a853b12bd2cfe034802d00fd24962858924965f168c514850b1449257e2d28acd144e0534490424180d2168c139822104820812331c6990cc525662d18b05144e084c143408d811a0a1a4abc04700922dea0d5c1ab04491a1e0d881ea8c6316ac2d385630aae0bb419d831882bb01ac0ae4083975609dc0418e1f0c620c7c0fc8b95165e08ac2d485a70a7e14d42d1895712b214444af46318106387c70b8b868c5b1a9c31645d58d3217ca2a7c5a90b4e14ea055c5f30d3217a2041c2771c022d5c0348e27009e2eac18d831f01420c841728b370a9e089c041408d8baa18c2041c39d0b52169c2d285a30156020c0468e2d167e0a1431585cd0d0e38341d5853f1c5e05e45a48b470a6e135c515814f15a138be5b08b5f16ba14dc26b84ab0a2938367068b6303022ce2706c17902fa2d32055cb951c560e7470681ff0155383612d8e0d008a01245a24e2b80c601945aa40ab816602ac594454f836600dc2d585a90ac615842af854f1c120b3c06e81e503720d2c24e4b5784ee01a4713804f17560c6c18f832105ca38040508b371c562e1c5a08b9516b209840bc8063073a011470680b3174d2cfe5ab8179167d38b65aa8179167938ae5ca8e2b16e538260348e089c5708a45c345f18d4a17c22e7c0450b9d38a634585fe9c0316ac2d380b71c01389e2d181bb0449389613682950635388e0bc80fc9c4309dc1764e1f8b5616a42d1824f04a601b413981b50449387635385e69c3709b4196831a8c0b18140ca4b378b4a056e035815a96632cdc0b080691661381e2b18557009a013c1768e068b9f032404785e50bce17a42e685cf0ba218142fe85f3032a054c22380fe9c33032c08545f58bea1a2c3084e178b4638460368e109b8701bc6e14e158d5e19fe354867e9c27184c04785d50bd905762d2815c9c2309cc1104e0f836207a20aec0d302b938361428e0b811e18ac35285e4966f057c0b08b371662382601a807e9c0f026c18f4e0581260c7a701c44508ed380619d831a9bff076c1b94dfd8b4a37ee035815c9bf309ec18d4df78b52169c321c29f0a8517662ec86429baf375c3224df59bbe176e2ed86aa9be7041c1764df18aea16f26e8cdd10c8937be1558ded8b2e0afc6f5c69d0c6b1aa431a4de78ae2379a2edc5db0d36165a6f4c58306a20f526f3c2b3059d16762b685c50b3937962b685c10b35378e2ba85969bc3176c32b4ddf8b0216f26eec193064d376e19382dd0c7b195c31bc6ad0c79175e31b83270bae196a6ecc6ab1baf1ab43194dd585520afa6e9c0fb05b91a5634a854c9ba31ab434d45998ada16626e7c5d70c820b72151c6a10c6d0a4e15182930141340600c801b092933e6139821c99ef160418782da847f06d411f821c86e715c418082cc86c70d8c67c835f1a010d8e1b9836319ed37366e68c2906be30922d0c5c30b4137361b983631845372e143860b0d4a18aa6e4c3030b69371e02580bb027201726e2c68b0be906e604c809d003d06de0db81b90ad5370e1d5838e9b8302ec09981a09b7f14e42a1826f1b7b0ebc0504dbb8b8a16826dcc5890b3d36de05d8133034536d605d804b1b6704fc02e4db1827610726d7c0cb01e136b62b685a09b570cbc6d4c0bf05490fa61f4855b07c52cae59384271655369e2b881db0949154e0d081a30b9616d20f1c3c1078615a42a982cd03c6074400f4da5837608726d1c5bb1b431a6c6cfc6ad0d5536762bc83f90b2d366e2bd85969b330ab418582f69a4f362c6be84b31a4d365e0dd827103f5) (ReplayFast.packedGroup 6 0x3f40c18e3902022df45db8bc105ae0f4c4d841838b4a27044d98a130306067442380fb168104062b0855707d616a471c842717022eec16b89b107a22f241cb802d1b6903f62b0855707d60e744ab85a708ee060c71c80fd01922df45db8bc1035604020c1c5a513662b345c082d7169903f61ce84271c722e045b78bb301920b5c05889b5011e179c2f486a70d3217f42f98151031603f20aac5630aae0bc45d085a516362c5459181ed1c81030e2b1855705e22e245c68b75167a0b5c59e85a50aae15847238b8b07d62e441e9842713b502765c3809d1c5a030c0c181551b8204cc05e804d0ac6155c174810b0026085614780a082ab155c2af84bf030602f42d18155175e2de45d68bab051a12cc26b821482ab155c2af84bf017a0134179815516fa2edc5e184b3144e1ddc0c8c291014105562d285a702aa117423083dd08f1055617985a302aa135c51685b71c8505562ab855f097e2ef45e584270321030e04e8b8702aa060c0618133012a0ec422c81a9053e2e8c2ab855f097e168c1be8b7917622eac25684d70a662c121bec5a305e62eac26b8b2e82ab2e1c04e839d02fe38ac4ab815516fa2edc0d58e45178505562ab809d0abe38ac5c384bf02fe168c0aa8b79175a2eac25984d71596085671e8a2482ab255c1ce80950b4a168c179837d084a286426b8b710162023c2f386a70bfa186410a815486fb2dfc5dc41918b4a0bcc5e28e49142d060e5d0855f0aae168c58d8b23164e2cb417984d7097e38fc592409d8c6202741378ba10abe155c2d18183162e0df46e04183875e2e8c5d48957073a027405f826f170e05fc715855f0aae168c21381830d4e179c3068671011e064409980c3079a114c23181a906fb0a7c25d8526818704cc02680c28323109c4ab83af073a01345d085a50b4e2c6c5918b2905e60ed450a845308e20f3409a895f0221060e213839d0cca060c4a78bac83070e741be409d84de01340bf8ba103222c5c5b08b51017a02c404e8183014106463188b8702fe0ebc04e8687035606445b780b1176506ae5df80b116d5064617981ab0b4e11dc2d285570ac2109c50a8acd07c204dc4238191076a2db2343cbb101622da21bec6650c3217f4213837c83572e8458c80b1165105fe0bf825f04ba2de20bfc17f171102764ab83af073a38ac047809d16ce06ac5ac839d12ae023c2f486990c1e0ebc5c78b790d0e2eb25c7c2d51c7627020d5c39d12ae023c2f486990c1e02641378b8f03562d4a5c7c39d12ae023c2f486990c1e0ebc2b1855705d2383c5bc8b7d1702109c4e04b6784de168c14f8dfd0a4d02762f5868b0ce6179c35385fd073a2e245c68b55171e2e445b3842708d2114c1e6809c972f392c5a74b85972e2e1426b8b9a9c9b11b41f34e4b89ae2cf25c9cb9309662dd20c1c5a9166505fe1318b7482030b5c080415d82fe060c5a6815d16c52b2e5bc8bab0b4a157c2ab85a3097e2eb42598aca9c9312c45c149fd866a27064fe89c09c830bcc16b89b2978b169417985b714352ece1d78bc4966701a40378396959b169450d8a150896284a4a7c33d06fd1f0e0bd817d17651f0612e8e0e851b2eac5bc85a50abe155c2d184b3097e1f043e18acb142e2b3c050850b04d22b345c4828d0426253a1bec37d06fd055e05f80a08187158c2ab82e90221027604e85630aae030c1748112818705ec04f809900c6168c00c80c3019608940ab815305e62cca055c08f015603fa059c5a70b52168c0594bc78b4a168c1c7c06f071d2e865d08361174d2cbe5138a2d0a1a28aa513cb2f144d2dfe5df8bc709ae157c2ab85a31c822dfa059c27901651a1e25886869c8f0ebc318c55f0aae168c13786309c8b06c42598e129463169c2d485a30a6e14fc51885111455390e5c08bcb0abe155c2d18bbb1c8312fc71fc4b3144938361348e0c9c7b053448f4e3b884610945e04bb580da168c13a8225003a16941d6838e96632dec5c3421596e22ed459882f3044e055c00182149c732d342138b4696672d9c0af8b3286fb097c1798005000e055c1be821882030f4c08045e58bca023a49ec2f31279384e70981ea9c6b157c2ab85a3097e2892349c6a90d2615324fec5a51c6a0c2c1878a1a938316944e08a45062227f271bc2f3062538d62d289e5061a26ca329c68b0ca538ce136831e9c4f09bc2974e1d809a0f740864e0d80d2168c11e82208bbf177c0474e0784de14e25bdc06d16f538066d983289bfb157c2ab84ba9bef09b418d4deb861a0c925bdc5a316f5191e357861f8d52191a2f1c68b0c39091630f86750bc500de03480b9048a00da6f0c19d08f136ce34f865a96f706ec1388224905f218c417898f01c622a2431c86301c20394479486390c6039c4054b7787d604d41f0469f8d421a7a2f6c5ed011d2d2e33786790d6907a615582be8357011c2d18e0f03d206ac5aa408381060c6a322c3251bc219125a1c1fd05d12cee6f582bc965715fc22585bc8d570aac15e46698c260cea041c27b04da020a30bc2ad06220be2309c0b71c110a1635686ab1be107b65958b168167150c295408784fa020c13d831f1c2e185c13e808304f6158c2ab82d505da0c6c190815d1c560a144ab81ed010e02cc5c78b3b075a0ebc5bf8b61178a2efc5dc8e0f067a109c30986750cd20dfa59dc55f0aae168c318c4bb0a5d)) (q (ReplayFast.packedGroup 6 0x6c4179814f04320c8430d8dc1074e18320becc711a2a08b40f68054829f05f40a7817e810b30146688263004e347c08a80bf010a255c056c32d0341021612e893f1b820932013cd35004e02140568d5e86630cc419785b4810b33440138d1f04c619dc0428e1b18d202946754085810a3012058cceb0162357a042c08503621a1c30d85ff042d19de68f80271a9a06c404282f30432186c1d380850ced2566065812f01e1255e6a681b102a118562ac859a8a9b0acc16640279a6a153401345cd817238222a6c3771abd05460a88c688a6713dc277426d8c7a0c920bec1b102fe0b54634812d02a3054464d40279a3e098c4ab8cd1004e02f46024027980a05f4013825d04da257a1cec485093909b60b08cea804f0cb46e0832d04ba09b4013854d12b109b60b181a10272326a0bec97718d2012c136806901420e7412e85cd02e605f467e86a119fe33ec67a84b30a9e185431885330a291736136825d0362011c2e6497792ee31a4099802d00b925de659854d865a09b418b82d50a991736025806500d217740508227073a17324abc95719a1257e01382031a2125661018caa8c1b053c30649579a3e253e6a6825d03620bcc10c86870c3524fe14a85dc90c70134050460f8642183c16a812d029d211e27e85b48f8700b410185dd048e1f0607880f7019e0b32356c52d0a561aa624584ee8d4f1464050426384c63502303c6310c291786065811280eb065403a85e10c0d098e1318d348ce319c41a74679875e19e2352c257095a14d428a46a184f636f234cc48509dd1a5e24584ba8d2b13cc277428985120652341c1b100ca1a0a013c22d004d1a4615582f68d1f0af431a865906491a3607f8dc500111a2e049831a8c0b372c08045e58bca1812343c3a70cef19dc2a746838d0619dc12f46839abe0e7c6ac467d87ba0442131c26300a20832131cd1f0cfa098a33cc27b0a59098e13186788cfb347c60285ff0cf3015433bc4b11ab109360d880651abe32cc0bc8d5909620e7c12f4249849a16cc124462d84aa18b410b467589ee16d22ffc2270bb9153630685f50bfd091613d80a0848319942a640738482010a013c027035e01cc12282168ce7197c193467186860d042b5466f8c6e18ca327c5c11b5905460b181508c170864305864e85df04342c982e882a3031c0a842e785ce157417745cf82fa173a03bc06100ed097e0238e1282a3097c0a8405584ba2562021c04300a9085e032821682a7018c0a9407380c201ca1a9c04906a507be02381ee81ff011407f437f80ce0dfa03ac06100e9086603282188cdb1a8434a46618d4219b2320c6a10c8117ee35085fa8c4b1aa431245e58d4a179232fc6610cbd1936330864c8c77198431d46038cc2180a332c6790cdd195634886828ca31ab433e46318caa1a3a314c6550ced186633a868c8ba71a2c339454d8d2e1532004c5d30011183e179817b04be0c4a306c0470f8117fe06480451c4517f60368cf88b4315b42d045f38ada36e211fc06d047d17ae2b68dba893f15bc24f42d18ae20b42275c5a309d507ee02781fa844b01b4112421d80da087210fc06d043d088603682208bd301b46d2422380da088a218c5a5086113be2d184ee8867169421944358b4a10d2217c5a5085d0446026811082270134089405d8096017203fc06900fd043e026810e821b0134086449d8ade1272252c56f094912862b784a0894715bc25144ed8b4613b2278c5a309e113a62d184e8859f15c416742d38ae20b4a166c5710599166e2b6859a8b3f15b42cf415980d6056221bc5a5086d02ce1bd80b28bcf013c6cb45e397422c9a2efcba1163d16de5d08b128aa72e8459144218a0216d2096c04d025a38621e8c491003d0ed6065810b809a042a1d8c23706fb18e419cc6910c510cce2e38542834702dc03482f300fe068c0d085050b960c0c2da85710aa22cd4277886312ed0a36282824a84c708ac63441838962337a0a8c06502f60bcc0c1815083db12c46bb41eb8aa60c0c0d04183830608620d5c45d08be0efc21a41838bc617fa0bfc263008e05ec71b8e0f0c1e1a64328415d867216bc199414f9a3e030e16b8cb2816703f406180bd167e389404ecb3716b22e7404e8b7b0b56169c2d4814f02ba0bcc07e81ff04962e8c0bf85430166060c2d385a90a86155c2af84b517562e9c5188a268307168c5c28b9b173214cc515417f85e616945ca8ba9084e24fc1148b7282bb2cc404e414f813a080407ecba1164102ce1d780b2813b2d645ce8ba3013a109407e4101808e07aa047c5eb011d03f62d585630aae169c17489fc813b027470680c38b520e5a03bc5df00ed02762af85570b4602740618e2d02f62ebc5bc8b891756135c25f8bad159612cc0a78a248187030c5ad8e4702b9030e72387c2813b2e742ab80c30abe12fc07e8e2d0ac6027417882f302022df45a38bc316ae0b5c4dc410181fa030c71685630aae0274178810082ab22c418788c282030bcc2d285a3084a28644d984d717060b5c5a28b4f172e12cc71a40fd818638b42b18557013a0bc45c48b8d16ea2cf416b85a50abe155c5c584bf172610944f040c38ac6155c04e82f101862d6c5af8b5316720b5c2d285570ac2391c5ae83eb16c60f4c21089da8187027406185630aae0bc40bf8e2b1c8e05545ce85610aae391c1f5863105e6) (q (ReplayFast.packedGroup 6 0x335c66c8cdb1982337423384d70fa52da63e6878d0f7e1f1c3e2850b031a33ca5b3c06900d632e463d816918712d1e59f8b67168e10f45b44b6f89fe093a5b5c6550c952da65b586ce96cf004c3c4811296b701a4036806b187632ec0b48c7c96b30c443cf4b478f9a0c443a447a380d201ac5a3475b80d201ac3abcb5916b5037e59f80130216037c3ad813502622da43ab475b8026037c08983ed0f122cfc07c8749055a2d9c4bb40df8026044c3c48b3f012e037c3ad86e116de0c7c3d149778af625da3d1c01302261e243a4810b16ce01a45b88b59033a1e8c5b9cca102c631ca5accb59191a058c6254b7180d201ac66c8c81187e1e8c0b4819d19812dbe59f86e10e9215ec15680f9012e01a418b878d06162d4416e8b5905f2187c31f4b6d9b9e1ac25adcb5b19811d363a682dc96d305345a2c06900d632fc61e816918fd25de16e85970e9b176435146d784060cea189c57112ed037e04b831f0026037c0898789167e03e418986d70e921d34180873116ce2d8a36bcb4506262cfc07c843d01be2da436b83010d962d8c5b5c3110e012da6037806b0616333c2128d4c86272da42d6831296d304b419b801302261e243ad874c968b10f4367475b887a1d5e21d86da8e9b04b43a487570dc10c4e096801302261e24189874d0e921efc37085cb0eaf2d143c6474d825a2cfc04c809700de01b43a687570dca172c2e386d70d5a1c0437b830b09da355428586f08eaf026404b806f00da01ac5a2814d0eae17242e587d70d5a1f64276831116c21f4a3abc099012e01bc036806b0f22171c3cf86ad0f360c442768cdd0a161e5a3a6c099012e01bc036806b0d9e1d340a685cb0b8e1d0c356875f0eb613b4186875716c3142c66e4313802604b40898b3f06261104367431388c61e24034806b06261e8c5b386e119b233c40b08c728f1301bc03583bf08690c4e2318b6906260c44380814d16d61e245b04b6b8132025c037806d00d617243dc86ad07fa13b46718ce1199a135c3f74b69968a2da2189c313029a2da636d83fd16c10c4e231806f013a02640358cd91982119c0d5831296cf0c443e64b638af60ab415f866f05b91e8e3d183fd0f7d1e263c483fd0f212d86036806b19a634dc1798d5096a315ec156830b1bb52cfe59f86d2969f162c2cc4b3f8026042c0898b3f081e2d4259fcb4f167e026404b806f00da01ac2d685a70b92172c3bf878503561ab43b7843309da1db43bd84490a1635b259fc097063e2cfa582c30316092cfe009811302162d3c2ce878100162d8419b830101ea01a40358b3f07fe1d9a5b0c0130226042c5a7859d0f0201a4035819d025a1dbc59f83fd0ecd16762c584110b392d6e6408169187d2d660af816118612d5e0b18c4e96831d8c5a0874096a311043b74b4f8ec61d0404b8317168a1d8c3a08097062e01a4035812d0f0a0c3c5a3cccf18ca058c64b4b4580d22d1c5a28b4d98ca05846734b4780d6333c5a2c30b16830c3c3c24b3f993e334c0b18c6a837b06f40df856a967b03b41694b398afa16ea59ac1b504392cc6018805c8c63171c27e853a850b0a1434d449988fe126230dc61b1b350b862c58b3085b30b642a382e08c4318c43104b31881a2c8a597c50109392cb6036827301412ca627b84ea964f03646fd4b2581260c5a055c04501552c8e2e18598964312342c8856a963f0254049852a9637034c0894b198546196a58bc2130a1634f258ac3111be92c4e20985a0960b0a5419d4acd83a60b32565c5c50b6903de1df843081e703dc00680f29463142c2dd48478ada1704423423f84ea08fa516c4f30b6928ae2e085b4944f13ec2a14a258c760af2375c3890305187630e86ea94330c3417d4a17820e28562c983ea9427164c17549fd8b920a7c29d49e18602076c16949db8b8e16d24e0c5c708f126d6154830f05b925de18085b492bf0acc168495786020b3a4a7c389086924fe32482a303d11f0e2c9810705d5137628584dc8f4f01ec1cb4699890a13a234bc389085d1a1e244801e8d0716cc2d785388cef172414f833a8ca709cc18d44218ade1082316c489090e007a30ec4430f4d186e6d983268c1f0a0c11a460d85560bf2234c06700ca11a2305c295066917fe34f859688d311fc26f42ff855a0c4417f43d180d202dc05043a19c5e0e3a189c0ad19b5098e24584e8849b034c0ac4219891614aa0f6c0d902b1068e2f585a1034d060e1df8455085d053e085811307ba052206dc0cd02b102c627a8698815b05640ad80db085d021611481af0c59009e69a80850162009a042ccd11a3e098c70d894e804f334405680851a3e053c013417f8a5a1a5c295417d89260f420a7c14f04ba011c032811502fe05f4065810d1ac633ac6af83cd02ee0e84234808f0ba6108c229417f829e04540be80cb1c3a33ac0948d6082fb33ac08e8cb282a313dc356414f9936048c67540ad99a2098c0138d1f010a02b40a780bf022a06820a7c25d03620cb40a78d4c815b386c0d88d4d02a204545d08d4d015a030e05f81a0815b06c412e82f304321874329817b06420c4c16a80c3021600340d14085810a347c668825d19d605cc3414085810a02b4602414f85e6182c30740ad9a3e009c08a8263040602b466387c3188608b40c18054815b098c01381151a3e080c05f87c3029e02b40be414f84ba) (ReplayFast.packedGroup 6 0x10fc45b4d978542150a6c5c44114f11a1e252849f069a1a1a6bbc29f066935b622089889ac7110453d4d619c0e150a6afce270a85357621f89129ab716441764d5988222d3a5bec3bf16f9355e2418d4d8b2233726a0c43f12212cee59d8d9a9a6b10fc46d4d1f887e291a68ac43f114534462e08cfe9a1b0ffc6cd41918542064267fc58d0b3533f60ce847499f7071c67cc2a9057915061a2854099eb170429c4cf383862f22675c4810a2213625b4cb690a71338e70a84d899c30eb40504cdf8536150a66ec1f90975335e14c8cc298ff0c3c63f4347868e1252668c3ad0a7d333614c85429997163c25a4cc7875a14ba339c6730d6d330e0eb824a998327341878a6e96770aa459d4cbf83d20afc15489b6989b0c0c62644bd897a165a405c18d10152a6e2258a9a997719242ffc5750bfd32e61818aca99670c2c30d4cab861e186a653c565096932861e0801e993738042cb4c8d8b8e11c2645c581061e16ea643cdd70d2132066ec85ba98ff175c6ea4c7d875a14aa138c29504e131ee2be850d0b7131ce6398a8e98eb162425a4c738a1a2a1a638c2a3058531ae285851115c931a628585111511318607380e5102112f625e869c98af0f0c2b54aa7889a2a9a194cb190651314e2268d52945715b45154c4f8b8e11da0a4c149028d2b2e2b68aca8c1b18346eb86aa951b14245464285850a165a270c4810a221382626c29504a52f2e5e58d9a989713742858c478caa1acc2dd41e1869a07842514c3b8a1a2ce25dac29b18752ea618685d096f7075c2524b6583ae127a138c1d704a506ee0dd8271044903d606680f4852f0a5c1294b5f8622185c58ac6470b751bf62c08b148d971bf4365437186ce0dc211fc5b3047d2d7627e8542847b02e411e4b558b922ea25a9c30f1bbd12ce031806716be2d740328b5516f62d4c5da8b650abe155c259469989ea1a622f4c2710bd131163b984bf80c6019430644b3896612fc30e4c43838e08da620c5670975178624284f5093d07be2b482ec829304442f08148836306c40f74c37807603d25b9cb7319b12d5e61b8b57198930fe42d843d10012bd626784c909a62bd25e1cbc31b9925660178958987b123c00f4c3b8b9214fa293c4f709220e1c27441b3836607ea292c525013e149a11ec23d187300e403f45db8bb616e2055c175015e02aa61bc16902be3112618c2830651010e0ba80a9008501ce0398608980313f424f42f18b260bc25bfcc0118050a262d6839a8087047414480428c5313ec5bf45f988a618a42fc4379861a2c5a1b8c37106f2363a616c1b104bd153e12e854e977730b4612437786ee2eec025835f180d0dde1bb8bbe98030d646004c2d86b2307a5ddcd5b00962eea5e5c69d0c6a37525e4c483093d2f162b2855907cd12f631a82c2897312f42ac84b897870de41b38d5c97830dc41b38d56977f0d9c6ad4bbd86be2eee1bb8c0297732ee4661816318992ee60b4815f18812ede1c484e897670c346f84bb181ea05025d7c5d703d109062408240975b13ec24e4ba986060a6c19d4ba78b1a1b3a347c2a90d1d086625d821909792e8e604811f17a92e7608b8bd497372e6c08e812318ed2e6e645811919512e661878ddf172f0c945cac65f0d6d2e4e31a82be8b07120c25d42418b0609046f44b9182f205ec6ed4b8f835a0994080402d805a02d402e4b5b80de01b428384d716b61dec3bb848b09e12e3604a80930a5d2e2e05b807e8a830d1c2b541ef84ba07ba29ec53d0b5a1502415c6510c65201e4158b8b100e03944774b8b81c2039c42f482b90562294071898a9713164c2b54b878b9637225c2c58d0b312e0e1df83ea847f1214058823f09d12e061c4839896ff120c24e4b7d8b260f825bcc30f064d1aa6037806d0d5128962c486ce8cf7289433d4b758d8a01a4036829503a60922394c1d305a51b16362872896b701bc036850d0a221dfc5ad877a8fb3144465b47bf8132025c037806d0ab216245b747b9845e315a3d5c5890b351d1e3a387bf08961f323a3c447089a1f62367c5c50b351b1636286cf08861d1a378c19d06751b1636286f1012e1eac221831f0f720c4436087b909aa026404b806d0f5e14ac58b47ab96ea1c043d54b758d8a110c378470180de01a45ba46f180de01a438086f116eb13dc1cb47018d821bdc04c809700da135418f87010a560c4458b4b7189f616d25b7c4ef09e213cc2964b698a0e16ea5b3c5170a751c360ed849e8d8b1c3422186c496b713cc2764b4d88061d6e0728dec8d8313f4599459d8d821d6c179859c968f075c1244b3f860601a4036829b16dd1e8e15480e1057d1d9e04c806f00d61e2422f84328e531b4c22187668b3b01a4035859d0eb51bf6116822918c11b6e34e86350d551b2e629822b1a191b060368b5b0d8205840b18c868d832d6c034806d185a057c62346bd8d961b6c35e80e70d811b6e07180e10e511b2e35d86cb01ca1b6a372c5871ba51b8637e84430f6916765b382d718ea329c0b48c3681bf1b8404b80df168e0c7c009810b0226167437e806900d61e8c667812d16991b865a380df167e004c0858113012e0c5c37086fd087a1e243e446e18132025c048806f00da10445a785ad0b8617043c4845d034e1ab42768b7116d21b8437287010dee1bc4224850b1b152da60a68b6896e301bc036806b1996)))) (q (q (ReplayFast.packedGroup 6 0x16b424f43f387e617fa75ece6b003e03ac1674ebb83b6120c16685b3093d369e27d81db1bae369c24f82d1068600f4075801e9d73122c25b4eb78602153275ac3011d67076c2a64eb183f2081a757c5e7040d3ab62d283129d57370c1f04e75807e318a5b6c5811ce908862c08b6d1bbd054e063817302a506fe110821d037e13a2750cea10cb1348e69182d71aa13aa61558c709d4f37640f44ea596a63a8e5ca86989d43187c74e4e9f81ce375274ec2ab05f10f561dc83d49d37052c30b4e99855a0c2c16d4271860609c274bc1171d2d34162798d049c4b0c0433b4dbb89f63892533cdbb14cd078628281e0970313dc5c04c3d8b1a30f25c8c1731721173e03185ce9d2f05d473e4329865207a274ac02f00b92b361828acc9d270c142da4e9182263a3e15b82ce9d1b0aac745c0e11bd9055e13781569c8b391434c4d5f9abe14e2386c4830e192eee64f8c09023232d21ccc06900de0e6253dc06b00de10d21b8c371177521ae4358a7a9d130a841034e8193420fec4388e4713d139ce08482ec9ce3388c7394e4182060bb2706c1f5063537a627d834d1c4934c610986909a5f159c2ac82ea9587111423a4837861a20da4f4ce0d13d121ee6f4887b1585296e7388a5a9a5b164c7204d0f971a14fa640c30d19021aaa5cec51b09d508ce10982329057115407b45df97362f945ce8bce8b6f20ac26d40878bbe021c2db4d0784520c92682c51709d5340e114869098af163c62b4c598bd212e23dccd2d0f72340a365c6cb1a5e31641178d0498c701bc7404c5b8b5e14ea62acc551a62318c1168d0e98ab3154114822f18b5315662a822b1a0d3a1e18682f89d0b09a41104b89877e2e22741c26904de13aa58ec2690439021e70b808704562c72740c33f003d39fe13d831e9cfb031407f427384e608924bcc97912692f1e5e3809c9cf704341764e0d880a38322ebc5d70579382670484349cf309ec29749b58b0226d2738ca33061627e234cc30d064d06d624284fb0d3213bc0da8e7085df0bbc1734e77819202aa73accf90cde26d23a6c5750e9a378a736c5911c4615aa550ce6d154138e632884da93eb0c2c10989f4829f053c0a04dfd880a37f253dce3914f526ae17680d70ad525e64bc8213135539ce2c98c569ce313bc28d821c9cd70ad415b801e9c470ae4711493d99a60c8c69b893d1aa1388e15d801e9b4715d46d145db8aea176a70dc27903f52a865018311138d194e32982e890f7112c55044079c4621ec2038a789c1f164c1e182bb0ad521c643883ff1c352c5650886ab1329292e08382e6942f107450b841485f70c3458a82fa93630c3418789b093d327a44eb43fb9c1e29041fd8a4a9c1f0ffc707487195320fec578486d991639ac2dd43239aa2350c1918cec90970c2c425486b90d621c4226886c87e30fec1f84e6f93f60c444df4e6d861e39ae18689bc9cd319043584e67819e03442b549dd8aea2772732c6ab061a321a5b2c48509f22d92731c30d187521be18d82e68803075c12843ef90de10041f74e618b5a0e861d083969cbf0ffc205885894c7163c25b486f94c60fdc43343ef87de21ba72ec10b07cd396e2ba857b13ed396623f84d89caf083459882069cab13145844b698aea1abc5b44e03830a380a568c43b15a1394e72782cc9ca30c3c19249dd8afe16044ee43a187560e82717cb950b7530f62e184130b312d2e2c7856b091b123461e448f891e38ba1ebcb4b07ad0a162ba82849aef13f4321467b8b9235da2ffcb2b0bfe1ac224cc67b0931393e0e681d9003d38d624684ba8cdb0aa42c0866c9be7164c6f94ac589fa0e6a2e9c6250cb1114e1e08b20811f023c2e9845294f72b1453d4c6b98d638d45774e4b8552039415f4e49887e2a4a54fc44908962a7a723cb531bb233e2435c449089621aa6a3c50b0506351a623cc4708fe136a53ac1c714ea08da722cb19057d390e4e8885f01f6297a22fc09508bd368e6d185968943076c2504e41878215aa71fc3ef080221b21f8c3f1080e216271ec59b1b5a162c20b4e3b8a16322a71cc439087e29ba71bc55b086938d62848ae69c5f07cc25d421f836a087a716c483094138ae15482dc9c53164425d4e2789f62f22004ce2900110bc608382f09c4b07742524e23880221ea70ec40514e5386e2028a7a93d30fec4f44e198c6e38560f38e13855215ec16d4e0f880a28e24d0ce0f13420fec4c94e0f880a0ffc4c44e0d87fe273a43dc87b07f6219a704c3ab08bd2aae55583fb080a3822555ce0d07fe2aaa706ca5d07ea29e2414c82908762092555c3ef155538261f88a629c0f120428484da9c0312ec25a81f70a5537f620583f510d9087e134821e98e315d46f64b97972e16ea53acc710c4d104620885f291e729d421f844111e529d653a844312192be626984d115f137ee3518d9a9537112454d4df581c2062463f4de9889a11245554ddb8bba0e6a552c44d1549375e24481cf093d374e2c7856a9b9f0c3c6cd8cab0d3611946cf8dde9b9b10f44c34ceb8a2233ac70a8b3899eb13ec67a46438b92190a5dac4ff1769299e5338439087a23b2533ca67088223aa6e5c30f0d1d329e65383e09ac333ac70a8d609b93110c46e4dbd8886246a6ddc443087610fc4804d618a2215f42dc4ac5887610fc562483581c620d2663cd61198d36e614f853c9b4b) (q (ReplayFast.packedGroup 6 0x80c1e982130f01009e00b82710802109421484fb093e159453d8026885310043f384c90fe1100604b809100d201b467f8d110b5a16bc20082a4884b09c46ab801684e3005c13884831da21b121e9cbf509622f9a138c01700d201b4362850304e23b440eb855904a216bc2cd8097062e00540fd875d0f3a1e043f3830b14010e8e5dc8c3286ff17043d543538a022f220d8c30d00da0a0c58b8d450fa611243e2417380d201b45a34017802e05cc0d887df098a1f9c26787f106a6025c18f435380da34143ae80691dc21e743fa830f06a608040ff82490d961c6a1a9c581061e1fb423f84b90a0e1e0464582ad0d5e187c33f869305f2396421283b714f61f2217ac55d188106c60d885c1012e01a4005801500d60bd42cd8dad1b6a162409b813d063e07ec1a984c50dda1fa43bb8ecf0ea90d4e3a986e90b3a1dd217ac00b0122017216bc06f00d638da0d8c1b105ae01bc0348dad0b5a0e5a16bc097002a16240fd855d063e3bdc04b80910026002c00a8b330b661414152820703ca0b3c09e80f0836306c42cd417382e6086667f81b18b5a2cca0b9c7df0d821fc426087e70b2207e40bf41298b920c4a02fc0970635009e3e4843b0f69005e01380170132025c037806d00be1f9c3f48777174e0c6c3ca830d1822344429681b10fca33fc2d684ec80bf009c00b8c03095e12ac254805f098204a43f88d770fea1e0404c809700de01b4035831b0f3a0c345f98c1117be306459c82f50a5e1abc12786930aca10a44a787c882532e9c68880970636026429687f30f361dfc1868c1880bf026404b87df0fc61dd45d3831b0f260c3460c8d110a59009e00b8c03043212c4013805f0fca025c18f812880bf01bc03682d6804f1fa43aa8581012e00540fd809900de01a402f806d00d6141c296852f09aa009c1d1831f1dc21e543bb830f1c5e2f345ef8bf302e6029412e8c2c8433025c00a81fb013201b40358be717b60864296831f17d23b8419ec2f31681086604b801503f601bc5f6806d04322fbc25587e505af13dc276424f8132025c037806d16dd04a606f8097002a07ec04c806d09aa14bc09481b1043212c43aa87e906221dda10ccbe709ae2fba0d8cbf309ae3062094c097002a07ec0378c1117b22fb461a82d70ea9005e04b824f002e164418f4017802e04a40bfc099012e086200bc1b102fe005c07c824f1806025c19e856507d60c7c688806f00d61f243de83d3184e10945f1433d897604a61278097025106c6127809700de01ac21a855b0aca12ec094c1f9063d005e127806f00d6005c0bf84350ab6159425a86c10e0204a20bfc7190fbe1b0426787f0802f093c037806d00d6005c5ee8bf717a62fe4213817e802f1d1c00b806f180905fe04b831f0132025c037806b0b220b9425c8e2902fe159421b8de50f91005e601833d0746093c2538013002e26c41bf86670cc60e9c1a983cd06b2044c16a82e503622faa4d8c06b06b22f842138c20802f005c005834e8e8f300c00b800b06b20d3c5eb424f849e3be238cc09908ba0b84230424f9dfa162404c8017178e025c037806900da01ac2cd86cf0b5a16bc2e185c10d521ab40d58c75097210cc06f856507d63bfc0fe824f0e8e2fcc60c8bfd0a6a1c623a3cf010e8e1e143cf871d93ea1c723a3c06f00d626c43a38c2717c630ac1798b5a936326c43c54f0180da2fc277fc097012201a4036820f04a20a9277ec5891de93be63fa8ef91df7164477a4ef98eba3be477b879c9df30c3c5ff4ef780d201b43628303052a182c2d6824e8c170c0c3054ef583f212ec2b382e88e331c643f582130efd3bce36086ac8d0f14043434ccd8b5e16cc6664ef19de2232421f88c49de31104504c44314113bbe00d83c51ddb056421a4eeb9472110446a4d419a8223da774c441087e23ba503ca07087a10ec4624a07918e110c5034ee78702115c2174ee580da01bc0584ee3860a074c1254e2f861a38bc34c4ea1861a3a8434c482181762cc23fdc8211076039c3fd4ee1967e1b1244fc98501c6227a76fc1fb04093b760ce86769db7241421d88f69db309dc18d4ed791ee03944564291852207d4106415782ae14e2413c8271006039c42c42fd84260bf21a2c34508560e3a76ace67003d3b4e06d843483bf140c0ef8bc89da3075c281849e9ce339c400f4157875e055a6c9c4fb0a7134ae2d285b487af15fc1eb85bc9a532f1c19f809c9a370c4415682f682530ebc0944d0589163412647c5010949295e06680d1086128066a584b11a35271652b8a0106222712330c275044919166cc830b0c890f66320866105ba152c1ec4c83972a2de261acc351a5212ac6954c35896212b46c94c33990630ca0b0cc35190a05846484c83991e05846414ecf86221d5a5d1c301067504a613d852a823b2e8c094811d196901ce01080729d9b032407f4ecb837a0872764c021008517f60de85fc81af035c08942f9855a0be2526c58d0b3d235e48588090326237a069c0d30219213e225884f03260634401484f909e062c46b487d90fa293442b818b11cd21f67648913031221f2764c193031a204216fc4fb13f9011e022804705bd3b1e1818295066a16b41254ec5805a0812761c5b30a853b06065810e972703945c94ebf820e051a30ac51d096d17fe0ed85ff059a16cc2d78615093d17fe2ae85670b36) (ReplayFast.packedGroup 6 0x394455477f91ea03844c8477b8eee23ac07089868eef038c07288a08eeb01bc027827919c11dbe2d685b306691db62238ab88ed32a742258abe824f2b0454f8ad682432eec0908c77024e2f52090c12102362f3a38ac55b0ad20baa14dc29b0669198e386836d1849097612e8714823b0474331437d85523a2a118c23106fa0af23b1c5711d25128e28184a28ebf02bc705475d85ba0f3c6ef474d9c1210c21fcc311055a03ec1fc874c8eab084c68d475385522e4c34e8d9c8e930e2429947479a82110c6c547438b5a0e4a3a0c5670ab20ba239dc50303ae2f22347c11501e6177a213c4270d1e0c3c18888428e6f0c046f347318a4a14b41d684ee826b04d4086472d802e0282391c485094510ae230842b085a253a38ec4f704c51c66100815c800f165420e4005800a001c07f85f502010c5e02583168c4300346da421784c2085c3108514868b0eac1a2471580ca30b2388c22900a9181e30381008e1f39341f5470d8e1a307c1b08d908e1b0d541ad8c28880f101c1ff840b080a2172384c2cd1bce00ec07846f7948a10f447346ed89fe0a6477146e990021b4e21d88048d972714514830b13e51af64f88a550616288a34ac69513860c444ff4695861e0c344db431d938a0c3c18e468f884e212c42b46678366083a213c4271081198e6768be5024232a2321caa114b516766cd89f08a530e8c43444d79c46284a25dc4bb09ae2234072888a89af0384071892e897720643fb80e7102512be62a893c89570cfc1a744a9901223c407288a6884f20dc41c43a398c220d44574367861a3bc219ec9d914220c2c521431d861a26e218bc0bd01410b5e00b84f30b82150c1bb82a11b7d08be0fc820c843301bc03686948363140438641ab9b3637446cc416196ae05820bfc1db1c4d005e360801709a61ebc22186f682e7320c5a940ef8026002c078405180d201b42d685af04a1009e14c853a802f005c10c86e0802f05cc0778097002a07ec5ba8317002e1d8c3bb87850976280200bc0ef16ea05cc00b805102fe1e74013879482ff025c077832102e600540fd801700a20244105820d03a61b041524027812e0c5c00a81fb01320244037806d00d6082c10684a903a612bc15285c10b36162c3df82d708c214bc61a80271a4e109c117870e82e703bc00b8ba100a2026404b806f00d60cf41d1858902fe166c0fc831d0b5a16bc2e185c101be1aa40d58eff0a56380421981d303fa15941f581730ef61fbc3cb871503621faa0b9c1730ec61da43c2876f0efe1c242258d4682e7025c18e84a906ce084c0b944a989522d643a144a989760c2c3af436780da0d9c69d44258aba159c25a433d802e0144077842500d201b4362830503a60cf2212c781056607e456684b91c520834105871b0a0e11ec245827d03861fb411982131c72188a19ec50504a10bce7188d3081df005c07786e08353046464b40ef867a0bcc1d1809700d60c7407787630f3e1d0c1888cce81df0cf41d180df05e601440488013001610942c4859b0952170c0d480ef168a177c35d44258746025c19e831d05e6014404c800b00da005403581fb041a082c13e81c3084a12ac14c81e51dca14bc01384af09761c743c244bb861a0c3c3a044af99aa12c466444ab867a014404b801503f6083413e820b0386109417984c90efe1fcc5d4873a884b1cdc25587e8867b0bcc1d18ba10132025c037806d00d6163467f8d1100be3bd42d685c30d5a06ac2768433067a109426487770fd21f941868b60884b01ac3e3877f0fe61f5c224830d19b50cf6035879f0f361e543c8878d0a1a112467242f38746014404b82f306360cf4212858d1a223bd43cd84c90f2910963cf8763012e0c6c04c80df0e8612a4188858b05ae11843c58c530f190cf604b82f307460c6c0288099084a0cf4391830d095e037c254858b05ae11843968c530e6112be04b83a3063616346888ef50e76132439b433d884a0bcc0288219012e0e8c18d809900de01b400a80df095216242c587bf05ae07ec2978461041a082c13e81c30956009c61a833d0d1e349c213874889571ddc3aa830d0d1d12a604880130016167c20981a7176110de2d7859a884b0e8c04b831b084a16346888ef50fe613243f444258f0a1d7c18583671a9510061558e4485e70e8c04881a105e50e8e04b8ba7063e3bda179c6bd0016004c077806900d60bcc1b383a285e7002c00980ef0d76100417986d28803004c5d3810b17350bce036805f19260bcc64b43d3831232246248163197905fe2c48de502fd09c62808b32802f09c410c8016845f1db410987c482e71c4421c870e804f0f4c25684ab1a2d005e00b802702e610947728099012e1fb43f3871b045e1e04109852f0f021e7404b806d0fea0c6c288830d1a7908be00b802702e61c6c77287ed00da1e041098bf1002e009c0b9871b1dca1fb43c08213084a1f9c04c809700d201b420081ff085214a43f885091a6631741178d08885313ec3214401802e009c0b9871b1dca1fb43c08213084a026404b84010a5e0b7a200c4250fce005c77287ed0132025c03685290fe214241e9c3d31a7d009e2128271002e3b9404c809700da009c5d3829f052a1fb43f387810a521fc438d82130a122fec69f820107a712c468c4027804e005c1388401084a10a414c871b0fce3b943f6806d03fa))) (q (ReplayFast.packedGroup 6 0x15144198529137224322a2c0e301c215144ca418790d2061c48680e5137223e2194c11907fa11ac20783ed060a20ac126814b08c6107c1e6832910d221dc0c3c8af11321b243638de3061a1f4c44586a31b460ea40c3818f0cbe023c12d8dea90ef0c141fe882b029611ac1f6840f02320934194845510ee234c6f7857b138a230243bcc7113720aa44588593170521a640887f913721ff2194c82b02960ca4419844310d226e4422483388862092194c3290a8a1bae22189948a8b0624445844312dd0ca60c485af08aa0efc2d984430652222c63f8a15135d0ca60c1837b142237bc19481e90dd6151413e86391526195426c85070a6a14ec54b411994020ff4235840f060a20ac126845506060efc5518a15023118863108ed701c603844c9411981e60c645508c9702321886433880f01ce20ca08ccc97049a32b443b811902b218845ff446b87c60ff65008303060a228c4f983fd08821d1c21f88c508d623521fec441115a28b41fe889c91470c1452d88a314122322451c8a30b260c0c500858f13e628e4221891111b6242c45b84c71362243c47083cb03d128e64518a010b1e156453c8a731da2130c53848a3914627ca476c0e10a51228e525830313be0c144518a5b11460c144fc84411139228e4518441087e11ac46248a3877e228c21884451de22ecc18682ab157e1f4c35786b70c6a197c15f83270796057c47648a382962a742228a4b13e60c0c18288a30882110c5608ab914712b06182898895732afc77848a39572228c46488db157f2ecc32382f69573277c21f889d08d63bc2551c92d08862a6254ec3bf049a0faa52dc9f91311292e5008746945b22b451688ae94930c2c17c4a2d88822264232889a94530c3418588c09403162c21b49f9888634524facd6d11390d9e1b389de93e727cc6ae88f893e7110c6b1499f888621822dfcce30b7d229e4cf8441114d277e77584431a69276e1c48396938b0efc07b824d142926e665d82f686d30ea41b4488b9116378a4d8c58106220a142cb84450d3a03dc30f8e9a9357039c426490d921a231407287fc921b039c070884487c711541f148e1861e16042d785b30c6618d46cf86590b760c94283827d0a7521e65058e9f119521de64b8ce7022e32b242ac5751d19062e0c58a49121a062443b485390f221540c6880c87c70efc07b824d07c520de7538bb29017057c34c47d3861a0a1235ec15910551a561ee824d01ed17d6221891c8a9f1a5435e42f7861a3a720bcc2f905ee05e42fa854e81ab035408946618ace15742b18569037a06ec33084b68e1b15ec2ba89de8ccf27742c389f8881321ec56c4193832610221c2c3851ddd198e02587d2810f387c04345f98b1e38d20a9c15f02a50e7627a839c885b0aec4d543ef8b4a2e221bac83707dd0dbe2818cd686d317e473e43658cce08320bcc1791d990d762168dc283df156c0f7435786d21c341b2835d06ae30721b4c66306ea0dbc1b48c2286eb36341ba8c1a8cc7198c6c7418b9016062c0c988e09017202c42944098d3236cc204498f8c820b6a4c6c56f16e11b9615686e48b7b15fc1868deb172a16f24c3c3af0a5525462c78ca6927b3a6402a8d98915309e4106488d9152110c4c7488b9b661a62331c6631b2921762818303052a330a14dc3030b920a6a42bcad9029a24b2425c84b16121444586484b8a161434583484396162c442848b0e815b02b4219484187123b4c1e380f1007a00d45c0483989de13a413a852c8627172c189483787ea397a0abc1570a850fc61f88e3f10ba0fdc52e4835807a0d3a416c3e70196397240cc27703f51666166855d0b3118f631e82da90271104446419983321fba391c4f50e451fde3a48565129d11961868de3050a1a8c2328812881310246f1446b861a15d43fb85bd050a1adc23588138cbe1a623fbc44508ca03dc0a58ea08db71b6c6f147f3861a2caa3f7c29d06751fae54a843f15d91fa607080e511a9009e2e080268fcf0e24769438f8b8a0c0419b422b87560e3a038c07104561ee23f2c00f003203c23f1c09303411f7e00c801d0d0e0d3a3ebc03d0ce112a625487d701c6039c41647d790c203844c6413382660b9a3e9c0bb16591f360f88df28f97034465047198e320b9a3e4c1f5062a292a3e3c45907d11f1626d8b6b05ed1e562e387948f7f21f40d28cec8f7b15a41f3426984de09a459447b590f62bc23d7caf5092e13442658af2892f2bd424b8afe8f3f13dc5db4497892e2bd472a479b803a087411182750a4d1e5e27e89da8f2b168c516479399f2376464546a78b9213fc66f451b8a361a9a3c8c30105a5160e1808eb70076379a2bbc2b301da0b42194c18901c20ca22b9c2b30f850af615e85750aee2b3c2bd89e50a8f07e425c42f3856637ca15ec5790aee15ec2ba85470ae61f2c55189e5159e1f343c8899b0b06145c56987931c4e18a40e1803f03f21cec0e78e3512a2007c7118109057a0bac319830905e6286a3c9c57509a22b222c1c57515ae15dc567857b13ca07e42ba8577159e15cc266858315911e462ba8577159e15ec4f282b30f222b5c2668ebb15911e462ba87cd0aee2b3c2bd89e50af22a8c3e585730a3e147415981f905da38d408488631c9e3a223c6c5050ec51e2e18281d30a991e1618082b31d6e2d0c19a438f867e0e3a3bfc77f01c6) (q (ReplayFast.packedGroup 6 0x12c0178ed4830f0efc1f241738efe2034073883082cf0f1c078415f9096210a0aac5c70a860e5c05c811e829b19cc61d41258aba159c25b411f872e30e41c940c7999a031a08cc1d70945031e49480c701d3133c48d40c79252132439d8922817f0e2438e40bb89260702046c63d064d013e14c85af144d0086010811914cd008608c83cd060a118c01083ed009e0b8405f80bb0616023408f8167029a055430f82f902be031c1e588ea818f0c2c1f681550c3e0be4063863519f200a415683cb01d2108c0b940e987da16bc0c2812508ea03a422285ef044217c474b414d823e05341e588f8829b0f340b3830b07c60bc431f8659029a384c19285d103ce09f40bcc1c3040d059e0b386eb115d059e18583ed08c6055430f82f902be0f2c44e415f855a15ec5c8814d02be1dec717817306d22d4208fc5af07da0f34131811f1532039c496411f8c42045408f8ea102e60ca42118904823f0c2c1568463030a11d42228b531732088435780af02ea3a5c30f85d505f218241948194811b02fc02780bb06160ab4010816705c204641e68305011a098c15f86330c6a367c31b8e310cb2366417c84bf10ae1604200886d16a626d46f583a904c2047c73b408d817e013c05d81190b5e00841f682e1079a0c14113808d030e05e40c281cb16a2111407c83e882f30fb423c41558b5e1964357832707fa2eca064c299144d02362bd830b055a2d8c15f86330c6a18dc71886591c260be4193832504ae2e44064811f015e03fc0bc85f7098e023205fc04f060a059c08c802105c202fc0aa8471088a0e8c26b8837117e10f44f144d7874614a407384d713ae057c55f44718b5e0fb423a818508e20e8c26b8529879622d226bc0e7139a0534750447188020e8a1f1c2ad0c6a187c15f82f9029a0bc21d1c967087a225a1cfc5af1d850ca60a68a6d01ce26620b3c30302ce00841f681070b261ef405142f194de039c4cd41cb861a100419386571b3e37c41314167804204640b381cb0d8e204447c8403125907be1d1852911f203844ca41cb860a0464010804f0176059c0e5862103de11141868df10d6e197c34c812502d61ba20f7c02107da0f8a0e5c0bb009e0c1408c802102ce0fb42d781cb088a11c20e5c1ef04c6072c15ec82508861fe20e5c40303962272131c999087a22b20f7c83703de09664338443101d07be41b840103123b6a0f5c43b1209072e1868189087a26647518df0830f1bdc45741678b5e00841f68b4e81bb042406e40a38f863b646f9409b8a46098a027c3030232013c46c8443146d013e181843d030d00861818021081e028c0b381070b26013c04d83e7063615a41784167804216bc207847108f2116405181070b26059c1f3871504ee07ba0b3c19b0e59012604b8e23009102ee08c8a068147008408c830506060b8405140b792c222c407389ae814716bc18c840f08f20614238844502b6028c05d88c3135a25b45018a05055215ec05b8284817702ec05fc9b3087a22c205dc17312f628cc46982a90c3615ec05f8dec8147061420780a301760c2c30d8cd91d4a215a05dc0a3081e02ec0aac9e5087a230205fc0e7067902ee3e9830d117e278c0a68cd88147028c4e489c71166258c2ba8285055602de6f680e71cdd028e2078cd31aa20114188814d148901de0228154809b072c0ea801e808b28a402288e68093164c71084d6808b0c44459402182ce0ca415e8119060a16bc07987ff08b2011402680b7194611e4024815b190a013418185b10b5616cc11387e303d637041e8831b194a028c05f8bd116e630bc1cf8c95004205ec12c8076816f056c18280f3060602dc3f183d1100a0c6c5b940b78b5e11e2022c2bd060616bc022868b034211e2022c11902b60c14079816706520af418185b10b5616bc2d9822708f207ac05180bb016e02fc5b98045100b1ddc186880501c226aa402c43d12fd1dde3bb890d104501166428c79192a32945e88c2f02f6011412c802100ee0e7c65147ff857a0f8a3bbc0e101c625ba0b3c77706520af408c83050606056c3ff8167100a10f4439480583120384522814d01e632120b3c7ff057a059c08c815b0eee0ca41828cc5029a21cc07080f319211ffe08c87ff0651059e19481190b6616ac2d88305057a1ddc0f580b702cd1ffe21e8a1a82cf056c07988ed185e059c64247778652046418286f7887a266a194c119060a11ac08c8303060a1bdc37483290eee0b8476d46f78dee241a3f4c4d112391bde21d88f887fb061456142bd82320c1420683fd057a1bdc2358edb0dd21dde50385750b2e1a7431a81e913721f4c211877a8def0af41fe840d060a046437b882903121ddc3f4843b12e11fa60c4843d111626623bbc993111625ba37bc6f7031203842008a068def1bdc31080e7121a26e40a6885a8def110c4338ea910890af608c82bd0d8f110c21e8a6e8a8b10f453642bd82320c1415e846b914210ec44e42bd860a103408c88f90876241440288c7057a1ddc6f743fd881a046418186f706060c14235832991b2061e21d88d482330c141818a0107fa115408c818707c60fb419488e711ca230c44d87ff05561fa4638432987da0ca4235c443109a25f44fd885514810f8e2d784708653110c521418787fa103c1f1411987fa11ac20783ed1056052c231841f079a0c1408c8329030e) (ReplayFast.packedGroup 6 0x58429e8507171a1efc67685db1356213c23842e583ca13ec6eb8de9034e032c06984a50bc2210c17282eb0376048c0168201049212ba148c1e5014626cc21481a50522076c07982eb0bbe2cc40ff809310dd0bae265899f1011069e00b81a68523079427d849f1a5e1294051884303ea10a418d41239812327c0918cec8287001c0f284fb002e375c6f481430212069e00f862d06962eb20a1cde909f6375c2b7801706ed001e051800681eb164c17580490635028e2ca81e509f6005c0518415093a0d2c1a68dd7003e040c21480f5028a050c02d81a681eb079427d89c5093a0d341a580171bae007c081880f10520be407a829100b6080c0ff82e70a7a1a842188a66852316540f2849d069a13ec00b834b0146105421489c503ae375c00f810313660a440a38613137214f41cb83ad0a5e26ac53349c583ca12741a6834b002e13ec6eb801f020616540518415093e10a42ac8d2f1192271402d82011392069c0a149c9802e14f43508a5714cd2716107814713730a840d3449d8b2a028c0f284fb082a005c647849d0ab22dec6dd862d1192040c0ff8147028a184c1cd40a383ca041c27d856f002e028c5e28bad069a375c1bb40a383ca10a400b89b906960d3440780a29373041c2c989b303ca13ec2ca8c8f093a0e742b285671be60bac0fe8a170a7a0ebc73c49b39aae07924cdc8d3131525fe6808e6691d7378c351865f0d3a187c18686db1a0637aa2dccdc91475079626581e512fe13444d9899b11d62bdc53e83ff1bc61a6c6cf85750b8e14e45ae850704fa16e47018c9a9367132c52749b18b8e14e427e8cc702a926b66808e0e93570da434b838908be047a4cdc4cb13360794460499d888223c24cdc4c303ca266c485844314e5266e26181e5088210fc478499994d210f44774971853e25c24bfcd7711d523064608ada8397072c55e497b8b921dbc29d41bf837e13b24b8c5c9073e0cd2457c51d0969043608682ec8c2b025422e448f8b66316a086c2b3021a032c167427b89fa05520f2c59111d6005c0fc86150bf209ec14f88af0d4e081c1178031091e07921f1c0170b8e0f8a29cc5c709fa14e24b6c4d114752146268885092cf171c5ae484989a221224b1c4d113012446268897286670a64199461591d609ec0fc8591053e1a9c758822f0062185448888211c4a079230ac29f045e3ac401881f90b22005c4648efb00b6123418a861501412586268899c923713444c5491989a2269a489c4d11509221626888849223006415c8e7a921f29dc22088f4921b110c4554909887e110c487480d88862032483c921120b110c544490388862482480c2131a6d23ae26888ea91f32b9421f8a8891db110c4c848eb89a6236a473c7090fca04241bb48e188aa2df246dc91908862a0246cc19f053a057246ac4430876240a13dc27b1df5234e22188a491930aec72048c78d562c646f548c3887e2a02460c43f14f9151e29a832484f70c6c13d8546915f0acc39b88af01960bb2216c42d1cf522de0f881cd041515de0ec85769167203c1e248b189a62b7a457c8051d6d22864508a7c91473ba4484844314e122862218914913b1f2c6e943c1878220ca44dc19f0fdd0ca61948d6490ef145c4fe48738b8e13f45b4486d853e2d7233dc3010cf521a60ce815c90cf11540c344758b8e11d22e7c2ad1b361bf40ca888b12ee1a7435183a90c3e197c68d8e871bd609542e7418f82ee0ea4289818f0876023a2fbc4030bed216e1098c468b9f02bc2e74857852a3b1462646f18b961bc212ec311055a15d40ca8d9b19661a7434d86a30dfa05dc30f86370cbe0ea468d82db1bd602bc12e45238a0e02fa290c5210a46028242ac0950341212e40782ec906f082c41b82069087082c1038033106f02f402e4317840e0c5c1054215853a08521f1c4fd191a055c23c437786ee0f8a1d1c37707450da61bb8368878b0ddc1e2404d86ee0132024c3770091055e1bb815683230ddc0c847df86ee1f7a3e5c3770f9512361bb848c90670ddc5a5451b86ee146a418c3771ce909161bb824490570ddc736462d86ee18b210ac377042920a61bb8da6904b0ddc75e482386ee318a408c3771cd5203e1bb8e22900b0ddc727468786ee1a1a3ffc37716590f461bb83d08d430ddc350429386ee0a4a3fcc3771b7d078e1bb81e281430ddc050401f86ee007a3e1c5710f2d1ef60c480e1175d1dee2828cb88e530c0414a81d30e511cb601c8b8a804f13fc013472984c2083c6e3833a8cf313dc1c4874909da122c33c417d86ee05f238ec3771ca51c361bb81cd1c9e12441d143c787121a5c21983c702b11bde2e385388dd7032c08646e98aba166a363c3010ce7172c0ce833686271404189463d89ee0c4a304c289067517de0728dee8be311545c145ef83b617822e8c30b1a0e36622b0c5c7144d14de6918cb48a53171c27f876289af1e7c2b28696894713a427782751d9511c648088fb089a244a211caf915f6133c58643fd845231421f2c353069d0f8e2c983e7178a15842b483c4879715e4386433389fe0cca1e2cd2d1ce10e8e2d2856b06d30f1c1e2801e865335ac29b8d4285f3034461b42f1890a026c41c4119890a046215fc4431529098e2f384ea835306a45ff4261860a1ca203bcc6b15d1011603b804511a5072e5528ae0832b366c6d08c8a8097))))) (q (q (q (ReplayFast.packedGroup 6 0x64c59d89f884a7063c0ca8307000e0c64713862909f60a1428e8252850b14ec0fe84b884a734a44c64195831e172416f851d0bb5064e2218da4831f064c0038595031e108c26884d304a62c045578a8113da1f743ed8287044e0df4529830f032a100c142437d93da0c0c14a843f15be172c39489a50ea61bc44404287831e13442698b010326094c481418f832616540c783ed04bb0f8c555425389a208261fa83ff14bd063e268818f09fe064c00386a7041227444898a5f12da0a64187819507e6141c3088a70841310140c9818f09a21a9c10484ff044e14c400383cb0532165c34d8d9f087e094c0ca8b530a0e14ec2e38add0fa21f3c201425392ce291a104c007053210fc4b389e6831f13440c984a70412094c003859508360a1c2a785cf031e0df41f98285088a097430d818508ea28721bec85107f227fa143c00713a210fc1f189e684a713441048253022a129c2e7894b000e153c1434253800e22e2104c209000e147a104c4d1000e064c2ca820904a6106c18c854f1aa1094e2688209000e094c2e7854f022a129c1be45cf94aa2bf44aa8a230a27084c0d5437d92960a1e22188cb0b9e2372129c84f13e10826268800703260f2c4b8830911a6001c45c82a911ae37b448980e70fd1064e0c98021050e082426884d307fe0df45404209850e064c01085f704a6074c26884d3160213fc104425389a20a1c0c9800709a6094c4f681d31b361a6c31b862e8807144c201462f800e27b42ba84a714420ab41888da305b6141c0f3812506e6097452942538bee0a1c0c9802109fe074c104c2990dda094c01681bb041117de1438193004217dc1be84d109a62c02308c5c70a7517de0c98021050e13442b884a7000e005c26985f713da074c1698a21059a03b4330881104ba17e452981f7063e3b1a2fbc19300420df414344039b361a8c32f8195075232ac72881770ebd0df62b881d30dda1984166428788060a1c4898919110a134400389f10af60aa45a642878806210c2ba84030326001c268828709a61d6a143c5f7050e15d442f898b06fa23ba143c5f7053213fc29886a7050e26040ca85070a76171c6e78960850f378c351865f0d3618dc6cf869d0c6a089c1e6861116a6392c14345f7800e15d44b4883d13a217dc4db4403880617d6489840589a217d2201c86f022a064c11383cd09a2100c2028de30d3a1a6c35186351b3e18dc32f873309a618bc529473389a2064c2028de30d46197c34d86371b3e1a7431a8115044e0f34298874f0c5f2d4c143c195075232ac7288177015e096c143862f0baa1dc439a87331c151dc66ea8e7d13691d3e0c984d10806101451d89630c23378c34e86351d3e2372202c00713a2134c4f680070f29100e01082950d4e1bc445884d31185064e0038611080a064c4898885080613442698b0112aa2bf44f88a230426202428fc51f0cf5064e2028843080a18441e684d1094e001c481818f0cf60a7c18f809303ee395a0c7c903000e153c0c9894b1282246c4888463031e1d5430f8872831f27fc42487730ee20654655818f0509064e4e1883d0ea21d3c4e889eb136e1f4c0c9888b031e368a481c0070b2a134c21189ed12a628846cd8dd10ea9101600384d109a610144f88afd150a25545118b0107fe084c28f8971101306ac52a440589a61344481840507da0ffc4044903800e184426984d1094e240c46d851f86320c7c28f8db89207001c26984d11206153c4858a5313da0974510490b920624e44854941928a09744a049399272252e2688a0b04ba25b249cc4d11222103c6a8491b94a2097450f49119a3e09746e78a1c9217001c26889d10f2b10fc3ca89e69207134c268867b0d8e2a0421f8ade913b123444e4611800e1844489891907fe240c44280e509a22f2c4f8490389a2134c580843f0f2a2b82421c4d11165184643786111086001c18c484389a2210c469c8d31235210e268830911ae32ec42148d7800e0a7c45c8b3b1bc6070c34d8e19040d22e64e88875888622e2308c61109a221d4459c40b07fe217a43ac4d110e91d6e4d289ed15021d6c4404875800e378c34e861f10ea22344b489310eaa244243ac00710ea0aa42ba88071bd921d66f1869d0c6a20f44e880e5197d1846308886f87da134426983ff080a202654083e314e118461e684d1022a129c0038de30d3a1a6c31a861f0c6e210c4b8854f1b460a14427861110122442308cb3b1c260aa465f8b8f12ee18440c08dc51cf9213e4db89c312d223ac49c484389a613440038595084627b44a987551441202612e89808eb70aa43ad4795881e0f8a252c487094918b6027836e8bb7005c0c88a26895f132c4a544a586962cba24ece6701e111c64fc89f4875b134c26589a8800f134c0034377887e110c485434181ca100c25e4331888623f2003c00713660cc42658a888663132c003890285f3140c5c342eb8b2615bc00b85a3090a13d42f0839d02863b446eb82e510620d0425142e583ba073c00f4291862a0b9a0f2c34b116506361988476800f079400385c7019207940038d570b8e15bc5ae89b1053e17843ca81db060d05862418cdc828715bc2d184851c1d048e46b8189031a21d2051c3ff1c39001e4d9814303ca13ec6eb8de9034e028c0038429034a37f400b829101a6032c17281d705d6048c0168b310406) (ReplayFast.packedGroup 6 0x2a41be813b8b920c041018661066a379c73f853c815301cc05485c906023b7471281990276068c06ac04f0e8d02a62e48301059e15746f280d5033a105405440d58602035419b437d85a604e433b40a99bce0df2039c073071e02a41d983010b8a1b3c71e855d024e2cc416643cb860217ac367813d0aba0b3a1c7c07301520ecc21185cb00e602a418085a10d9e28945d385ff0ab6157416682cf03b207340788313019a0f2c719838e879711b421883ca815301cc21180a90897013c317442380e623ca1e5c3cb0c521a1a1e5cad1151d0ece027842286fb3a440a240118036004407843218f820b4a039c04f064201ca198c2b30d3508ee39b82b30b2204bc176421f8476087a086c2b30b2204320e8c831067e07441a740d5859e03540a04313841a206419a424b810e0cd20d8c4c9099e23020cbc197099e2ac4563844d1605065e55b8ad5089a2c42093c5cb1135045630987ef00fd03a608a812680e701cc074819707da16841ba41978362065c20d846506020f2c12582b30b2207e4086424b86fa32d42678ab1110603ec4f741b1832e106c2328a95111224a40718c9f0fca092c4ae8a2f044624020cbc1b1174e0df41808a250bfe1b3c2ae82cd059e0764078801b106a065c19883b30626133c2648aac862703ec18943b3995e0d646584331899e17f20cbc197099e390a189c4cf10e9065e2928197151a32da0d8cba703620cc45d381b106fa203418988bd01f6289449585250fb22482189cba7088606c65308a9710ca0df44ea80fb144a065e2928c69196d03a63a384170bd501ce039819701520c4c0d883b3088603a21d9c4cf15050c4e0af852517560c4c3d74241842625320f5c241088607aa120c54511ed065e0548149857e24a2054c3010de2172c61e84130b32080c0a440738e8e17ac2e28cff144a1494039852501520fb40cb82410766359a120c5091249065e47e8241089624aa054ca250151049e5548aef089a049a08aca9f0eda049a054c525088201ce63585c5022a0c04367855d06e60b3c09d813d02620cec6778c0b196e00dc054817518da01cc0cb46a7813e0c7a120c8bd11fa248446788f5055a0ee4120439580de0e5234dc2cd059e00ec6d74687950e130453f446582be1192333ceb704063afa330c1390dad108e5868301084613241e58b068c7b00f441a801b01e118be493844315210eb61d682d28c53110c48b84c1123d11ae23584431b99186e46a89988bfb132443f45f7870a203a246cb21091a20aa2edc2f7101607a22e8c1c3046d173e1888c3a8b2b110c447457988822972294c8e906a223c228fc6c10a2514762e380c88a2720a40ed8567180112e62d28528895f05ac6ea44a1883a397223ac97f01e105ce0b9877f10c911962928d6a81f3157407c426b84d607ea229c16b186111262d2867487f315e43334015802a0fe2202c4a50d0d0b8e2d1863c81ab0b8c06a44038afe1d721fdc2b30e110f662c383d880e309f403843f9801e1f7a1f9ce170bf90f8e01a839a8797120c0ed84a113c20eb601e87c086fb3b0408782b712ad0a5e282807b052d0a2e0fb828b040d0dde1ff840b10c90dbe159859103f20bb42b8810908a620121b1ce4915d508ae11583ea863b0e14533401990220062125c50504950bf615682fc8033209400c871c84970c042b881d3052a2b34330824a829306740a4428783b203b43c8428591da22aa0eec37703b9097618182950de1094e484890e839f0aa44dd41b39536072a0d3c31d0d95064e183898c82531da42248aa682470a7c107820d036609e413b897a81b707b406d82ce81f315a415b8e5c8147064c143404f89a6013c26580f91242134c2658904809f013c07c80a3000e1bb40e982991d5d028e26584d1009e03e42ca801709fa028c53385a50252277c4608de91bae069c15b8829083a06940918362814703e44d8404f81f2134c2658907014603e400381cf009e0a640eb8eaf06dd07764ce8a728147028c07c84d3099607741f683ff07c62a220eec1dd0996028c07c8007111a0eb4499897512d6171c289886d1305077626584d301f2241c07c81dd0996134412e8a7d0852094a12ecbcb04ba039c214891483bb132c00381dc814703e426580a3099603e445380f9039e132c269800703ba23e4214825304bb15ec5e58b3b0b2e039c34e86a31126233446f861f0cbe1742129c0f9150e28f42578513141907764e984431175073e26584d1114106565e08b7e831f2ef45df8c06830f2b242238ab2820b15d42dd40f9831e06c407c818709a6264400389d5031e23d41a981c3039e07742208a7709062cec1f683f5081610f4530886514d6163c0c18867165e04144114187830e063c0ed8194830f001c0c780f909a624341ff818703860d4a0cac353031d061e59d817f888622f207cc18f0e76063c71381db02fe0fb42ca825d02fe0fb40c78e27032a070c00383e30b1e0fb42ca89e91d020fec43889a116da111407c818714cd05fe0c78e2703b6063c713819502fe070c00382850796165c34e86350c3e094a143c9cf088222d2129c253162a223449789650eaa25ba142c195031e389c0bf81c30c52120c003858f115e15bc18c83071a521e5c1298995131225f4232896e84a72cec4df89af126e23ac4ec417f831e05fc1ff818f04a6171c71381c3000e)) (q (ReplayFast.packedGroup 6 0x1efa0c5c03b0632013c0d28571076a047421387470aa617fc2f9852505ea07640788d011cce162c1f88cf11b1221f40c5850b10a50bd616685690aba0adc72e83f105ea036c3a640cd819e10742ff88a3099e094a04ec319034e02746a9404b819a012c13040cf882e10742c58de4819b033c0ec8277059e03c406880cd09dd09de408879b04ed0c4e682851718b10c060d38d4b06be353a0d3c1a7098a153a134c42705e9033e01d81a505a60b3406785690aba0c643e083ad005e09a46f2841d080e0c04760811d084e35cc60a835b1af50c066f284a084d30b4c3e0802f00760c640d282691d82105c1f8811d084e210417ac45b10d6361a134c2d30f8200bc01d82cd0ace15742b480cf04d20254085884108ba0faa171c2a51dbd09a6134809f05c509a60508269041d0b8e152820e859336f454142778ace061c408424b870a1d9c00f40e98a1a2b8a04ec09d01d1074610e838e839730fc22186d28277106422d813a8373093c1e241a98922048c0dc852c830f0e1c299413b810e35a2094c92308862a2a04ec09d0252130454d8186825304a456784471569027604e84c1039502760948ae6810f21ec3da8409088e2aea025c84114cd00ee04e80870076012c180812701521bc4207819d04060804147866705a625645ba87c7062d02a6598805d005e0b4a04ec5630b4e00ec1808373059e080c6e38ba2810f00ec0258301013a021c75b87370b06080c0ff8dc701520bcc02e8eb301220dbc3d74087810e0276712803b0602371c0d1813b05a5021e04e803b00960c042b88b751bfe27840f1855d0ace021c017849c813b027401d830103a60a541308dc7067605742d68ee30d4e0a5c3ff409d8076027410180310d8a012c18081d1059e15a42ae88110352092c35382c904ee0faa164c13707c209de1c2845c849705746db8db507cd06a601d820300620c040d181a883a3012c16481d10b1e1eba0e8c03b013a00c4362804b039a1f2c043803b013a00c41018dc703530574702805c813b00ec18082d31b8e0274103827702b902761b9803b06020b4c017855d0ad2012c05e805d010f04f409783e680e706a4656403b860200ec2b182cd03a60c0401d8563059a076c18081d10b9600ec2b182cd059e01cc125809d0076012c0e882e1010e168c2af8557051e31f425a87ae807700ec75a803b0096164c15981d105ea0c4c17683010de215c40fc83fb05c626b2189c3010de20cc217ac04b0076164c0e885cb05ea0cb43c242f58076074402582f5081e3afa17ac59305663adc180869b03fa0bb201dc30103a21f0c17a81d303a2172c0258301063a1bc419d850900760b3c2b4855d0e1d00ee0e8831d0d8a0bd401d83010de2172c19d8509009607343e583130b1e1c3a18ec6c5063a012c0e88301059e0bd415b880505c2076c0fe831f8bf21eba18ec2f51c6607440ed803b0d8e03c400d834f03290bd60e8804b05ea0dcc2ae856906020b4c2e5812d06750bd617a828f0a890bd618082d306e607442ae85690b96012c19b812d825a1c3a0e8c0fd03a1045610988d0816716a4694839a810f0c042b182cf059a00ec2d381d3022a0a7c043867a813b02742f180b3010d074602581d10593162c367420d8d520f020e8c20d03a2012c2c982b30b061cdc75b83010ae23acc0e68671059226b41fd82f3020e07f417a806907290bd62c98671078a1f2c1a3874307ce36c419d42c98096164c15983011d6615c42c186710e6e13dc2da84f70e862ccc1e58608850f13dc599817c841b074475b804b06020dbc0fc801305e60fea0e8c1d10b9213f4756804b0602389414f867b050e0b3c2b4855d056e128410685fc850f13f41f4862b0a7d0836353845c83a32dd40e8820d1bfe1eba106c04b056e15742b484a1050e0c0418e801883a3074414f867b041a09de13b831e83a3012c180862903a607340ec82c9059e159c15b88110f360bd421281fd032a07441d98e7f163e1dbc08f42c98b1e15c416487cb106603ac20e882c8c53012c2c7830105a60dcc2b48567056e0ad431784a101da18a4334828f052a2c740ca84250766261a334c20502ba07dc18f4661876a0faa314c62907d518be6d8812d07cd18a609883e08c130acc2b8841d11cd17f61f482cf0ad215745bb43e9825a36c41f44509825a3a3c085436d8bfa14241ad836d1af117f66b88c0d06c235ba1e0c5a30916315c1e0801e8b8b115423b41a39042068a2a2ceb7063d142660783551825026e44484cf110501ce01b86688097063c180809b05a615c41b9856700e6168c2ae8eb716ea0ad402583870a12026c2b883730ace01cc2d1855d0ad214f627b84a28a130c0404d82d3031e15c41b98567005e01cc2d1855d093a0adc2b4825d02b213be4a78a668137063c03983010062080c0ed81cd03a6177404d8821089a182204dc18f013601ca1e5c06f070e006204dc13b03b60f2c04d87ae84770d3c19f839681370c040e981cd03fe00c411d8b750032122c27b8387013511361a7833f084713dc293849106fa13ba04dc533013608721d9c8230a650dc65558370871f1cc4275437d84ea0872091c4eb09da01bc0be40a98602171419d4073860201cc05481231c4a068e6e382d2833300f424e40a9815201cc1808123104219da091cbc3015201cc20d8a25174e048a054c0730602) (q (ReplayFast.packedGroup 6 0x17fc00585af106a00442098dac8137036c00f4041802600ec18c809b01a21784009800b060a010416880f91069026e009803b0632026c027852502be190c6ba8d7f06aa361204dc01302721eba020c00b060a16cc01d8567056a07440498e830152098c10340138026013c00c80770082076c0ec809b013a0d3a020c03b003201dc0058013009e190c18c85af0b662f2404d804101d220d404ec38503d5010619f8835069e0b4400680330ad21574035804102b2042c089814508da027421881968217103c35e8eaa80d7042c20d837500d5042e35e810b045503a61688569056e3bb40f5409b80160c1404d85dd03c5026e00c80770076004c027864306320db2009c00b060a122c2f7801303b2036c1a7802f805e00ec02280e8805f00ec18c804506b2352a009c5ef0076002c00c8077091616cc35483050b5616bc2b8809b05a215a42ae82b5056e128c13b838307122c9c00980590082066c0174041829e11da009c045024601040fb80e90066083c6d480130216177a074c3191a910106022848b08c60c640208391006608147418da9021601563ab80e88083011424586a909aa129c18c80411a4a177402a821d04ea3ae2091c48b0d520d246ed8040813717bc005848b0b660c1406d88351bb6072c1074055832a015469c4019801616bc00c81db01361eac0d88252813703540058019058a07640ed83050b5600ec2b8809b023b19c41a7855901b5026e022831900d100765c08a668033002c00e809b0076006204dc04f0b5e1eac3a3401d80160c142d9801d05a215c42ae85690ace16ac12084a280830e0c0208079005f0284741820e803b00ec0d4801d0033011418c85250031007604d81a9001616cc599803b060a00bc07580ed02fa00742ee81e301b6007c6eb8834803b002c0d4803b0b660c1404d802f01da03ac0918b3302fa0814741811303a2072c6d58147003a20d42ff8414805f0694760841707e200443f28841041a0474017805d1bb6024c41a848503a1083618c8268813706a400582c7060a16ac2d785b3007615c410685ff0b1635643eb80110fca026c24a83e30939026e2d98ddb0fca2104130809b0cc109862d98b330f9600d40f1420d81aa178410642418712299a091c5e7024508360d487ae824716cc143812304f20e3a0d4c03b001616bc3d581a906322aac20a80451aa1078e2d9839a835300ec00585af0f5616cc1638319060a16ac02280d50b1e15c45e487d7035206cc076820d03e6074e0e58ddb0409072e2e6839a8367101c6a841a98b1e2f243eb841d027a0db2066c17d019a01b409141959a72344c1168c6e815302a470d820681d32ffc6738cad1d92319203bc5c30f5500666aa8019087e01dc63580e906c5061e5488241141d006600c8c6918e504e60ed872281f3124406dc79b030d0336292817d09ce138c04b81a8815309bc15240518b0216ec4c786b080332a5c5468a928017002c05481d3019a006402880da813b305c6be83611b050146209809c8033002c06681950016033405481d301f22b342b1878d00a200642b887970a0a0ad42b382610796149c0d98839017a0ebc09e813908e506ce00580a903a62b342b1878d019a014400c8527052e1482043c4151556116c0438d868347145c37b40a9801603e405480cd16260652022c045088604820cac04f031502a606683cb0e0202a400c81cd0845062e0f583850dc20062090c33d1cde0c3418789ae81f3002c06680db94ce0e143b38018819b076459e40bd841e09ac10540a98b460b4c16680ed0ad215742b380a8816713dc299837d09d102a62b883cb0a79026e22e8615013e0b8a025c1b3159210e4570400b8076012c00580a9005a068c02b8b25016611cc19081cd03a6076c04d844d069e0e1473084788137168404d40b3801602a401d8057064207fc0ed8095164a00b4059804b017a170c3d58300817b106c2b8879701360c7c1a7409b80d20e6c32184f7009d01a66a7836b1a91004e05e809a801700ec18c80cd0016004c04881a101e201a2066c0cd0096036c167855d1646036c16780cd00760c640c58121084e03e41ba8d5083170adc08540db81b6076c1d68c8e81b7004441a8357019b036c06640ef8b861e3206dc26103a60eb456685630f1a1f0401a8288819b00ec02580cd08da036c1678569056e05642188509063203bc096c073039503be0228443067a39bc21e8cc081b7033406d803b0fc6012c23787ab10aa0c6430980b30ae21e5c6d4836481b70334025841b01b6076c0f182cd0aba04b206dc04b019a11bc01d83190ae2037c02786430c7a0db2066c04b019a0b4c16781cd03b20adc00f80db05c2043c2ef83850395036e06682cf056e012c20d810b059e15742b485df039611541f540cd81b617fc06640df8b4619d206dc03b063203340ed87c1075a36ec716872301a31494027864302be3552066c63d032902f626984d1110102762e1859880d7360460a83611af5012e01d81a50096024402f80a901de01a606f806900d6177c21387570d75012e02580cd013a0b3c2ae803b0b3e013c17a409d80760c6402781a5031602a40178959017a1f0407880db03b607fc068809d0c9e101c1918537138d02760278b1f062e17cc2cf858b0e9a117c04e4317880e0ca43f5418b8076013c0c5864f05eb101c18c8d511542) (ReplayFast.packedGroup 6 0xd62c684371bcd006e005814f002715c4005878b0566006c27e8013006a010401e81cd03b2011404d800b05660b3c0ec859309fa00ec2b884750d3604b42d38a131bf20242022c4fd0b56021a01ec00b0b2615c44af854d01d216ac0fa80a90079010600582b30076076c6008de901a2121c0248040806b002c009801b0f16026c07a80348027006c005878b00d2004c4d887468027006c005878b00d215c42d18045002607340ec82cb0f2e2aac02a80eb002e017202ac8410275004e022801b0076002c15980690ae2004c07580ed00aa07aa009c04500d2004a022c01b00161e2c089401b80160acc0348571003601ac02281cd03b6033c0f54045808a002c0358593003615c42a680e90b6616ac0fa80a9016600f601e8474816701ac022800b0b2603a40fa8069056600ec0f587890636284c06584048153042c005406b80d2006c02280a903b6076416581eb031604a4164806b154502a6022801b0a4a002c159878b00d200ec2a685b3015205541c280b301d603b4066801f0446017c38d87f50f021e743f883790fd902ce1648aa3025201ac01ec03d07c501ae03581588153002c022806900361e2c159803b02aa0e1405480eb01da02cc370801e816707c424480bd03820814708812e81530dd420d846480d703c40b38a571da611141bd8129088635844934045801601a44af81db092d00460088041815203c200dc4f700161e2c15980690ae20104022801301d603b400d824f0246036c40284f70b4604740e94045808213dc2d1800b05661e2c034857103b604e42428ee5069601ac2ad87e703d50106005878b12be07340aa8041071202cc2b2855914f60112043c9ad010e16cc1e2801f00ba0d1c1a1839282b3130454a415580d207aa00cc5ad0e860e6400c414f8b1a170c2cd41458b5e2e1418d8695142504be4ac82e6825b002c15980e905da0b2c34d412383e207d40e84049820e0124085406b807a15ac24e8e6700ba07c46f9806b03820f2411e89da821f1784027410b80760c6c2b940f583b2073407a810b01e103d608781fd01e9044e2798de7073e1a0c04382a10a35043e0ec81cd0b460acc01d85710b2606e417682e90922042402f8804821715c415985a30372124401d80a881eb0e7c6f3409b807615cc70682f2812307f429d4035856615344af85710d061f942c985a3012201bc27283c5033200d456240918b5e13cc1cb85cd16b9021e0378091023d01760be809a80ab01740be80870ab63b4c1c6838b003e07c40e0821b06360b9c4ac805480bb017410c40e985660ba401d895f1bee01aa067c385092a0fba066c1f1040e02f67428df70e820702054c00d021203d204ec3891dd9021e1d181f10ca60702035c2ed12b20812020c2b30ae221041c482d1039a02cc2b28559129e1a5c12680411a5d01a6003800a80bb159453d4045871207340598577056615c43868369020634bc34b804187e619e201cca491b3200ce108814b0fed00be22189d6803b111400ac50709ad004e42081ea801f2254221894c8017003c009851f001e002c18285b3002a177402c805b073612ac08f4015801600ec18c8013002a0c1402285b3003a033c1b6401d8016004c00a83050b5e16cc6cb820b0a721dd40aa40158016004c00e8de50aba005416885af0b6600bc1018542805f002c009801d1bca157400a82d103b200ec2d787ab0bfe011418c85b3015200dc11d836c802b00ec00585af003a1eac00780450026193c18c82cb027a02f400a836c803b035401d800b060a004c00e80d1008a003c18c85ab0b6615c4189802f03b20b1408e8068805f15c416885690aba159c15a82b701b60864251801f070601640c882050bce2e740fd401d801e004c01d800b06320b2c022802f025e04f400e85130bc230043b3804f178a021a00ec0d50016003c01783050bba03b416385ab0ae2047400e402f80160b2c2d9802f0066375c05e40338076002c1828045001e03b416383190b5615c406a811d06d900be01d800b060a004c1658045001e03b407582c7063216ac2d9857106263aec105804f03e6092c043858f0fae0e6444e400f813a01ac02e801300160c142d785b3001e38f401780cf0199003e009806b01a2027400583050b66003c2ee80330475003e009806b01a20104360803b00160c1402e809d0b5e16cc01c87e310aa1cb41cb833f069e003c0ec81fb00ab064410240398d82118c0d383191382313c20d83dd08b211540c8815b0a7e015401c807f069e2e341a180da808300ec02e801300d603440d3804081a3076c600856705a1033616882b50179027602e801300160c142d7809c815314ec4548364813b2d7456282a10bba00dc03f800f017901ae00587e50596017400985af0b66365c74a80bc80bb002c2d787ab002600ec18c83050b660c4c0278643013a02a406680cf1b2e01ac019805c819f076c0ec834f067e0552035c3130f560b442b4855d056e01ac0aa40cd859600f400883e4815300ec0058305002616bc3d58313009e190c18c836d0bba2b1204ec04f0c86010618c80cf036500be0198d9700b9006e24980cc8033150400f40138026006401d800b060a16bc2d980410596076c0ec87af005e0d3c1c2801b067e36b417080450632104c087812d0bba0e5a020c00b0b5e010404e86e905a1027600c8041005e)))) (q (q (ReplayFast.packedGroup 6 0x277c526800b08e216347788385009a070c26088c703ba09f407581f9045e1a5401880d2809b27cc5d383671de2277c005847114ce01ac17b8691029608443fb88f30a16084c02680dc80d7193430f86b70cb2398c19281dd04fa3ac2026c9f314ce1d9c2c6859b0b5a2e9c4ef805704a20a3403e827d172e15f42bf81dd00b21044026406993e6299c3b382530ad20a9c15d85f7013a3bc41b38eed11e60dec1c0850b08fe33ac3e281dd042607e409280dd0a560754145405d84a609c402e856702162cba02eca670b4a015c28089f3021a0774286857d1bae002c2388acb13be1634778836719022e5c0e1827d0506178406e80a90519016e005847080af16bc003805680b3016421f844311f501662bc88e880af33fc3a34045806a3b442ac80c90b36075c2f0873b009e04a406384c9057d00f60eb8ed10ab217842cd80d4806b15bc28185b50abe3b4200fc2ad12e5006e5b2800b00360bac08c401b803613d46eb401b803e005c5d384291aae13d4242812f02460744081831500d23a0c01a815d003620c4099401f89ea121409687c9019e355c0e840178016016c00b811905c2007c14f829d00ae1ebc03585a3003e0cac08e401f8016016c00b8119008a00f46ab801f012900f6022800b00b6005c08c82e1007a0c0c09387af00af164c02c403d8016016c00b81190b2600f402b8059891603a202bc05b001604640228148807b002c02d8017023203cc2c985cb024e067c2d88477007a115405d815b00b2015a022c0cb0016016c00b811901e601ac022815b00b2164c18a85cb0182049c0cf85b1007a02ec02bc05700b9016e035831504ba067402d806f00f20a7c03684f7037d01b604c806f00da054203cc09900de01b403c8ef3037d016e0ce825d00d60c542e580a5014201e40df847908ee103c1d784610d42016c06686ad166a083a050c06b042a02940ce825d062a172c27b80a1037d02960ce85cb08f211dc20783ab085501ae2e5860b00d6020c339819d10d216cc1478017042a028405281be81430ebc23b408380160462035c593010601ac38a870e80d7172c380806b01420cd41c1821481432364058870100d6020c19780a103ea395a050c38310c5020e2e5870100d623642d1833702ba16cc2d8828f01420eac04140b1820e06742078719028d01ae2c982e10b96182c46c80db016215a42aa8567057201ac27a876f163a13c429087ae8163172c30580db0b260ba42f480b103f2052617087ae81e303c449a4145990e07a20a1c58105b639a46ef413d86221f1209dc2130b6e07a209cc65f0c7619342ed413591a223fc49685bd11c903662b581b701b220c2099c13506e100be01788be803313dc00c4131816201a459a411d8b96108208cc007174e106c1ba80f30c42327a07cc0070e8d03b60b981ef0a1a12a200fc1d70a060a5407c885701da0814067801e81f321740f881f5044a15bc2d18485023207840f240ed8b2603b2052c3ab08ed016615d80a4803f016400f40958ade14042c985cb090a050c04a812301f2047417282b90176070410a820505de198c01e412f82460a440e8401f894a007a096c4fb1bae17840a181b510620e7208ec0f9003e0b941a68722822712143cf410d8b1a0582018c031026e212a084c91d0212269a085c34b069a203a084c0e7150903d649380e7152103c64a680e71129037606e85951291036e279829f0b96236406d40ed857639ca060c4f30142146c66881be80f316b42d9833a80af015c03c80c0815b115c1c080ac812b13dc04a8383023d02ee2d182b903e206dc0de80ba81a716940fc80ed01a61d342c6856d0aca15a421640ed83f2356c1738df9024903ae0fc8d5a81d307e429084b681bb10fc40940cf85721f32052c3c301b901360fc85f9106e203c052804c815309cc0dd82e8814b04246ad405594f6015203ac0a500e900e601c879f0c9a141c054401d991600745a9407b8d82171c27b8389019e0e5c03d824701b7146c29f40d19aee094a067c505071211242a8879f0f4e146a066c38904f5032e59f8bb505362d5428c819f048902f615581ce8167367c31b840281531adc645409f89e62d9a04dc4f310ed02464c58dd513a101a627a8068810f0f341fc40838b960632035c5a3094501a604f82f080bf187c34840559dce0282024c5cb081e33f2022c5930be21a544704041853e158201ec47707b611e201ac205003704cc0ae401987121e7c41c83af0159004e2e38d2a802313cc0d1400d871208fa005c011001a163c01d800b056607e4174805f00220acc01d858f03f20ba4041836f01d10036008800d0f5616242f985af00160acc0fc8d5b1bce032c0988e7a801b004401d857100160acc2c881f905d2020c0aa800d0aee2324074805f039a0da4246400d82aa00ec008800b0b220acc0fc82e91ab6020c18480690f1615c42168e7b021a034c375856508f6122c00685b30b5e10d4218868b1bee0dec222807f0342150c55180190026296200cc5bf0a160522009c95b161a221c493828307a5004600c800b0136004c00582b3006a006401d81d90021004e009803500160acc00c858b025a07d401d82e10a9a05145334019802617fc2b8800b0566163401a801b0aee03ac67f859f0b4e04f43eb88b70031006e005801b007a004a01ac013006a002a01ec4171499) (q (ReplayFast.packedGroup 6 0x71c37385e10dde08d4311865109be11ec240849f0c3a16b43d54045808a029c36f843b0db1029e21e84430f41021e04b807a808b011437f8045010d0256005873c808b025c02280a7008a110402286d1017e193435b87f30dba0efc04c858b0c3e196418680950ada02746ee86b90152170437a8e630c3a122c4a781ed0ad502a66ac8098808b025c022807b8daa110c3c34045808a1b442218764808b0254186804500f6002403180651432193435b8e630c3a122c04c82e101521b742bf82fb0a0e31d2054c06300ca286432686b7061a02643de8443003a1afc61e874480f7018c0328a190c9a1adc731861d012a13e404c809d0012170c17087630e5615fc29182fa808b13e404c809d01520114058807b001102c63b18738808b011437a84430f590116022807b0dc5011604c87bd008a02c403d87d081630024113809900de104c3274095812a02c405c80950162025c06080c30192110406340c980c601943be8a190f31031e0318065018e28643c784b90e49031e39084b90011030e0608095097e1df4199800881830254058806700ca192c32a846909c2187406380c3088603043b240c783be1f7422084b90fa1030e39c803f0e69030622187a500c601942818bc90177070c30640b180c6019c03286d10dde1bd405f84ff0c96195423484e10dce18745e481df03861834364409580ce019405884410dde025405f40b1816202ea05fc09700c601943688a190da902c6033806509ba1a143268063017e286405886d0817f026404e80970ec21e3c25f80ef0e4902c6033806509ba195435986850c9a180c04c809d00c6018450c8e3b00121cfc0778c3d0e4201e40c480b081771bbc05cc4430f5102c60708170815317042e187d4814f110436a40a58d4a12b430340a380c2019430785d31861025e00480970131028622186c2813b2cdc25940978bd600ec209809d0e4e1afc36c80e1012e1d9204ec03b08861b242f5841308861ae422180e5012e1b4204cc6fb08861eca04bc93f097d02565b584dc810f110c3db407f93ba021c55d405b8ff6016c45a80e5112d01f6005898480f3211422187fc809b0a8c026406f866601bc262881c80df0ccc170881b0b12207c2bf89670a7209f428386cf1a22205c01c881480d715ec715403d807a372a034c14f001101162e08044808301040e38283047201a40b782c280d318d432c816d186101060e3862706720a8c32e8453058500ae0e3847f0556084c355860d093218e4319802b067219547188c430466136c26f8691014e058c13383a502f62d2201fc027001100de05b82c2806b12a41a88826804f01046278027006a389c03584fb0b8e00dc034851d1bd201fa01bc0350082171c627806b09f6389c1cb83ab1abd00d60208c4f088a1b0403584fb0ade171c03785ab006e0e5c56283a1067e0d141ae83ab093600fc2e289670ff2357c13e803505261a2c4158307009e190c1658757026900de27d85c7006d01be0208c4f00d613ec2b785c700260e8401bc0370a8500d612180348083171c27d8543008201ac10f800b053e18b4101806e8083002c020406d8afa2e5a020c06d008206742e38c8d027e1474037c0fd032501b6713806b09f6171c037806d02ad01be2e38d928083158402080c280db025c04c852e80d715bc2e380df0ac2002c14c829f060d01a605c8d0e80bb171c004405b81c603844b240598ade0be202bc66f0d5500c62408511006100e61878b9680670f7c06b403184260ab409e402789f633d416b85c1075e1eac6af40219a420d7c68e4015871213dc18880150a0e135c27684450422377c3238d1a801b17841c481308013003445184d10e8e0024283802104a600c401380dc806300c400688a309a21d1c010825309fa299c2d28a2b0012141c4f980a30072277c1878033003a23cc247827d064a196430f87551de100e606880218012141c4f98a670a1a142c0ee80bf11e5002653385a50062003445184d10e8e00244ef80a313e600e4479877b01ba3bc42c0831110b5002600688a3007223cc23f89f30062028c64586af0d6200cc30f80dd00ae0c1401084711de20164154866d1d0e052c004405793e600c40518c8b006603742c0800d114600e4479830f188e084400584710f262e5c0e1827d051900e601889f314ce028c00a8ef080671abc31a800d114600c40518cfb00b500562c083110b761abc30f8d1b0066185a006c031014627cc2c08a670b4a00e400687470ef603747788311002a16ec357861f1a36185c3aa821102961fdc47940158072299c4f98507022623cc28582df04a500364f98031014600341888ef0801b00e453385a5002a094c2e4898d021e003402740158062028c4f9858114ce015c6ef8a310b76111400a88f280af00c405186af0c6a002c238804d99f200f60e1810e807327cc01880a314ce277c01e8747009e121401c8ef0807b277c02685af001600f4183404d801611c453385a5108e094c02684c903b9013628089f30062028c39d8bc901ba070c1418dca801300c4051858714ce0edc2a483bb077a253c21a88f306f6136434086850546190432f864d0062028c1548a67083e0c0c4ef8ef1061633e45248dd5097e011c19381c9038a00240a9403194ce169402b8031108e03e2018c0f900ba228c1298ba700d227cc5338767174e) (ReplayFast.packedGroup 6 0x21d201ccde30b3900a604584d1005200240248208805300ec00f8029007215ec2688bcb0b2e042434e86fd0c6a023a01cc44501160f1c027402989a222e200fc03b003e134426989a4803f00ec268804f0136132c4d1401d85520c3c2eb40058506231a001c0af00cd000626885b90bea134400584cb009e135400084f3000609f4002801d003e079c014850702f21e4a014c4f300ba14ea00fc2a904fa14c4187857b00c601440468507015e14ec03685c70f9d007602784d10996002c000800304fa268c02e809e800b0c3c12d825700a20aa400f40038a620c3c26a84d10af62e6401c8e510a0e196c34f86411b36000c1328e130096268a001c3a9061e15ec28a86890baa0e9c20583f5000a060407f80030562040467b400585b20b7415781008003134400584cb061e013c2bd805f173200e472886590cb6195c31a869f0c82367c6cd80050a1e0074035818100010076452843d003a265a000c30f0af60aa46e58dd51c2601ac02380b3035a046c01480c50001001616a84d10016015a000c0050001017e268800b061e15ec03d808100be14d41418105112224c435b8dd50cbe05ac193408189a2236a03dc00b05aa134402b804f044e134400584cb061e13542bd805f0a6a041435786b10d6e187c320865f127a0c9c46584af12e5012e222865b0d3e366c1f689510cae367c26884f30dee0074025406385520c3c2bd808d0286384c23385d91bf5017e31986351b3e19642a385ba80af153c0278285144202f402b895309f2020202bc9ed050a294c2a7857500ae2e5c03d806280af153c5298285144227b405e80570fb615d402784d504fe0a04036807b020a3204357822900bd01ee0f3804f0a9e294c1428a2113da015c579848b11d6141c53183f5155d01b6028808d02860ea428a81770c3201ea02bc575009e1354036827d0502028c052808500ae384a040c9ed0fb6294c0278081014e01b60368325095a0282053c57504fa028c12a80a500a202340a183a9015e05dc03340a583ce12b410381c31901028e3488e650c92070c3208e15040d02062ba84d515e6122c05180a50d2205140d586490c9a187c32086b70cb2384c03585bb1be2100c1938257023603141d48080814b135410884eb0a0e32043888050814715d45cb88c70c8a2e641d481af042d028632d86411c25027626484d3025102665d2835f173d025e2218010812b398c09c86b6811f21e405b40598f7201641fe8c5e8117134430d4011802228fc04584c91479022e0458a410022134c51f408b80ee0022008c0090666009c51d8943001625f40458a41002228f468889bf05c22c4c1548cfb0b0a28d4426863301f618dc09082dc811728ec00884c3147900461bf8a4100120044027400180021a32044c0010bc9021e000808e81030004055407b800217b2038c00104bd019e0008e0a80cb177c0a0825880931154024406384da384a030cb65009d01663dc8071045a342a022c54b07ad00ae2c08b5e803300ac000c045000e01843c1809500ca00640318d990c920a8c022864500b215ec31f8e990102000404480670986133467d860480cf0194022801900c63664324804d0fc1018e033804500c60194005871f0c1a070c26885e10ea10186030807b00c6019400c80450aea0bec28380590d5e2ecc34e865900ce378c6f5869904fa14d423387590e9613cc308407b80c6019400c80450aea0bec02c863f00ce1354000808b01123a64052864480c3002402c804500321cfc3578c8b0cb213443b980271ca214d43be4059801601640e1806080b30114003861f0c6a0064031805880c3018404c405980f6292425f805880f71c8467c873e80cf013c0224061821e011202cc00b0e3d0066022809709a201ec00580190e6a1c7c390873d050a018403280590c96193419c86b70b9e187439d83530ba21c0a00cc00b00f6025c02284d100320114031806500ce187402784c70fba1df405d85e080cf011404385751bc6013c245809d00ce1dcc3a886490c9a0ab418886410d6e16ec201850719961eea04ec04500c60184032873b06a6070c306873f0e0e01343138236810f018c03287e10f0602ec1a9407b9aee01ea00cc69d0032021c04cc00b0c3e019c2688044810f021c005869d0c3e12fc01f8284810f00fc3be401980f6025c34e804509a2187c00c87510fc21dcc02cc06300ca0bfa00cc019013a01640044019808a134434e861f00c6006404387510e260bf43b940878cfe0194703861d0a0200ec67986350c4a021c04c8704810f0184032823680331a7400c800b0c3e021a00cc69d0c3e00640058703097e1c1a04cccf90e05006600c800b0131006634e861f097e02843b5869d0c4a019403082370386187c25f804509a21dcc298848506a60062050c43b087a1b6204cc04509a21a74312806100ca1cd42e884850a620d4c393843b00321cba04bc0070089021e44684bf0ef1019e6228734808b021c033804501421c2a033c00900ce026404b844316261afa04bc09700ce0264031806100ca062407080a314ea05c430082a30f46029c68880270ea1029e0a78758812f002c03384430e4d019e03386cd00d20262033c00b0d92025c36a80450d8601840328067014e0ec467c40a785061bd40e3803f0dcd019e02286c300161b24154809900ce018403282310386))) (q (ReplayFast.packedGroup 5 0x200c1ea83b90cd6199434986b508fa31ec403802702e500360228220800f104c2f54005807201e2001c50704fa18c2000c0050006001c000873b013900160358003099e001a001c00906660006005800900c2000400384fd002635dc1834001801a0004035800f038e00a403080090006112c00c8443006e00540178017000a00f200cc0030896003c000806b001a00a403080090036012400a802f002e010401e4003801e0004035800d005211fc285801d0886000c00c8048803b0004035847f001e003402e8019006d0036005804d003d00060048061004e001c04e85011792120c0068b2f0076353403381c3001600a4019837b0002012c221803706220072000c44b1462312c357800100c618d402382c0806701842808009004e001c04e8483001a02b4700855b1a9a00cc769804f0126047a027c055072e0f4405a8064801b009c006404d8886014201ec097007900a602684430051001e003844300ad00ce0c18b1b086a00cc219403b88aa16941df80f70b1e00ec217404b809a013c1888048808f0aac154804a80030004023406b80020b22032c00100c9019e000807e801f0004007402f800200ba031c00112f1018600081ea80bf0004310405d80021be202bc001125101460008992809f00044eb404d80022a62025c001137901260008a0e807b0004472403780022342014c0011259007e00088ac803b000445f401b800223da003c0011529000e3d880018006018400040038012001c000804f0006006c00f802709a605fa003c001009e000c00d80290386007c026804a8007000401b80270096001c08781c309a601244a3893b0e2e1e4c01e8b6d003a391c1d4825b0302000a024c4d3003e012c000810f038600dc2ba8341000e009c231844311c622f43798793007a2db400e8b3b1c8e0ea412d828103020f3c024404d87fe2cea01bc4d30002001c01481c30096009c4fb8cf90c761a8c686801f803e000401384d3152d007e025800b009a004402780170052070c01b863b0d46378c1f685cb1bc2007a026c04d000e012c01481c316761b6c4d7404d8002009c026800709a62752026c3ed00960134187865b0d620c9c5a98185088a11ca000c0070001012e00584d113360184003804f090a002c23581130e9209d459a8028806f33e435580368093021c21e8088808f03c40c3897901ce045407a403b81320362009c099002500e63bb88c501ca226200cc0190275007e00f803909a60dda01cc0290386007c00584d3050a396c59d84bd13aa039441f4029821e000200fc03f0003134400f80011171007e01d801f0052134445980390d3a18d440380911baa) (q (ReplayFast.packedGroup 4 0x2c4c003800100360064008800f007e003400f883b10be01bc0e387930006372a00fc007003600440c48df501c210044d7400d800e002c2bf801112ca0af418780fb03120fdc0068b79089e114432d86570bf619041ec8d9f02560b7416c8351004d003e003800b003215fc008801b001e007c4b282bd061e03ec0c483f7001a2de40a6844f08a2196c32b85fb0c82367c09582dd05b2009e6458053055e0994038401f8002006c005800f0b86007c01387ab10c1009e0038011012a01e200fc0070036002c00780111bea007426489d2803b01dc000400f800e00440078990803701a40004019800200242e1801719fe001c5328011139600646fa807c803300045898858802f0b84000400f90ca37d44ea400780120004003800b001e0056079801399320d7c64e400f9aee003a002c3110009003e005800f033a005402f400f8016000451285eb081a001c25481ef0026016c002800f06220af46bb877f0b9e1ac432086e5113d003e0008007001e313c0058015944a12a426481728027001c2f5840d0105003e155800b0002001c2e58b050bd61034512800f0026020c02d4013801612ec0f784a9006220bc16b80ed02ca00aa007c0010bd6103451284450016001c0f783ed001e20042948ce90106045c33e8cb0801f12a42be80e5006a) (ReplayFast.packedGroup 3 0x6c0c7800f0002000c09b81108007002400e8001001a002c00881ef000a005c2318013002a006415e80351806352c0118e05000e33a402180e7000500660058001001a03cc34780731c0a001a00ac013002200140008017001a002c6588cad006a3814003868e80270004006800b002212a40028015004212c4000800d08c6004c6584015805a002c2f381ff0402016412484ba802700b46a58c671c0a00940038ce9022e05a40ba80748023002c000800d002900160058001001a03cc00981ef000a016a007c0170011000600485a1000100362098000800f001c0d040038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21486 : (runProg 6 (evenMask 217) (s21486,get4 s21486 0) p21486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s21486 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4741 u78 78) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1002 84),(R Z5516 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z2257 36),(R (R Z6840 u28 28) u92 92),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3454⟩,⟨⟨(R u7 Z302 7),Z4891,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1196,(R Z5776 u106 106),Z1196,Z1196⟩,⟨(R u57 Z2518 57),Z7059,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3805⟩,⟨⟨Z519,(R Z5029 u78 78),Z519,Z519⟩,⟨(R u126 Z1539 126),(R Z5861 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7479 u104 104),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,(R (R Z4120 u78 78) u127 127)⟩,⟨⟨(R u7 Z723 7),Z5346,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1899 102),Z6440,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3031 57),(R Z7787 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u93 93),(R Z5574 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u46 Z2297 46),Z6860,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3525⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4944 u78 78),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1227 84),Z5794,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2610 u116 116),Z7141,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3861⟩,⟨⟨Z555,(R Z5048 u78 78),Z555,Z555⟩,⟨Z1606,(R (R Z5992 u28 28) u92 92),Z1606,Z1606⟩,⟨Z2863,(R (R (R Z7592 u28 28) u92 92) u104 104),Z2863,Z2863⟩,(R Z4259 u93 93)⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z5401,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u7 Z1986 7),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3123 u92 92) u116 116),(R Z4559 u106 106)⟩⟩,⟨⟨⟨Z87,(R Z4812 u127 127),Z87,Z87⟩,⟨Z1108,(R Z5615 u106 106),Z1108,Z1108⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6925 u99 99),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3575⟩,⟨⟨(R Z386 u104 104),(R (R Z4965 u78 78) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5820,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u52 Z2667 52),Z7298,(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R Z4012 u106 106)⟩,⟨⟨(R Z593 u92 92),(R Z5229 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1694 65),(R (R Z6196 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z7691 u28 28) u92 92),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R Z4316 u93 93)⟩,⟨⟨Z859,Z5435,Z859,Z859⟩,⟨(R u121 Z2123 121),Z6664,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3301 126),Z4630⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4863 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5758 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6983,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3620⟩,⟨⟨Z452,(R Z4987 u78 78),Z452,Z452⟩,⟨(R Z1366 u28 28),(R Z5842 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2745 u61 61),Z7384,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4092 u78 78)⟩,⟨⟨Z654,(R Z5313 u93 93),Z654,Z654⟩,⟨(R u36 Z1825 36),(R Z6276 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2959 121),(R (R Z7755 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4371 u93 93)⟩,⟨⟨Z909,Z5483,Z909,Z909⟩,⟨(R Z2236 u99 99),Z6771,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3373,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4746 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5544 u93 93) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2261,(R (R Z6844 u28 28) u92 92),Z2261,Z2261⟩,Z3471⟩,⟨⟨(R u7 Z309 7),Z4901,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1207 u20 20),(R Z5780 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2542 121),Z7071,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3821⟩,⟨⟨Z535,(R Z5036 u78 78),Z535,Z535⟩,⟨Z1553,Z5866,Z1553,Z1553⟩,⟨Z2826,Z7511,Z2826,Z2826⟩,(R Z4200 u93 93)⟩,⟨⟨Z770,(R Z5375 u106 106),Z770,Z770⟩,⟨(R u102 Z1905 102),Z6460,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z3046 121),Z7793,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4791,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R (R Z5580 u93 93) u127 127),Z1077,Z1077⟩,⟨Z2313,(R Z6874 u104 104),Z2313,Z2313⟩,Z3531⟩,⟨⟨(R u7 Z339 7),(R Z4948 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z5799,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u52 Z2616 52),(R (R Z7192 u28 28) u92 92),(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3875⟩,⟨⟨Z564,(R Z5054 u78 78),Z564,Z564⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6012 u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2874,(R Z7612 u99 99),Z2874,Z2874⟩,(R Z4276 u106 106)⟩,⟨⟨(R Z809 u79 79),Z5409,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u7 Z1997 7),(R (R Z6560 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3197 126),(R Z4575 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4820 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,Z5634,Z1123,Z1123⟩,⟨Z2404,Z6935,Z2404,Z2404⟩,Z3593⟩,⟨⟨(R u1 Z398 1),(R (R Z4972 u78 78) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R Z5827 u127 127),Z1322,Z1322⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7323,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,(R Z4059 u78 78)⟩,⟨⟨(R Z598 u92 92),(R Z5270 u106 106),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1712,(R Z6216 u104 104),Z1712,Z1712⟩,⟨(R u57 Z2945 57),(R (R Z7733 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4340⟩,⟨⟨Z884,(R Z5442 u127 127),Z884,Z884⟩,⟨(R Z2131 u106 106),Z6692,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 Z3305 126),Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4867 u106 106) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5762 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2463,(R (R Z6995 u28 28) u92 92),Z2463,Z2463⟩,Z3668⟩,⟨⟨Z462,(R (R Z5012 u78 78) u106 106),Z462,Z462⟩,⟨(R Z1389 u92 92),Z5847,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2766,(R (R (R Z7446 u28 28) u92 92) u99 99),Z2766,Z2766⟩,(R Z4100 u78 78)⟩,⟨⟨Z663,Z5321,Z663,Z663⟩,⟨(R u36 Z1829 36),Z6316,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2963 121),(R (R Z7763 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4388 u93 93)⟩,⟨⟨(R Z938 u20 20),Z5492,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2240 u99 99),Z6809,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3385,(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4750 u78 78) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1023,Z1023⟩,⟨Z2278,Z6850,Z2278,Z2278⟩,Z3503⟩,⟨⟨(R u71 Z318 71),(R Z4931 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),(R Z5784 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2550 121),Z7078,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3830⟩,⟨⟨(R Z544 u79 79),(R Z5040 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1566,(R Z5872 u127 127),Z1566,Z1566⟩,⟨Z2836,(R (R Z7525 u28 28) u92 92),Z2836,Z2836⟩,Z4228⟩,⟨⟨Z776,(R Z5379 u106 106),Z776,Z776⟩,⟨(R u102 Z1957 102),Z6484,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3059 121),(R Z7808 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4796,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1097 u30 30),(R (R Z5585 u93 93) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2344 u110 110),Z6892,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3550⟩,⟨⟨(R u7 Z343 7),(R (R Z4952 u78 78) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1251 57),Z5805,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u52 Z2623 52),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3883⟩,⟨⟨Z576,Z5202,Z576,Z576⟩,⟨Z1652,Z6100,Z1652,Z1652⟩,⟨Z2878,Z7639,Z2878,Z2878⟩,Z4284⟩,⟨⟨(R u1 Z823 1),(R Z5422 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6584 u104 104),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u126 Z3206 126),(R Z4581 u106 106)⟩⟩,⟨⟨⟨Z141,Z4832,Z141,Z141⟩,⟨Z1127,Z5639,Z1127,Z1127⟩,⟨Z2420,(R (R Z6949 u28 28) u92 92),Z2420,Z2420⟩,Z3609⟩,⟨⟨(R u65 Z422 65),(R (R Z4977 u78 78) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1338 u92 92),Z5832,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u52 (R u36 Z2680 36) 52),(R (R Z7356 u28 28) u92 92),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,(R (R Z4067 u78 78) u93 93)⟩,⟨⟨Z620,(R Z5291 u127 127),Z620,Z620⟩,⟨(R u36 Z1773 36),Z6236,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2951 121),(R (R Z7737 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4347⟩,⟨⟨Z899,(R Z5467 u106 106),Z899,Z899⟩,⟨Z2198,Z6744,Z2198,Z2198⟩,Z3322,Z4651⟩⟩,⟨⟨⟨Z247,Z4876,Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5768 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7003,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3752⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5016 u78 78) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1393,(R Z5852 u127 127),Z1393,Z1393⟩,⟨Z2771,Z7457,Z2771,Z2771⟩,(R Z4108 u78 78)⟩,⟨⟨(R Z673 u30 30),(R Z5332 u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6348,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7771 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4397 u93 93)⟩,⟨⟨(R u84 Z945 84),(R Z5498 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z2247 36),(R (R Z6819 u28 28) u92 92),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3422,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4774 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z5562 u93 93),Z1049,Z1049⟩,⟨(R Z2291 u106 106),Z6855,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3519⟩,⟨⟨(R u71 Z326 71),(R (R Z4938 u78 78) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1221 84),(R (R Z5788 u106 106) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z7130 u28 28) u92 92) u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3854⟩,⟨⟨Z548,(R Z5044 u78 78),Z548,Z548⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5972,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2854,Z7577,Z2854,Z2854⟩,Z4244⟩,⟨⟨Z801,Z5395,Z801,Z801⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6516 u104 104),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R Z3118 u116 116),Z4459⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5610 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6919,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3568⟩,⟨⟨(R u71 Z363 71),(R Z4960 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5815 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2662 u99 99) u116 116),Z7294,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z3975 u78 78)⟩,⟨⟨Z583,Z5216,Z583,Z583⟩,⟨(R Z1657 u92 92),Z6172,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7652,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,Z4303⟩,⟨⟨(R u65 Z847 65),(R Z5426 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2086 57),(R (R Z6636 u99 99) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4588 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4859 u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1137 7),Z5648,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2432,Z6973,Z2432,Z2432⟩,Z3615⟩,⟨⟨(R u65 Z430 65),(R Z4983 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),(R Z5837 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7366,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4083 u78 78) u106 106)⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z5307,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R (R Z6256 u28 28) u92 92),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u121 Z2955 121),(R (R (R Z7748 u28 28) u92 92) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4359⟩,⟨⟨(R u84 Z904 84),(R (R Z5472 u106 106) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2213,Z6758,Z2213,Z2213⟩,Z3339,(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4886,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1174 71),(R Z5772 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7049,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3763⟩,⟨⟨Z493,(R (R (R Z5020 u78 78) u106 106) u127 127),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),Z5857,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2807 126),(R Z7470 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4113 u78 78)⟩,⟨⟨(R u7 Z716 7),(R Z5338 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6416,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u57 Z3021 57),(R (R Z7777 u99 99) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4407 u93 93)⟩,⟨⟨(R u84 Z952 84),(R Z5508 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2252,Z6826,Z2252,Z2252⟩,Z3430,(R Z4735 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4742 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),(R Z5519 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2258,(R (R (R Z6841 u28 28) u92 92) u99 99),Z2258,Z2258⟩,Z3458⟩,⟨⟨(R u7 Z304 7),Z4892,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,(R Z5777 u106 106),Z1197,Z1197⟩,⟨(R u121 Z2535 121),(R Z7061 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨Z522,(R Z5030 u78 78),Z522,Z522⟩,⟨(R u126 Z1541 126),(R Z5862 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2816 126),(R (R Z7502 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4191⟩,⟨⟨(R u7 Z725 7),Z5347,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1900 102),Z6448,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3032 57),(R Z7788 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4785 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u93 93),(R (R Z5576 u93 93) u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u46 Z2299 46),(R (R Z6864 u99 99) u104 104),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3527⟩,⟨⟨Z334,(R Z4945 u78 78),Z334,Z334⟩,⟨Z1228,(R Z5795 u127 127),Z1228,Z1228⟩,⟨Z2611,(R Z7154 u99 99),Z2611,Z2611⟩,Z3864⟩,⟨⟨Z557,(R Z5049 u78 78),Z557,Z557⟩,⟨Z1614,Z5996,Z1614,Z1614⟩,⟨Z2864,(R (R Z7593 u28 28) u92 92),Z2864,Z2864⟩,(R Z4260 u93 93)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5403,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u7 Z1990 7),(R (R Z6548 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4813 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,(R (R Z5616 u106 106) u127 127),Z1113,Z1113⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6926,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3579⟩,⟨⟨Z387,(R (R Z4966 u78 78) u93 93),Z387,Z387⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5821,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u52 Z2668 52),(R Z7300 u99 99),(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R Z4055 u78 78)⟩,⟨⟨(R Z595 u92 92),(R Z5237 u106 106),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1695 65),Z6204,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7693 u28 28) u92 92),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,Z4320⟩,⟨⟨Z864,Z5437,Z864,Z864⟩,⟨(R u121 Z2125 121),Z6672,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3302 126),Z4632⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4864 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5759 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2454,Z6988,Z2454,Z2454⟩,Z3645⟩,⟨⟨Z453,(R Z4988 u78 78),Z453,Z453⟩,⟨Z1379,Z5843,Z1379,Z1379⟩,⟨Z2746,Z7394,Z2746,Z2746⟩,(R Z4095 u78 78)⟩,⟨⟨Z657,Z5314,Z657,Z657⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6284,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u121 Z2960 121),(R (R Z7756 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4372 u93 93)⟩,⟨⟨Z910,Z5486,Z910,Z910⟩,⟨(R Z2237 u99 99),Z6776,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3378,(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4747 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z5545 u93 93) u106 106),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u36 Z2262 36),(R (R Z6847 u28 28) u92 92),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3498⟩,⟨⟨(R u7 Z310 7),(R Z4921 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1209 84),(R Z5781 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2544 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3823⟩,⟨⟨(R Z540 u79 79),(R Z5037 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1554,(R Z5868 u127 127),Z1554,Z1554⟩,⟨Z2827,(R (R Z7512 u28 28) u92 92),Z2827,Z2827⟩,(R Z4215 u106 106)⟩,⟨⟨Z771,(R Z5376 u106 106),Z771,Z771⟩,⟨Z1911,(R Z6468 u99 99),Z1911,Z1911⟩,⟨(R u121 Z3047 121),Z7795,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4436⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z5581 u93 93),Z1079,Z1079⟩,⟨Z2332,Z6882,Z2332,Z2332⟩,Z3545⟩,⟨⟨(R u7 Z340 7),(R Z4949 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),Z5800,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u52 Z2619 52),Z7209,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3880⟩,⟨⟨(R Z571 u28 28),(R (R Z5055 u78 78) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1634,Z6020,Z1634,Z1634⟩,⟨(R Z2875 u127 127),Z7622,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4279⟩,⟨⟨Z811,Z5413,Z811,Z811⟩,⟨(R u71 Z2018 71),(R (R Z6568 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3199 126),(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4825 u93 93) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,Z5636,Z1124,Z1124⟩,⟨Z2407,Z6937,Z2407,Z2407⟩,Z3594⟩,⟨⟨(R u65 Z415 65),(R (R Z4973 u78 78) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,Z5828,Z1331,Z1331⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7334,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,(R Z4060 u78 78)⟩,⟨⟨Z599,(R Z5272 u106 106),Z599,Z599⟩,⟨(R u102 Z1744 102),Z6220,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2947 57),(R (R (R Z7734 u28 28) u92 92) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4343⟩,⟨⟨(R u84 Z891 84),(R Z5464 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u46 Z2149 46),Z6708,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u126 Z3306 126),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4868,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5765 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2467 46),(R (R Z6997 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3718⟩,⟨⟨Z469,(R (R Z5013 u78 78) u106 106),Z469,Z469⟩,⟨(R Z1390 u92 92),(R Z5849 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2767,(R (R Z7447 u28 28) u92 92),Z2767,Z2767⟩,(R Z4103 u78 78)⟩,⟨⟨(R u46 Z665 46),Z5322,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6328,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u121 Z2964 121),(R (R Z7765 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4391 u93 93)⟩,⟨⟨(R Z940 u20 20),Z5495,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2241 u99 99),Z6810,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3386,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4768,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5551 u93 93),Z1032,Z1032⟩,⟨Z2287,(R Z6851 u104 104),Z2287,Z2287⟩,Z3505⟩,⟨⟨(R u71 Z321 71),(R Z4932 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,(R (R Z5785 u106 106) u127 127),Z1217,Z1217⟩,⟨(R u121 Z2551 121),(R (R Z7108 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3835⟩,⟨⟨(R Z545 u79 79),(R (R Z5041 u78 78) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1574,Z5956,Z1574,Z1574⟩,⟨Z2840,Z7531,Z2840,Z2840⟩,Z4231⟩,⟨⟨Z777,(R Z5380 u106 106),Z777,Z777⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6492,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u121 Z3060 121),(R Z7822 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5586 u93 93) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2345 u110 110),(R Z6894 u99 99),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3563⟩,⟨⟨(R u7 Z344 7),(R Z4953 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),(R Z5806 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2632,(R (R Z7251 u28 28) u92 92),Z2632,Z2632⟩,Z3884⟩,⟨⟨Z577,Z5203,Z577,Z577⟩,⟨(R Z1653 u92 92),Z6124,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u52 Z2884 52),Z7642,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4289⟩,⟨⟨(R u65 Z840 65),(R Z5423 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z2047 36),Z6592,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 Z3208 126),(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4834,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1128,Z5640,Z1128,Z1128⟩,⟨Z2423,Z6950,Z2423,Z2423⟩,Z3610⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1340 u92 92),(R Z5834 u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u52 (R u36 Z2683 36) 52),(R (R Z7358 u28 28) u92 92),(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨Z621,Z5300,Z621,Z621⟩,⟨Z1791,Z6244,Z1791,Z1791⟩,⟨(R u121 Z2952 121),(R (R Z7738 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4348⟩,⟨⟨(R u84 Z901 84),(R Z5468 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2207,Z6752,Z2207,Z2207⟩,Z3323,Z4660⟩⟩,⟨⟨⟨Z268,(R Z4882 u127 127),Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5769 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2502 u104 104) u110 110),Z7005,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3754⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z5017 u78 78) u106 106),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1461,Z5854,Z1461,Z1461⟩,⟨(R u126 Z2800 126),Z7460,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4109 u78 78)⟩,⟨⟨(R u7 Z707 7),(R Z5334 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R (R Z6364 u28 28) u92 92),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z3018,Z7772,Z3018,Z3018⟩,(R Z4399 u93 93)⟩,⟨⟨(R u84 Z947 84),(R Z5502 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2248,Z6820,Z2248,Z2248⟩,Z3425,(R Z4728 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1062,(R (R Z5565 u93 93) u127 127),Z1062,Z1062⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6856 u99 99),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3521⟩,⟨⟨(R u71 Z328 71),(R Z4939 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1223,Z5790,Z1223,Z1223⟩,⟨Z2596,(R (R Z7131 u28 28) u92 92),Z2596,Z2596⟩,Z3858⟩,⟨⟨Z550,(R Z5045 u78 78),Z550,Z550⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5980,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2855,(R (R Z7588 u28 28) u92 92),Z2855,Z2855⟩,Z4248⟩,⟨⟨Z802,(R Z5396 u127 127),Z802,Z802⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6532,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,(R (R Z3119 u92 92) u116 116),Z4460⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4803 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z5611 u106 106),Z1103,Z1103⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6920,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3570⟩,⟨⟨(R u71 Z365 71),(R Z4961 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R Z5816 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2663 u99 99) u116 116),Z7295,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R Z3976 u78 78)⟩,⟨⟨Z585,Z5219,Z585,Z585⟩,⟨(R Z1658 u92 92),Z6184,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2926 u116 116),(R Z7653 u99 99),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4304⟩,⟨⟨(R u65 Z849 65),(R Z5428 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2097 57),(R Z6644 u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3233 u61 61) u64 64),Z4599⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4860 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1139 7),(R Z5652 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6978,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3616⟩,⟨⟨(R u65 Z431 65),(R Z4984 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5838,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7367,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z5308,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R u36 Z1822 36),Z6260,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2956 121),(R (R (R (R Z7749 u28 28) u92 92) u99 99) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4360⟩,⟨⟨(R u84 Z905 84),Z5473,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2216,Z6766,Z2216,Z2216⟩,Z3341,Z4681⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4887,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1175 71),(R (R Z5773 u106 106) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2507,Z7055,Z2507,Z2507⟩,Z3783⟩,⟨⟨Z503,(R Z5022 u78 78),Z503,Z503⟩,⟨(R (R Z1471 u30 30) u61 61),Z5858,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2809 126),(R Z7474 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4115 u78 78)⟩,⟨⟨(R u7 Z719 7),(R (R Z5339 u93 93) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,(R Z6424 u99 99),Z1871,Z1871⟩,⟨(R u57 Z3022 57),(R Z7778 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4408 u93 93)⟩,⟨⟨Z969,(R (R Z5511 u93 93) u106 106),Z969,Z969⟩,⟨(R u36 Z2253 36),Z6828,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3434,(R Z4736 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4743 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5520 u93 93) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u36 Z2259 36),(R (R Z6842 u28 28) u92 92),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3469⟩,⟨⟨(R u7 Z305 7),(R Z4893 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),(R (R Z5778 u106 106) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2538 121),Z7064,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3809⟩,⟨⟨Z523,(R Z5034 u78 78),Z523,Z523⟩,⟨(R u126 Z1544 126),Z5863,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7503,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4195⟩,⟨⟨Z758,(R Z5373 u106 106),Z758,Z758⟩,⟨(R u102 Z1902 102),Z6452,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3033 57),(R Z7790 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4789 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u93 93),(R Z5577 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u46 Z2304 46),(R Z6865 u99 99),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3528⟩,⟨⟨(R u7 Z336 7),(R Z4946 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1232,Z5796,Z1232,Z1232⟩,⟨(R Z2612 u116 116),(R Z7163 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3866⟩,⟨⟨Z559,(R (R Z5050 u78 78) u127 127),Z559,Z559⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6004 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2872 u127 127),Z7597,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4263⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z5405,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R u7 Z1993 7),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4816 u93 93) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5631 u127 127),Z1114,Z1114⟩,⟨Z2401,Z6928,Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4969 u78 78) u93 93) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1319,(R Z5822 u127 127),Z1319,Z1319⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7303,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,(R Z4056 u78 78)⟩,⟨⟨(R Z596 u92 92),Z5241,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1703 65),(R Z6208 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2939 57),Z7702,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4331 u106 106)⟩,⟨⟨Z873,Z5438,Z873,Z873⟩,⟨(R u121 Z2126 121),(R Z6680 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3303 126),Z4636⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4865 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5760 u106 106) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2458 46),(R (R Z6992 u28 28) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3663⟩,⟨⟨Z456,(R Z4989 u78 78),Z456,Z456⟩,⟨Z1384,Z5844,Z1384,Z1384⟩,⟨Z2757,Z7396,Z2757,Z2757⟩,(R Z4096 u78 78)⟩,⟨⟨(R u46 Z659 46),(R Z5317 u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u36 Z1827 36),Z6292,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2961 121),(R (R (R Z7759 u28 28) u92 92) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4383 u93 93) u106 106)⟩,⟨⟨Z915,(R Z5487 u127 127),Z915,Z915⟩,⟨Z2238,(R (R Z6783 u28 28) u92 92),Z2238,Z2238⟩,Z3382,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4748 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z5546 u93 93) u106 106),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2274,Z6848,Z2274,Z2274⟩,Z3500⟩,⟨⟨(R u7 Z314 7),(R (R Z4927 u78 78) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1212,(R (R Z5782 u106 106) u127 127),Z1212,Z1212⟩,⟨(R u121 Z2547 121),Z7073,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824⟩,⟨⟨(R Z541 u79 79),(R Z5038 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1557,Z5869,Z1557,Z1557⟩,⟨Z2830,Z7513,Z2830,Z2830⟩,(R Z4216 u106 106)⟩,⟨⟨Z774,(R Z5377 u106 106),Z774,Z774⟩,⟨Z1914,Z6472,Z1914,Z1914⟩,⟨(R u121 Z3048 121),(R (R Z7798 u99 99) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R Z5583 u93 93) u127 127),Z1082,Z1082⟩,⟨Z2336,Z6889,Z2336,Z2336⟩,Z3546⟩,⟨⟨(R u7 Z341 7),(R Z4950 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),Z5802,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u52 Z2620 52),(R (R Z7248 u28 28) u92 92),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3881⟩,⟨⟨Z573,(R (R Z5056 u78 78) u127 127),Z573,Z573⟩,⟨Z1640,Z6028,Z1640,Z1640⟩,⟨(R Z2876 u127 127),(R (R Z7633 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4280⟩,⟨⟨(R u1 Z814 1),(R Z5418 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2019 71),(R Z6576 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3201 126),(R Z4579 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4828 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R Z5637 u127 127),Z1125,Z1125⟩,⟨Z2413,(R Z6939 u99 99),Z2413,Z2413⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R (R Z4974 u78 78) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u92 92),Z5829,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u52 Z2677 52),Z7339,(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R Z4063 u78 78)⟩,⟨⟨Z609,(R Z5275 u106 106),Z609,Z609⟩,⟨(R u102 Z1757 102),Z6224,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7735 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4344⟩,⟨⟨(R u84 Z892 84),(R Z5465 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2189,Z6722,Z2189,Z2189⟩,Z3318,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4869,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5766 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2487,(R (R Z7000 u28 28) u92 92),Z2487,Z2487⟩,Z3719⟩,⟨⟨Z480,(R (R Z5014 u78 78) u106 106),Z480,Z480⟩,⟨(R Z1391 u92 92),Z5850,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2769,(R (R Z7449 u28 28) u92 92),Z2769,Z2769⟩,(R Z4104 u78 78)⟩,⟨⟨(R u46 Z667 46),(R Z5327 u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u36 Z1831 36),(R Z6332 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7767 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4392 u93 93)⟩,⟨⟨(R Z942 u20 20),Z5496,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,Z3388,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R Z5559 u93 93),Z1044,Z1044⟩,⟨(R (R Z2289 u100 100) u106 106),Z6852,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3506⟩,⟨⟨(R u71 Z322 71),(R Z4935 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1219 84),(R Z5786 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2556,Z7124,Z2556,Z2556⟩,Z3837⟩,⟨⟨Z546,(R Z5042 u78 78),Z546,Z546⟩,⟨Z1584,Z5964,Z1584,Z1584⟩,⟨Z2848,Z7533,Z2848,Z2848⟩,Z4240⟩,⟨⟨Z780,(R (R Z5381 u106 106) u127 127),Z780,Z780⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z6496 u28 28) u92 92),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z3071,(R (R Z7823 u99 99) u104 104),Z3071,Z3071⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4798 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5608 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2346 u110 110),Z6897,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3564⟩,⟨⟨(R u71 Z361 71),(R (R Z4956 u78 78) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R Z5810 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7253 u28 28) u92 92),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3885⟩,⟨⟨Z579,Z5206,Z579,Z579⟩,⟨(R Z1654 u92 92),Z6146,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u52 Z2885 52),(R (R Z7646 u28 28) u92 92),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4291⟩,⟨⟨(R u65 Z843 65),(R Z5424 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z2048 36),Z6600,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u126 (R Z3210 u110 110) 126),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4835,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5642 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2428,Z6955,Z2428,Z2428⟩,Z3613⟩,⟨⟨(R u65 Z427 65),(R (R Z4981 u78 78) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,Z5835,Z1341,Z1341⟩,⟨Z2719,(R Z7363 u99 99),Z2719,Z2719⟩,(R Z4071 u78 78)⟩,⟨⟨Z623,(R Z5302 u127 127),Z623,Z623⟩,⟨(R u36 Z1819 36),Z6248,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2953 121),(R (R Z7740 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4352⟩,⟨⟨(R u84 Z902 84),(R Z5470 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2210,(R (R Z6754 u28 28) u92 92),Z2210,Z2210⟩,Z3326,Z4663⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4884,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1171 71),(R Z5770 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2503 u110 110),Z7037,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3756⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5018 u78 78) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1464,Z5855,Z1464,Z1464⟩,⟨(R u126 Z2803 126),(R Z7468 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4111 u78 78)⟩,⟨⟨(R u7 Z710 7),(R Z5335 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1836 36),Z6404,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u57 Z3019 57),Z7775,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4400 u93 93)⟩,⟨⟨(R u84 Z948 84),(R Z5505 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z2250 36),(R Z6822 u99 99),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3427,(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4779,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),(R Z5566 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6858 u104 104),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3522⟩,⟨⟨(R u71 Z329 71),(R (R Z4942 u78 78) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1225 84),Z5791,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2607 u116 116),(R (R (R Z7132 u28 28) u92 92) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3859⟩,⟨⟨Z551,(R (R Z5046 u78 78) u127 127),Z551,Z551⟩,⟨(R (R Z1604 u79 79) u127 127),Z5984,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2857,(R (R (R Z7590 u28 28) u92 92) u99 99),Z2857,Z2857⟩,(R Z4252 u127 127)⟩,⟨⟨Z803,Z5397,Z803,Z803⟩,⟨Z1977,(R (R Z6536 u28 28) u92 92),Z1977,Z1977⟩,(R Z3120 u92 92),Z4464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4807,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5612 u106 106),Z1105,Z1105⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6922 u28 28) u92 92),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3572⟩,⟨⟨(R u71 Z366 71),(R Z4963 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5817,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2664 u99 99) u116 116),Z7296,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3988⟩,⟨⟨Z587,(R Z5222 u93 93),Z587,Z587⟩,⟨(R u1 Z1672 1),Z6188,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2927 u104 104) u116 116),Z7659,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5429 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2099 57),(R Z6652 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3234 u61 61) u64 64),Z4616⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4861 u106 106),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1141 7),(R Z5754 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6981,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3617⟩,⟨⟨Z436,(R Z4985 u78 78),Z436,Z436⟩,⟨(R Z1364 u28 28),Z5839,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7369,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4087 u78 78)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5310,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u36 Z1823 36),(R Z6268 u99 99),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2957 121),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4364⟩,⟨⟨(R u84 Z906 84),Z5479,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2222,Z6767,Z2222,Z2222⟩,Z3353,Z4683⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z4888 u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1182,(R Z5774 u106 106),Z1182,Z1182⟩,⟨(R u57 Z2509 57),Z7056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3801⟩,⟨⟨Z514,(R Z5026 u78 78),Z514,Z514⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5859 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7476,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z4116 u78 78)⟩,⟨⟨(R u7 Z720 7),(R Z5342 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1888,Z6428,Z1888,Z1888⟩,⟨(R u57 Z3029 57),(R Z7779 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4411 u93 93)⟩,⟨⟨(R u84 Z997 84),(R Z5513 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2254,Z6830,Z2254,Z2254⟩,Z3443,(R (R Z4737 u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4745 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z5543 u93 93) u106 106),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u36 Z2260 36),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3470⟩,⟨⟨(R u7 Z306 7),Z4899,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),(R Z5779 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2541 121),Z7070,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3818⟩,⟨⟨Z529,(R (R Z5035 u78 78) u127 127),Z529,Z529⟩,⟨(R (R Z1547 u78 78) u93 93),Z5864,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2825,Z7508,Z2825,Z2825⟩,(R Z4199 u93 93)⟩,⟨⟨Z764,(R Z5374 u106 106),Z764,Z764⟩,⟨(R u102 Z1903 102),(R (R Z6456 u28 28) u92 92),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z3034 57),Z7791,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4790,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5578 u93 93),Z1076,Z1076⟩,⟨Z2310,Z6871,Z2310,Z2310⟩,Z3530⟩,⟨⟨(R u7 Z337 7),(R Z4947 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z5797,Z1235,Z1235⟩,⟨Z2613,Z7173,Z2613,Z2613⟩,Z3868⟩,⟨⟨Z561,(R Z5052 u78 78),Z561,Z561⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6008,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2873 u127 127),Z7602,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4275 u106 106)⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z5407 u127 127),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u7 Z1996 7),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3195 126),(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4818 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,Z5632,Z1116,Z1116⟩,⟨Z2402,Z6934,Z2402,Z2402⟩,Z3591⟩,⟨⟨(R u1 Z392 1),(R (R Z4971 u78 78) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1320,Z5826,Z1320,Z1320⟩,⟨(R u52 Z2671 52),Z7314,(R u52 Z2671 52),(R u52 Z2671 52)⟩,(R Z4057 u78 78)⟩,⟨⟨(R Z597 u92 92),Z5244,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1704 65),Z6212,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2941 57),Z7731,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4332 u106 106)⟩,⟨⟨Z882,Z5441,Z882,Z882⟩,⟨(R u121 Z2128 121),(R Z6688 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3304 126),Z4640⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4866 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5761 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2461,(R (R (R Z6994 u28 28) u92 92) u99 99),Z2461,Z2461⟩,Z3665⟩,⟨⟨Z459,(R (R Z4990 u78 78) u127 127),Z459,Z459⟩,⟨(R Z1388 u92 92),(R Z5846 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2758,(R (R Z7444 u28 28) u92 92),Z2758,Z2758⟩,(R Z4099 u78 78)⟩,⟨⟨(R u46 Z661 46),Z5319,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6304,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u121 Z2962 121),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4384 u93 93) u106 106)⟩,⟨⟨Z917,Z5488,Z917,Z917⟩,⟨(R Z2239 u99 99),Z6806,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3384,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4749 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z5549 u93 93) u106 106),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2275,(R Z6849 u99 99),Z2275,Z2275⟩,Z3501⟩,⟨⟨(R u7 Z317 7),(R Z4930 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R Z5783 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2548 121),(R Z7075 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3825⟩,⟨⟨Z543,(R Z5039 u78 78),Z543,Z543⟩,⟨Z1560,(R Z5871 u127 127),Z1560,Z1560⟩,⟨Z2834,Z7518,Z2834,Z2834⟩,Z4224⟩,⟨⟨Z775,(R Z5378 u106 106),Z775,Z775⟩,⟨Z1923,(R Z6476 u104 104),Z1923,Z1923⟩,⟨(R u121 Z3058 121),(R Z7799 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5584 u93 93),Z1088,Z1088⟩,⟨(R Z2342 u110 110),(R (R Z6891 u28 28) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3547⟩,⟨⟨(R u7 Z342 7),(R (R Z4951 u78 78) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1250 57),Z5804,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u52 Z2621 52),(R (R Z7249 u28 28) u92 92),(R u52 Z2621 52),(R u52 Z2621 52)⟩,Z3882⟩,⟨⟨Z574,(R Z5198 u106 106),Z574,Z574⟩,⟨Z1646,(R (R Z6064 u28 28) u92 92),Z1646,Z1646⟩,⟨(R Z2877 u127 127),Z7634,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4283⟩,⟨⟨(R u1 Z817 1),(R (R Z5421 u93 93) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2023 71),Z6580,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3203 126),(R Z4580 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,Z5638,Z1126,Z1126⟩,⟨Z2418,Z6942,Z2418,Z2418⟩,Z3608⟩,⟨⟨(R u65 Z421 65),(R (R Z4976 u78 78) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u92 92),(R Z5831 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u52 (R u36 Z2678 36) 52),(R (R Z7353 u28 28) u92 92),(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,(R Z4064 u78 78)⟩,⟨⟨Z615,Z5287,Z615,Z615⟩,⟨(R (R Z1762 u100 100) u106 106),Z6232,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u121 Z2950 121),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4345⟩,⟨⟨(R u84 Z894 84),(R Z5466 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2196,(R (R Z6738 u28 28) u92 92),Z2196,Z2196⟩,Z3320,Z4649⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4874,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5767 u106 106) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2499,Z7001,Z2499,Z2499⟩,Z3722⟩,⟨⟨(R Z487 u78 78),(R (R Z5015 u78 78) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1392 u92 92),(R Z5851 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2770,(R (R Z7452 u28 28) u92 92),Z2770,Z2770⟩,(R Z4107 u78 78)⟩,⟨⟨(R u46 Z670 46),(R (R Z5330 u93 93) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u36 Z1833 36),Z6340,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7769 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4396 u93 93)⟩,⟨⟨Z943,Z5497,Z943,Z943⟩,⟨(R u36 Z2244 36),Z6817,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3412,(R Z4720 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4771,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R Z5561 u93 93),Z1046,Z1046⟩,⟨(R (R Z2290 u100 100) u106 106),Z6853,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,Z3517⟩,⟨⟨(R u71 Z325 71),(R Z4937 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1220 84),(R (R Z5787 u106 106) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2560,(R (R Z7128 u28 28) u92 92),Z2560,Z2560⟩,Z3840⟩,⟨⟨Z547,(R Z5043 u78 78),Z547,Z547⟩,⟨(R (R Z1600 u79 79) u93 93),Z5968,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2852,(R Z7571 u99 99),Z2852,Z2852⟩,Z4241⟩,⟨⟨Z783,Z5391,Z783,Z783⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6512,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4456⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4799 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5609 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2347,Z6901,Z2347,Z2347⟩,Z3566⟩,⟨⟨(R u71 Z362 71),(R Z4959 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),Z5814,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2661 u116 116),(R (R Z7256 u28 28) u92 92),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3886⟩,⟨⟨Z581,(R Z5212 u106 106),Z581,Z581⟩,⟨(R Z1655 u92 92),Z6168,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2888,(R (R Z7648 u28 28) u92 92),Z2888,Z2888⟩,Z4296⟩,⟨⟨(R u65 Z845 65),(R Z5425 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2083,(R Z6632 u99 99),Z2083,Z2083⟩,Z3231,(R (R Z4587 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4837 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1135 7),(R Z5646 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2429,(R (R Z6972 u28 28) u92 92),Z2429,Z2429⟩,Z3614⟩,⟨⟨(R u65 Z428 65),(R Z4982 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5836 u127 127),Z1358,Z1358⟩,⟨Z2735,Z7364,Z2735,Z2735⟩,(R Z4072 u78 78)⟩,⟨⟨Z625,Z5304,Z625,Z625⟩,⟨(R u36 Z1820 36),Z6252,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2954 121),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4356⟩,⟨⟨(R u84 Z903 84),(R Z5471 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2212,Z6756,Z2212,Z2212⟩,Z3333,Z4664⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4885,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1172 71),(R Z5771 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z7043 u28 28) u92 92),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3757⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5019 u78 78) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5856 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7469 u99 99) u104 104),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,(R Z4112 u78 78)⟩,⟨⟨(R u7 Z714 7),(R Z5336 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R (R Z6412 u28 28) u92 92),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u57 Z3020 57),(R Z7776 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4404 u93 93)⟩,⟨⟨(R u84 Z950 84),(R Z5507 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z2251 36),Z6823,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3428,(R Z4734 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4783 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,(R Z5573 u93 93),Z1072,Z1072⟩,⟨Z2295,Z6859,Z2295,Z2295⟩,Z3524⟩,⟨⟨(R u71 Z332 71),(R Z4943 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1226 84),Z5793,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2608 u116 116),(R (R Z7133 u28 28) u92 92),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3860⟩,⟨⟨Z553,(R Z5047 u78 78),Z553,Z553⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5988,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2858,(R (R Z7591 u28 28) u92 92),Z2858,Z2858⟩,Z4255⟩,⟨⟨Z804,Z5398,Z804,Z804⟩,⟨(R u7 Z1984 7),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3121 u92 92) u116 116),(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4810,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R Z5614 u106 106),Z1107,Z1107⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6923,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3574⟩,⟨⟨(R u71 Z368 71),(R Z4964 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5818,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2665 u99 99),(R (R Z7297 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4011 u106 106)⟩,⟨⟨Z590,(R Z5227 u93 93),Z590,Z590⟩,⟨(R u65 Z1692 65),Z6192,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2928 u104 104),(R Z7672 u99 99),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R Z4315 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5433 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2121 121),(R Z6656 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3235 u61 61) u64 64),Z4624⟩⟩,⟨⟨⟨Z194,(R Z4862 u106 106),Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5755 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6982 u28 28) u92 92),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3619⟩,⟨⟨Z440,(R Z4986 u78 78),Z440,Z440⟩,⟨(R Z1365 u28 28),Z5840,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7377 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4091 u78 78)⟩,⟨⟨Z653,(R Z5311 u127 127),Z653,Z653⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6272,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u121 Z2958 121),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4368 u127 127)⟩,⟨⟨Z908,(R Z5480 u127 127),Z908,Z908⟩,⟨Z2228,Z6770,Z2228,Z2228⟩,Z3372,Z4688⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4889,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1184,(R Z5775 u106 106),Z1184,Z1184⟩,⟨(R u57 Z2512 57),(R (R Z7058 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3803⟩,⟨⟨Z515,(R Z5027 u78 78),Z515,Z515⟩,⟨(R Z1473 u61 61),Z5860,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2813 126),Z7478,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4119 u78 78) u127 127)⟩,⟨⟨(R u7 Z722 7),Z5344,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1893 u38 38),(R Z6432 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3030 57),(R Z7781 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4412 u93 93)⟩,⟨⟨(R u84 Z999 84),(R Z5515 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z2256 36),(R (R Z6839 u28 28) u92 92),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3446,(R Z4738 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21486 ok21486)
