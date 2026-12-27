import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s36211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 57349) (lf 57349)) (node (lf 6375596059) (lf 864776894657495068) (lf 6375596059) (lf 6375596059)) (node (lf 106115557105825) (lf 954865382295502906) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616103) (lf 8191029983444245594120) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187977) (lf 3441021) (lf 1187977) (lf 1187977)) (node (lf 94569074278532) (lf 139646432870440) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 9371981933915436531796) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 828750301761896460) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 94567328940076) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 8043618180232095678508) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995510293) (lf 1103469879568367636) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114579134) (lf 8560289131788860375062) (lf 17114579134) (lf 17114579134))) (node (node (lf 828750302433935496) (lf 116557561380948) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16644571321) (lf 123159932780596) (lf 16644571321) (lf 16644571321)) (node (lf 6241869909) (lf 134702523875376) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 999900283486847014) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 35736342749213) (lf 9150422815860589019164) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 1035930175722520634) (lf 13624729795) (lf 13624729795)) (node (lf 1108013067185963206) (lf 7010510420318724866056) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 702640716170477700) (lf 85765531074571) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1035923583015338118) (lf 105558888153128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688330010636) (lf 1144050653250650198) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 958549) (lf 909828289194442764) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 9060515892) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 1008926174841880620) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 134702523662358) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 7969849208440028119066) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 136348502523990) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844155546) (lf 954865381221548086) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913148743045081579550) (lf 134705745166440) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178801) (lf 1044939579503476798) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454621) (lf 8486484144393913319452) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106338197510) (lf 1116998268757917760) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040041) (lf 8560262102494514708488) (lf 2040041) (lf 2040041))) (node (node (lf 1302673) (lf 94567328481320) (lf 1302673) (lf 1302673)) (node (lf 10920940892388331929608) (lf 136347495612456) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14027448519) (lf 1144050659827368056) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 7674566191972782178324) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 15032827915) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681310224) (lf 119852807667764) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 189124053770324) (lf 134702523744288) (lf 189124053770324) (lf 189124053770324)) (node (lf 3195157) (lf 7969741127546529169444) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521677) (lf 136354475335800) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823350956063) (lf 116554944118838) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212065) (lf 1103509465208782916) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522871) (lf 8191291221909447508030) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 94563771711528) (lf 15235080355) (lf 15235080355)) (node (lf 14564335813) (lf 116554944135252) (lf 14564335813) (lf 14564335813)) (node (lf 13503584176538181550126) (lf 8191020978444014092300) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473613) (lf 6711214091) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 1144050653250650152) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1103503963624030216) (lf 6107603027) (lf 6107603027)) (node (lf 958573) (lf 828753600967917590) (lf 958573) (lf 958573))) (node (node (lf 10805764233) (lf 954868679756480523) (lf 10805764233) (lf 10805764233)) (node (lf 3691405331) (lf 123158187737140) (lf 3691405331) (lf 3691405331)) (node (lf 104576584825608357357895706) (lf 1103496268921569316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473693) (lf 101166076510244) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682637) (lf 85765531172892) (lf 121506840682637) (lf 121506840682637)) (node (lf 1144019871287689374) (lf 126458870415414) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892579) (lf 1103509466953613406) (lf 1892579) (lf 1892579)) (lf 3547567)))) (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 123155771719708) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305052832) (lf 102261292974138) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 56631493189671) (lf 6493947543058389352456) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 352267) (lf 3359103) (lf 352267) (lf 352267)) (node (lf 94569074278532) (lf 15032827944) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698537163) (lf 1035947767908483158) (lf 14698537163) (lf 14698537163)) (node (lf 2007251) (lf 7674566187574735667212) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 3624304651) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580123788) (lf 864785693166534700) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726248130400518164) (lf 134702523645972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227907) (lf 7010483408616565243930) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320429704) (lf 116554944118795) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11585104751532957909034) (lf 1144034160575987764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820701) (lf 1103500667773452336) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 8191210143922015158310) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 1297071879269629968) (lf 9150449837458353291292) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15235375299) (lf 9372062984415078187066) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 747672312316477448) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 139275) (lf 85770967367708) (lf 139275) (lf 139275)) (node (lf 26940786663461) (lf 1035933474257109032) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 1144037465285181530) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 6051225691885624573972) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 136348502523956) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 1117015864433901612) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 1103490770423824406) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 8560027928508030550048) (lf 3326217) (lf 3326217))) (node (node (lf 120409073901723) (lf 123159932780555) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 102261292744758) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862863) (lf 1103490773108179006) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309873) (lf 972886383511928902) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624773776) (lf 1035951070067343388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15503843527) (lf 8486484164185122619456) (lf 15503843527) (lf 15503843527)) (node (lf 1654954) (lf 5903624713299868942348) (lf 1654954) (lf 1654954))) (node (node (lf 1433739) (lf 3624206347) (lf 1433739) (lf 1433739)) (node (lf 10994466657705893576714) (lf 1035947767908483112) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972615) (lf 9372063008604333998182) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 828752501322055700) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832446984211) (lf 136348502523958) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751766673) (lf 139646432886836) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885013) (lf 1103496268653133856) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 7010528450110397169700) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875768844) (lf 139653010145291) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 69823216672799) (lf 119852807929910) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890896033) (lf 1103500669249847366) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473723) (lf 1044939574537420862) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 1035922479140667432) (lf 1351717) (lf 1351717)) (node (lf 14564237449) (lf 1008926177526235220) (lf 14564237449) (lf 14564237449)) (node (lf 1704112) (lf 5903651734897633214476) (lf 1704112) (lf 1704112))) (node (node (lf 5435957257) (lf 126453166161960) (lf 5435957257) (lf 5435957257)) (node (lf 59926672416805) (lf 954857684640104492) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839151171) (lf 1103472078054785036) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 891813891356016662) (lf 2007229) (lf 2007229))) (node (node (lf 14563860617) (lf 123158188318784) (lf 14563860617) (lf 14563860617)) (node (lf 29140480991253) (lf 981901273039798324) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610379350171) (lf 134701181157412) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211553) (lf 8560262117887677497380) (lf 3211553) (lf 3211553))) (node (node (lf 8117288054694580748428) (lf 981870486713860124) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 136347495727158) (lf 1581121) (lf 1581121)) (node (lf 1859747) (lf 5682227753418909384712) (lf 1859747) (lf 1859747)) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3490133) (lf 548875) (lf 548875)) (node (lf 10671579287) (lf 1144000075715215388) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1008926175781404730) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 6125057697579801018376) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1400971) (lf 3506559) (lf 1400971) (lf 1400971)) (node (lf 56628540153895) (lf 139646432886824) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436432397) (lf 126458870415446) (lf 5436432397) (lf 5436432397)) (node (lf 2023603) (lf 8560027917512914272268) (lf 2023603) (lf 2023603))) (node (node (lf 5570224147) (lf 116553870114827) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 8486457131592242069548) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 1103496267847827476) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 7969714100451206758426) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 1117009265149542484) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559979) (lf 139653010145332) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853149) (lf 134702926594110) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 8191327237512327004198) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 12953329823) (lf 9150539909450900865052) (lf 12953329823) (lf 12953329823)) (node (lf 6778691653) (lf 954868680830386240) (lf 6778691653) (lf 6778691653)) (node (lf 66527500754985) (lf 855785093397463048) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253963) (lf 123155771523083) (lf 253963) (lf 253963)) (node (lf 57727649128487) (lf 123159530078248) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449747535) (lf 9150621008329054142554) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 7231817312605183361044) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 139646432870411) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450033) (lf 1144008871808630828) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 134700241633302) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 7674593220167616217120) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539944263818) (lf 1035947767908483083) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 981890277923356726) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621479630) (lf 1103503967247908926) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424565) (lf 972891881070067792) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 1144000075715608604) (lf 2886000675) (lf 2886000675)) (node (lf 15637995717) (lf 1117015865776078912) (lf 15637995717) (lf 15637995717)) (node (lf 7315693613) (lf 6493920523659648335884) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 116553870016523) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 126458870415400) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712335) (lf 1103469878763061256) (lf 1712335) (lf 1712335)) (node (lf 1121531563521933528) (lf 7674584206371291693076) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10256777044239291965446) (lf 954865381221548043) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 864788446912544912) (lf 123157785034804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1843417) (lf 747687706351681572) (lf 1843417) (lf 1843417)) (node (lf 3162395) (lf 7969786163542802956324) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 136348770959460) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691405471) (lf 136347495612470) (lf 106115691405471) (lf 106115691405471)) (node (lf 1013431976714698912) (lf 1103509465611436106) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277119) (lf 8191327260602071187536) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 29140078370853) (lf 102258474123304) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638077577) (lf 123159530209364) (lf 15638077577) (lf 15638077577)) (node (lf 974947) (lf 7010456379322219577356) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 94561490010123) (lf 9731940489) (lf 9731940489)) (node (lf 11068532857727317475340) (lf 94564711301164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 1103486371706159116) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 7305766419586253045782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14563942549) (lf 105562176782400) (lf 14563942549) (lf 14563942549)) (node (lf 1387172460461588500) (lf 1117009263874179124) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 1103486373450989606) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359011) (lf 7969786164642314584102) (lf 3359011) (lf 3359011))) (node (node (lf 8117414157133615890572) (lf 1116978477548240924) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926222913568) (lf 7822284280641524072506) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076773038304280644) (lf 8559919828922833928200) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 85768618295324) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 123157785378874) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288167) (lf 8560027915313891016712) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 80999653353768227677749252) (lf 774704900767711243) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811084653856798556166) (lf 102261292744744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241787917) (lf 136347495727190) (lf 6241787917) (lf 6241787917)) (node (lf 1108019663920054450) (lf 7453250294686092181516) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 15032811527) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 94564711579692) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 134700107415572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 828753601236353050) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897477251082) (lf 15033524310) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911276699) (lf 1117019159478976564) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 134704134553680) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 8191246178216592326704) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 1035913683047989276) (lf 12953329821) (lf 12953329821)) (node (lf 14295801989) (lf 981890277923536960) (lf 14295801989) (lf 14295801989)) (node (lf 1621361843598295080) (lf 8191246156226359771144) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 647215) (lf 1116978477548142603) (lf 647215) (lf 647215)) (node (lf 57727112224777) (lf 1144030862041055272) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 136354475212900) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 6125039689778361270292) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 9060401206) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416572945) (lf 102258474139700) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777753) (lf 1103489671180615706) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 8560145022098342395936) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 15033491556) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 1116998268757737526) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621381278) (lf 1103496271069052996) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359031) (lf 8191246185913173721150) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 94561624227880) (lf 12013838499) (lf 12013838499)) (node (lf 14027382921) (lf 1144019866924908608) (lf 14027382921) (lf 14027382921)) (node (lf 1648386740300070958) (lf 7305577262904345001996) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 7600842271574581133446) (lf 15032713223) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550791339) (lf 136347495727144) (lf 12550791339) (lf 12550791339)) (node (lf 1712273) (lf 1103489669972656136) (lf 1712273) (lf 1712273)) (node (lf 1040507) (lf 8560081965106489327636) (lf 1040507) (lf 1040507))) (node (node (lf 10805764245) (lf 102263910334522) (lf 10805764245) (lf 10805764245)) (node (lf 3557187619) (lf 1144016568389681204) (lf 3557187619) (lf 3557187619)) (node (lf 52233044189267) (lf 1103486373316771876) (lf 52233044189267) (lf 52233044189267)) (node (lf 3326235) (lf 891813892295540772) (lf 3326235) (lf 3326235))) (node (node (lf 88521223348365) (lf 1144040757645852683) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551866543) (lf 1035947767908483126) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913040483) (lf 134704133947472) (lf 6913040483) (lf 6913040483)) (lf 3408193))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 55528894341157) (lf 15032811560) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044949476048404616) (lf 1035944469373681748) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1007699) (lf 7674539165976971395084) (lf 1007699) (lf 1007699))) (node (node (lf 10805715081) (lf 981879282806915083) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 954857684640120876) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995625029) (lf 1103496267310956556) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310257855) (lf 8191246163922941165590) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416458889) (lf 1035933474257109003) (lf 12416458889) (lf 12416458889)) (node (lf 11437512784544503578646) (lf 6711590964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253801626) (lf 1103496269055787046) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 9150359765465805717532) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 864793389747929146) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304034852) (lf 6124985639985762959368) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 954848888547082268) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 9150539925943575281722) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 5903651732698609958920) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 11544076450) (lf 116553870131240) (lf 11544076450) (lf 11544076450)) (node (lf 6107553867) (lf 9372062998708729348180) (lf 6107553867) (lf 6107553867)) (node (lf 111830139851395718072385586) (lf 7010483400919983849484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 1035922479140667403) (lf 14027202705) (lf 14027202705)) (node (lf 103915728511117) (lf 837764095402262572) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632900) (lf 1103472078591655956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3162371) (lf 6051252716781923729434) (lf 3162371) (lf 3162371))) (node (node (lf 972865490509791368) (lf 981901273039798283) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1531963) (lf 119853479051316) (lf 1531963) (lf 1531963)) (node (lf 761947) (lf 1103486374122078256) (lf 761947) (lf 761947)) (node (lf 3326247) (lf 1044936279760633894) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 35736342732817) (lf 9371783744745506291740) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161600707) (lf 1116994970223149114) (lf 14161600707) (lf 14161600707)) (node (lf 1108013067185963174) (lf 7305658325498614562824) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 774698310208405636) (lf 837755296490422283) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 126455045701766) (lf 981890277923356712) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124504285802479628) (lf 123159932862554) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 958517) (lf 936849886958714892) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 6711312395) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 981879283478380588) (lf 7449600047) (lf 7449600047)) (node (lf 65427317923927) (lf 101165137092630) (lf 65427317923927) (lf 65427317923927)) (node (lf 3227913) (lf 8191210137324945391642) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 136347495612427) (lf 120407060603027) (lf 120407060603027)) (node (lf 846779546229620890) (lf 102260353220662) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913288357382577569822) (lf 127555697860712) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211569) (lf 909834889216999492) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 12953329809) (lf 9150566931048665137180) (lf 12953329809) (lf 12953329809)) (node (lf 12027736550504384708614) (lf 1144019866924793920) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15235375275) (lf 1044909887723470856) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433745) (lf 3489988615) (lf 1433745) (lf 1433745)) (node (lf 10920940892388331913224) (lf 139646433148968) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14966989007) (lf 1117019159478976612) (lf 14966989007) (lf 14966989007)) (node (lf 17114783975) (lf 7969714097152671875092) (lf 17114783975) (lf 17114783975))) (node (node (lf 954848892909928580) (lf 9060515894) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751783085) (lf 15032827956) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272277) (lf 1103486373048336416) (lf 15101272277) (lf 15101272277)) (node (lf 3227925) (lf 8560036937906308562980) (lf 3227925) (lf 3227925))) (node (node (lf 10477894764999764770828) (lf 136354475212811) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 34638576148527) (lf 1035944469373550646) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179345) (lf 134703328641092) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 8191327250706466537534) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3473779) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 981879282806915112) (lf 12013887651) (lf 12013887651)) (node (lf 15638077637) (lf 1035944469373567060) (lf 15638077637) (lf 15638077637)) (node (lf 15638077617) (lf 8559955859918876213260) (lf 15638077617) (lf 15638077617))) (node (node (lf 5435957261) (lf 9328951336) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 94561624293420) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 1103509461182251016) (lf 5704933443) (lf 5704933443)) (node (lf 893021) (lf 7010510428015306260502) (lf 893021) (lf 893021))) (node (node (lf 12416458903) (lf 105562176667712) (lf 12416458903) (lf 12416458903)) (node (lf 3959840787) (lf 105559827677236) (lf 3959840787) (lf 3959840787)) (node (lf 104576584816600607743361050) (lf 1103500666968145956) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3490077) (lf 8560145024297365651492) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 864776894657396764) (lf 103914386137229) (lf 103914386137229)) (node (lf 9371810785588751483038) (lf 136354475212854) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007363) (lf 134705073471582) (lf 15504007363) (lf 15504007363)) (lf 3178821)))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 10805829783) (lf 85768618278940) (lf 10805829783) (lf 10805829783)) (node (lf 869298094524989600) (lf 1035930175722405946) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029808136231) (lf 6125039683181291503624) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 11544076420) (lf 6711328808) (lf 11544076420) (lf 11544076420)) (node (lf 14698504387) (lf 1117012562409111638) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 7969714092754625363980) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 102258474123275) (lf 1812111379) (lf 1812111379)) (node (lf 846771849111306380) (lf 9150449846254446313516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530437) (lf 1103486372243030036) (lf 119311307530437) (lf 119311307530437)) (node (lf 3252619) (lf 7231844337501482516506) (lf 3252619) (lf 3252619))) (node (node (lf 972878685320413320) (lf 1035944469373550603) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11585104751532957909018) (lf 15033204788) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761885) (lf 1103503966308384816) (lf 761885) (lf 761885)) (node (lf 3162411) (lf 8560145025396877279270) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 10805829789) (lf 9371810766343270563868) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 954868679890862144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 828759097586614280) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 85767678558219) (lf 253969) (lf 253969)) (node (lf 22542605918217) (lf 1116998268757737512) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 1035947767908565082) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 6125012668180596998164) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190509573) (lf 136347495333899) (lf 46731190509573) (lf 46731190509573)) (node (lf 11745452199) (lf 1144037462198173740) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 1103496267982045206) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 6494001599448057430048) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 123159933182042) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107357) (lf 1116994970222805046) (lf 12685107357) (lf 12685107357)) (node (lf 140202833862815) (lf 1103492972131467326) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326257) (lf 999907981276201030) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 1117015863360159772) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 9150566950839874437184) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15168258218) (lf 6051198665889813790732) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695883) (lf 102258474024971) (lf 1695883) (lf 1695883)) (node (lf 10994520702000933650442) (lf 1117012562409111592) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 16443179131) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583256) (lf 7231862348601457147924) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 47832447049751) (lf 139647037456438) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460909) (lf 864793387331960884) (lf 12953460909) (lf 12953460909)) (node (lf 1777877) (lf 1103500666699710496) (lf 1777877) (lf 1777877)) (node (lf 3277079) (lf 8560054952304818077732) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 126450683117579) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 15033090102) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622460577) (lf 1103503967784779846) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506491) (lf 8191291226307494019142) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (node (lf 29139809902627) (lf 1116987273641295912) (lf 29139809902627) (lf 29139809902627)) (node (lf 15637979273) (lf 981901273710936148) (lf 15637979273) (lf 15637979273)) (node (lf 15570960560) (lf 6051225687487578062860) (lf 15570960560) (lf 15570960560))) (node (node (lf 3288604689) (lf 136347495235595) (lf 3288604689) (lf 3288604689)) (node (lf 11068262641749675245580) (lf 94563771777068) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 738667312957390860) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 936849887629803542) (lf 1810621) (lf 1810621))) (node (node (lf 14564139159) (lf 123158187737099) (lf 14564139159) (lf 14564139159)) (node (lf 1387172460461703204) (lf 123159530078260) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733373595) (lf 101166210785318) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244321) (lf 8560289139485441769508) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939732) (lf 123155771621404) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356162593) (lf 139646433263670) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930430971941) (lf 5903588682303826657288) (lf 59930430971941) (lf 59930430971941)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 12819095707) (lf 954848888547098652) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 981886980059775034) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643271) (lf 6493992579054663139336) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1663115) (lf 3539327) (lf 1663115) (lf 1663115)) (node (lf 56628540137507) (lf 954865381221548072) (lf 56628540137507) (lf 56628540137507)) (node (lf 5033730061) (lf 136354475212886) (lf 5033730061) (lf 5033730061)) (node (lf 1859795) (lf 6494001588452941152268) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 9060401204) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 1103500665894404116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 6125057707475405668378) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 1144030862041055243) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 126450683117620) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 134703329247300) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 8560262118987189125158) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 15100813471) (lf 9371900838335818137628) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021381) (lf 8486457142587358347328) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500738601) (lf 891813890416492552) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385035) (lf 85768618082311) (lf 385035) (lf 385035)) (node (lf 57727112241161) (lf 116554944118824) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 9371981937213971415130) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 7674539170375017906196) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645553156100) (lf 102258474139659) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35737416622121) (lf 9150620983040286703660) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426780905495) (lf 1103472078994309146) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 8560036935707285307424) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539877081226) (lf 1117012562409111563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864795044787617948) (lf 123158187737142) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1008928926708908190) (lf 1103509464806129726) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 999917876880851032) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3260783) (lf 11074084997) (lf 11074084997)) (node (lf 87650737709102135901454371) (lf 9150620974244193681436) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277897) (lf 1144037463540351040) (lf 13356277897) (lf 13356277897)) (node (lf 892973) (lf 828743704692031500) (lf 892973) (lf 892973))) (node (node (lf 1433759) (lf 5771689991) (lf 1433759) (lf 1433759)) (node (lf 11611234467) (lf 136354475212840) (lf 11611234467) (lf 11611234467)) (node (lf 15101206735) (lf 1103472077786349576) (lf 15101206735) (lf 15101206735)) (node (lf 1121531563521933496) (lf 6494001592850987663380) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84023517546408279781031942) (lf 981886979388424203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 102261292744756) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 1103475378200330276) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 8560081973902582349860) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230805) (lf 139646433263627) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200686117051) (lf 139646433148982) (lf 140200686117051) (lf 140200686117051)) (node (lf 1013431976446263456) (lf 134703731294282) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309887) (lf 8560289168072744091736) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 55528357437477) (lf 105557411659816) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638143113) (lf 1035951073825439828) (lf 15638143113) (lf 15638143113)) (node (lf 974931) (lf 7231817308207136849932) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 94561624227851) (lf 10805715085) (lf 10805715085)) (node (lf 11068532859376786243596) (lf 1035922479140732972) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 1103489670241091596) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 7969849206241004863510) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416360585) (lf 105559827677195) (lf 12416360585) (lf 12416360585)) (node (lf 34638307581975) (lf 1144030862041055284) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 1103489671985922086) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 8560081975002093977638) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 1144000075715117084) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 864793388808405050) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076773038304280612) (lf 5682263782215928414216) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 1106053) (lf 1106053)) (node (lf 14966841503) (lf 1116978477548355612) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1035951072080609338) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 6272640657369000624136) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293082253) (lf 85770967089180) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952419553286) (lf 1116994970222805032) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7315529741) (lf 139646433263702) (lf 7315529741) (lf 7315529741)) (node (lf 2007157) (lf 8560054939110678544396) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 15033491508) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 1035922479141011500) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 1103472078725873686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 7305676349792728727578) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 6711590923) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 1144040757645852724) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 134704671424600) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 8191327243009885143088) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 15100813469) (lf 1116978477548617756) (lf 15100813469) (lf 15100813469)) (node (lf 116561454579844) (lf 123158187917376) (lf 116561454579844) (lf 116561454579844)) (node (lf 16712016103) (lf 8560181037701221892104) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044590002182) (lf 1116978478823964700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 57727649128457) (lf 15033090088) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 139653010145380) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 828750302298767380) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 119855827861558) (lf 10537312389) (lf 10537312389)) (node (lf 91880723694654925561987088) (lf 105557411676212) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882133) (lf 1103496268250480666) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 6494001601647080685604) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 15033204747) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211743) (lf 116554004594742) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144036915530023070) (lf 1103500669115629636) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408183) (lf 8560181067388035842110) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 15235063971) (lf 837764092583575592) (lf 15235063971) (lf 15235063971)) (node (lf 15638143175) (lf 9150620994035402981440) (lf 15638143175) (lf 15638143175)) (node (lf 1648378493358686254) (lf 7453151215494289850380) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187857) (lf 15033491496) (lf 1187857) (lf 1187857)) (node (lf 12550758563) (lf 139646433263656) (lf 12550758563) (lf 12550758563)) (node (lf 15101206673) (lf 1103490769484300296) (lf 15101206673) (lf 15101206673)) (node (lf 1007707) (lf 7674755343157132083220) (lf 1007707) (lf 1007707))) (node (node (lf 10134659209) (lf 1035930175722176523) (lf 10134659209) (lf 10134659209)) (node (lf 3557187603) (lf 954868679756480564) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 1103489671851704356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 936849888569327652) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638229) (lf 1144050653250650123) (lf 103914654638229) (lf 103914654638229)) (node (lf 140200551866527) (lf 1117012562409111606) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778806307) (lf 1103503968992739416) (lf 6778806307) (lf 6778806307)) (lf 3440961))) (node (node (node (lf 1188972292462395396) (lf 3375485) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 55528357404677) (lf 6711312424) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044953874094915720) (lf 1117009263874310228) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1007667) (lf 7969687071156861091852) (lf 1007667) (lf 1007667))) (node (node (lf 11879456905) (lf 123156845395979) (lf 11879456905) (lf 11879456905)) (node (lf 103915460059301) (lf 123156845477932) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995624981) (lf 1103500665357533196) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114775774) (lf 8560181045397803286550) (lf 17114775774) (lf 17114775774))) (node (node (lf 14563942537) (lf 1116998268757737483) (lf 14563942537) (lf 14563942537)) (node (lf 11437512780695877238806) (lf 126450683002932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 1103500667102363686) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211559) (lf 909828290939273254) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 9371720694350722990108) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 9150449853951027707962) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 6493920521460625080328) (lf 1892455) (lf 1892455)) (lf 3440973))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 85767678754844) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305118384) (lf 9371900854828492554298) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808365639) (lf 6051225685288554807304) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 106507) (lf 3506557) (lf 106507) (lf 106507)) (node (lf 94569074278532) (lf 5771804712) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500754599946) (lf 123159932780630) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023669) (lf 7231844329804901122060) (lf 2023669) (lf 2023669))) (node (node (lf 7674638256168252833928) (lf 1116987273641295883) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846773498580123812) (lf 9150422824656682041388) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726248130400632852) (lf 1103473178103300116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3187075) (lf 6125039693076896153626) (lf 3187075) (lf 3187075))) (node (node (lf 972878685320429716) (lf 123159530496084) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576115739) (lf 1035947767908483124) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869853) (lf 1103489672657010736) (lf 6241869853) (lf 6241869853)) (node (lf 3408169) (lf 101166210727974) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 10625612834976808796176) (lf 864776897073512476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 1144016568390025274) (lf 15235342531) (lf 15235342531)) (node (lf 1044962122311188646) (lf 7969741112153366380552) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 774704907479523466) (lf 864776894657298443) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 126455515504774) (lf 123158187737128) (lf 126455515504774) (lf 126455515504774)) (node (lf 12249124504285399777292) (lf 1035951074228093018) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2040053) (lf 8560181039900245147660) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 9328951348) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 9150566939844758159404) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 1103486372377247766) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 8560145018799807512602) (lf 3260681) (lf 3260681))) (node (node (lf 120409073885339) (lf 139647037456470) (lf 120409073885339) (lf 120409073885339)) (node (lf 855786745484361882) (lf 981886979388424246) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195727) (lf 16443179118) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 936856486981271620) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (node (lf 15100813457) (lf 9371927859933582409756) (lf 15100813457) (lf 15100813457)) (node (lf 12027736550504854511622) (lf 1008926176184057920) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1851594) (lf 5534689831825006821388) (lf 1851594) (lf 1851594))) (node (node (lf 1695889) (lf 3489988619) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 123159932780584) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1144040757645852772) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 6125057704176870785044) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 6711328779) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 6711328820) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930389) (lf 1103489671583268896) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 747687705479266340) (lf 3162391) (lf 3162391))) (node (node (lf 10478164982626875817996) (lf 136354475368568) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 69823216705591) (lf 1117009263874179126) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 1103492972668338246) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391803) (lf 8560262132181328658494) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 123156845396008) (lf 15235113123) (lf 15235113123)) (node (lf 14027366537) (lf 1117009263874195540) (lf 14027366537) (lf 14027366537)) (node (lf 1900752) (lf 666609718046916620) (lf 1900752) (lf 1900752))) (node (node (lf 2214731785) (lf 126452897726504) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 837764092583641132) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 1103463281961631756) (lf 5704933395) (lf 5704933395)) (node (lf 1711434936395595868) (lf 8191102048734865047574) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14563942551) (lf 105562445103168) (lf 14563942551) (lf 14563942551)) (node (lf 12550824099) (lf 1116998268757737524) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 1103503965503078436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522845) (lf 8560181053094384680996) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 954848888546983964) (lf 121506572181645) (lf 121506572181645)) (node (lf 1144019871287591070) (lf 139653010145334) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504007331) (lf 134705744560232) (lf 15504007331) (lf 15504007331)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3391829) (lf 155659) (lf 155659)) (node (lf 12819112095) (lf 1035913683047710748) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1116994970223034426) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 6493974564656153624584) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155211) (lf 3408255) (lf 1155211) (lf 1155211)) (node (lf 30239321546787) (lf 126450682740776) (lf 30239321546787) (lf 30239321546787)) (node (lf 981897982089117834) (lf 1144034160575987798) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 6125057699778824273932) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 105562176487476) (lf 5570207763) (lf 5570207763)) (node (lf 846773498580074636) (lf 1008922876306948140) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 117112149942421) (lf 1103489670777962516) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 7305631313796454940698) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957843482) (lf 126458870415412) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305051) (lf 1103509463866605616) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 855775196047982630) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3244383) (lf 1204363) (lf 1204363)) (node (lf 106113677910173) (lf 1008922875233206300) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 8043735284817523802176) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 7969786148149640167432) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 981870486713761799) (lf 385041) (lf 385041)) (node (lf 57727112241189) (lf 116554004594728) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 1117012562409193562) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 828747003763834900) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 136348770959412) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 1035922479141126188) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 1103500666028621846) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195149) (lf 828753601639006240) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 119853479051275) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559213) (lf 954868679756480566) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612367) (lf 1103496270666399806) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375413) (lf 108864000081990) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 1035913683048103964) (lf 2617548835) (lf 2617548835)) (node (lf 14027382981) (lf 123158188032064) (lf 14027382981) (lf 14027382981)) (node (lf 15168258218) (lf 6124985642184786214924) (lf 15168258218) (lf 15168258218))) (node (node (lf 1302663) (lf 105562176487464) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 1144034160575987752) (lf 102816082665643) (lf 102816082665643)) (node (lf 184723389923344) (lf 1103463281693196296) (lf 184723389923344) (lf 184723389923344)) (node (lf 1693419988130267224) (lf 7305649324896429572116) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10256632915856606773254) (lf 139646432886795) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879686289) (lf 954865381221548084) (lf 11879686289) (lf 11879686289)) (node (lf 16711885013) (lf 1103509462792863776) (lf 16711885013) (lf 16711885013)) (node (lf 3293463) (lf 828759099465662500) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 126453166162020) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251522628260181950494) (lf 6711590966) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1013431976714764496) (lf 134703462858822) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522875) (lf 8560262136579375169606) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 55528357404707) (lf 1144008871808172072) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638143185) (lf 9150566961834990714964) (lf 15638143185) (lf 15638143185)) (node (lf 15570960560) (lf 6125012663782550487052) (lf 15570960560) (lf 15570960560))) (node (node (lf 5436088337) (lf 136348770959400) (lf 5436088337) (lf 5436088337)) (node (lf 11068532859376786292772) (lf 981879282806980652) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 1103475376589717516) (lf 14295916739) (lf 14295916739)) (node (lf 16376365244) (lf 972878684648833046) (lf 16376365244) (lf 16376365244))) (node (node (lf 10805747849) (lf 123158188351552) (lf 10805747849) (lf 10805747849)) (node (lf 1387172460461703188) (lf 116554944118836) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 134702523793446) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 828755801064947750) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615939724) (lf 85768618180636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028272) (lf 1117019159478976566) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139018789) (lf 6124949611188743929864) (lf 57731139018789) (lf 57731139018789)) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 14966579355) (lf 981870486713974812) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 8486484160886587736122) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 828752500516749320) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155085) (lf 126452897726475) (lf 1155085) (lf 1155085)) (node (lf 56628540203047) (lf 102260353220648) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315529797) (lf 139653010145366) (lf 7315529797) (lf 7315529797)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 119855827861556) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 9371900847131911159852) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 972858891627593748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 6493992588950267789338) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 15033491542) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399583387) (lf 136347495727156) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 134703463465030) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 8560081977201117233194) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 123708011454623) (lf 123155771998236) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910645915652) (lf 9150539929242110165056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621353597059760168) (lf 1044936277747367944) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 647179) (lf 85768618082315) (lf 647179) (lf 647179)) (node (lf 26940786647049) (lf 1035944469373550632) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 9372063002007264231514) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 7969687075554907602964) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312403) (lf 105557411676171) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605737) (lf 9371981911925203976236) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 134702523695130) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 8560081971703559094304) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 1144034160575987723) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 105559827677238) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479582) (lf 1103490773510832196) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3506485) (lf 1044953873154637912) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 9372062967922403770396) (lf 11208532131) (lf 11208532131)) (node (lf 14564335815) (lf 1035933474257403968) (lf 14564335815) (lf 14564335815)) (node (lf 69826438291535) (lf 7010429357724455305228) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695903) (lf 9060401192) (lf 1695903) (lf 1695903)) (node (lf 12550774955) (lf 139653010145320) (lf 12550774955) (lf 12550774955)) (node (lf 1843409) (lf 134702523547656) (lf 1843409) (lf 1843409)) (node (lf 1121531563521802424) (lf 828753600833699860) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671546515) (lf 981886982677020730) (lf 10671546515) (lf 10671546515)) (node (lf 3691421747) (lf 1035930175722176564) (lf 3691421747) (lf 3691421747)) (node (lf 2040025) (lf 134702523777060) (lf 2040025) (lf 2040025)) (node (lf 3244315) (lf 855785095276511268) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186381) (lf 1117019159478976523) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117039) (lf 123159932780598) (lf 140200686117039) (lf 140200686117039)) (node (lf 1013430876934635680) (lf 1103500669920936016) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3350935))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 29139809902597) (lf 116553870114856) (lf 29139809902597) (lf 29139809902597)) (node (lf 1044953874766020804) (lf 1117015867118256212) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 974899) (lf 7305604284502109274124) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 864785690750451723) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 1116987273641361452) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1103490769752735756) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529086) (lf 8191210135125922136086) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563844233) (lf 105562445217856) (lf 14563844233) (lf 14563844233)) (node (lf 11437260579116744491030) (lf 119852807929908) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867210) (lf 1103490771497566246) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227941) (lf 855785095410728998) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 774704901304713244) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421857) (lf 8043645209526441345082) (lf 106115691421857) (lf 106115691421857)) (node (lf 107598678058756990325784612) (lf 5903624711100845686792) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843104918) (lf 1144000075715231772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 1117015865373425722) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 6494001586253917896712) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 85765396856843) (lf 95118293049477) (lf 95118293049477)) (node (lf 88859811120685952352403462) (lf 1144016568389681192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315431437) (lf 1117019159478976598) (lf 7315431437) (lf 7315431437)) (node (lf 991349) (lf 8560081960708442816524) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 15032811531) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 1116987273641639980) (lf 7449468971) (lf 7449468971)) (node (lf 48934106587207) (lf 1103473178237517846) (lf 48934106587207) (lf 48934106587207)) (node (lf 3383707) (lf 7453250302382673575962) (lf 3383707) (lf 3383707))) (node (node (lf 102815008792731) (lf 126452897726550) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221098) (lf 1144050653250650164) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364451359) (lf 118759604838488) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506477) (lf 891817192172601406) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893777) (lf 1008926173768138780) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 105559827857472) (lf 1630279) (lf 1630279)) (node (lf 1908967) (lf 891787500392595464) (lf 1908967) (lf 1908967))) (node (node (lf 1187979) (lf 1144000075715018763) (lf 1187979) (lf 1187979)) (node (lf 10920940892388331929636) (lf 6711590952) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449862223) (lf 1117019166458445926) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 7010483405318030360596) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 119852807667723) (lf 14295474325) (lf 14295474325)) (node (lf 11215841098488869093392) (lf 116553870131252) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 189121973370964) (lf 1103509462390210586) (lf 189121973370964) (lf 189121973370964)) (node (lf 3326223) (lf 828753601907441700) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 126458870685798) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 981901273039798326) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212121) (lf 972885279906660420) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424567) (lf 891817187206545470) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 864785690750451752) (lf 11476983971) (lf 11476983971)) (node (lf 14564253833) (lf 9372062987713613070400) (lf 14564253833) (lf 14564253833)) (node (lf 1648386740299874350) (lf 7674512144379207122956) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1140957193) (lf 15032713227) (lf 1140957193) (lf 1140957193)) (node (lf 6862972516324592599178) (lf 1117019159478976552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 1103492968507588616) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 828752501456273430) (lf 1007675) (lf 1007675))) (node (node (lf 12416376981) (lf 1116994970222805003) (lf 12416376981) (lf 12416376981)) (node (lf 3959873587) (lf 105558888153140) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961290) (lf 1103490771363348516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391773) (lf 999900283352629284) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682645) (lf 774704900767809564) (lf 121506840682645) (lf 121506840682645)) (node (lf 864796144299262110) (lf 1144034160575987766) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024067) (lf 1103509466550960216) (lf 6913024067) (lf 6913024067)) (lf 3473729))) (node (node (node (lf 1188972292932182022) (lf 3391869) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 55528894275589) (lf 126450682724392) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044953874766020744) (lf 1144030862041186388) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 811091) (lf 6051252709085342334988) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 94564711235591) (lf 14026940553) (lf 14026940553)) (node (lf 95119232770189) (lf 94564711317548) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1103509461450686476) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114775742) (lf 8191327228716233981974) (lf 17114775742) (lf 17114775742))) (node (node (lf 14564139169) (lf 116557292945492) (lf 14564139169) (lf 14564139169)) (node (lf 11437512784544503480342) (lf 136347495612468) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999919527894007962) (lf 1103503965637296166) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 936849888703545382) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 85765531271196) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171377) (lf 8043735281518988918842) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273482311) (lf 8559955857719852957704) (lf 57731273482311) (lf 57731273482311)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 981870486713958428) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305118368) (lf 123157785264186) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808365607) (lf 6125012661583527231496) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 221195) (lf 3539325) (lf 221195) (lf 221195)) (node (lf 11074289796) (lf 119852807667752) (lf 11074289796) (lf 11074289796)) (node (lf 13893198019) (lf 119853479051350) (lf 13893198019) (lf 13893198019)) (node (lf 2007267) (lf 7305631306099873546252) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 9060139060) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 1008911881190506540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 1103475377126588436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195139) (lf 828750302701420570) (lf 3195139) (lf 3195139))) (node (node (lf 972878684649324680) (lf 123159530528852) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576050203) (lf 1117012562409111604) (lf 34638576050203) (lf 34638576050203)) (node (lf 761941) (lf 1103490772168654896) (lf 761941) (lf 761941)) (node (lf 3457321) (lf 7305766428382346068006) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 1297054836638056464) (lf 8486367050803601473564) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161633475) (lf 9150620990736868098106) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185733798) (lf 8560036922513145774088) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 774704907278172292) (lf 954848888546885643) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1035923583015338118) (lf 105559827677224) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285802430476) (lf 1117015867520909402) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2007253) (lf 1044912086746726412) (lf 2007253) (lf 2007253))) (node (node (lf 29139004465171) (lf 126450682724363) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 123156845854764) (lf 11879702695) (lf 11879702695)) (node (lf 65426915254343) (lf 1103489670912180246) (lf 65426915254343) (lf 65426915254343)) (node (lf 3293449) (lf 828752502127362080) (lf 3293449) (lf 3293449))) (node (node (lf 102815008776339) (lf 139646433148939) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559227) (lf 123157785034806) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862875) (lf 1103489673596534846) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260721) (lf 936857586492899398) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 15101075617) (lf 123155772112924) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768159698950) (lf 981890278594658368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1851562) (lf 5682263784414951669772) (lf 1851562) (lf 1851562))) (node (node (lf 1302667) (lf 9060139048) (lf 1302667) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 119853479051304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 1144050653250650212) (lf 14966972619) (lf 14966972619)) (node (lf 13872496543863466164312) (lf 6493992585651732906004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 47830836371475) (lf 126450682740747) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953460911) (lf 136347495350324) (lf 12953460911) (lf 12953460911)) (node (lf 15101272277) (lf 1103490771094913056) (lf 15101272277) (lf 15101272277)) (node (lf 3211543) (lf 6494019616045590200356) (lf 3211543) (lf 3211543))) (node (node (lf 10478164980977407000588) (lf 139653010219134) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705567) (lf 1144030862041055286) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025113761) (lf 1103496271203270726) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 8560289153779092930622) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 94564711235624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143173) (lf 1144030862041071700) (lf 15638143173) (lf 15638143173)) (node (lf 1900720) (lf 5682272791614206427148) (lf 1900720) (lf 1900720))) (node (node (lf 3288473609) (lf 126450682626059) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 864785690750517292) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1103469879031496716) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 855785094336987158) (lf 2007261) (lf 2007261))) (node (node (lf 12416376969) (lf 981890277923356683) (lf 12416376969) (lf 12416376969)) (node (lf 12550824083) (lf 116554004594740) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 1103509463061299236) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178785) (lf 8560199067492894195748) (lf 3178785) (lf 3178785))) (node (node (lf 6936696433977169445004) (lf 85767678656540) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1144019321196232862) (lf 126450683117622) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859779) (lf 5460866824533992112136) (lf 1859779) (lf 1859779)) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3424597) (lf 286731) (lf 286731)) (node (lf 14966595743) (lf 1116978477548339228) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 1144016568389910586) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 8560009900915381501960) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 56628003282983) (lf 136347495350312) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436432453) (lf 15033204822) (lf 5436432453) (lf 5436432453)) (node (lf 2023635) (lf 828752500785184780) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 105557411659787) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 954857685714108460) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 1103492969312894996) (lf 119311307415701) (lf 119311307415701)) (node (lf 3285391) (lf 7674566195271317061658) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 1117009263874179083) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104749883086422042) (lf 136354475212852) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853205) (lf 134701986463792) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 8191246172719034187814) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 123705863954589) (lf 954848889621086236) (lf 123705863954589) (lf 123705863954589)) (node (lf 6778560579) (lf 1008922877649125440) (lf 6778560579) (lf 6778560579)) (node (lf 57731273498665) (lf 8560081958509419560968) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647185) (lf 981870486713761803) (lf 647185) (lf 647185)) (node (lf 26940786663433) (lf 981901273039798312) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 1144034160576069722) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 7010456383720266088468) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 139647037456436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226791) (lf 1116987273641754668) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 1103509462121775126) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 7010510433512864399392) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 119856096378970) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 105558888153142) (lf 12953559197) (lf 12953559197)) (node (lf 140202699612319) (lf 1103500668712976446) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391797) (lf 936859785516154954) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 1116978477548732444) (lf 2885984291) (lf 2885984291)) (node (lf 14564253893) (lf 1035951072483262528) (lf 14564253893) (lf 14564253893)) (node (lf 893029) (lf 6272559594774731063308) (lf 893029) (lf 893029))) (node (node (lf 1433735) (lf 105557411561483) (lf 1433735) (lf 1433735)) (node (lf 11745468587) (lf 15033204776) (lf 11745468587) (lf 11745468587)) (node (lf 15101206735) (lf 1103464381204840456) (lf 15101206735) (lf 15101206735)) (node (lf 136904835801273) (lf 7453223277486374420500) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777031044682629126) (lf 864793387331960843) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953460881) (lf 981886979388424244) (lf 12953460881) (lf 12953460881)) (node (lf 16711950553) (lf 1103473179177041956) (lf 16711950553) (lf 16711950553)) (node (lf 3326231) (lf 7010555471708161441828) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 136347495727115) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 126450683002934) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013431976714764448) (lf 1103496271471706186) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244351) (lf 8560289158177139441734) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 55528894275619) (lf 3624304680) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564335753) (lf 9371927890719907987540) (lf 14564335753) (lf 14564335753)) (node (lf 1007735) (lf 828747003226963980) (lf 1007735) (lf 1007735))) (node (node (lf 5436219409) (lf 139646432772107) (lf 5436219409) (lf 5436219409)) (node (lf 11068532859376786292748) (lf 123156845461548) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916691) (lf 134702523580428) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 999900282413105174) (lf 2089087) (lf 2089087))) (node (node (lf 12416458901) (lf 105559827677191) (lf 12416458901) (lf 12416458901)) (node (lf 11363716796102272647188) (lf 1035944469373550644) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 101166210834470) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326241) (lf 828759099599880230) (lf 3326241) (lf 3326241))) (node (node (lf 8117414155484147122316) (lf 1035913683047612444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926223028256) (lf 1144050653250650166) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930162274341) (lf 6493884492663606050824) (lf 59930162274341) (lf 59930162274341)) (lf 3293511)))) (node (node (node (node (lf 548899) (lf 3408215) (lf 548899) (lf 548899)) (node (lf 12819095703) (lf 123155771736092) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 9150566947541339553850) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288199) (lf 7969732104954111623176) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3020136461) (lf 85764591550475) (lf 3020136461) (lf 3020136461)) (node (lf 88858040197222780681601030) (lf 123157785034792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383245) (lf 126450683117654) (lf 5436383245) (lf 5436383245)) (node (lf 1728691) (lf 8560036924712169029644) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 119852807651339) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 123156845740076) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 1103503964429336596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 6272640667264605274138) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 15033090059) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 139646433263668) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 134703731900490) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 1044936280431722544) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 10805813393) (lf 85768618557468) (lf 10805813393) (lf 10805813393)) (node (lf 14295802051) (lf 9371900858127027437632) (lf 14295802051) (lf 14295802051)) (node (lf 1621361843598311464) (lf 8560145008904202862600) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 647199) (lf 1035913683047514123) (lf 647199) (lf 647199)) (node (lf 57727649128485) (lf 1117009263874179112) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 126458870415460) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 6051252713483388846100) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408787) (lf 116553870131211) (lf 14295408787) (lf 14295408787)) (node (lf 35737416605713) (lf 9372062976718496792620) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038389123694614) (lf 1103486372645683226) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3244303) (lf 8191210140623480274976) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 15033204743) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 1035933474257109046) (lf 35738356244535) (lf 35738356244535)) (node (lf 9371954918371161129118) (lf 1103492972534120516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522869) (lf 7969885257028256448574) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 94561490010152) (lf 11476967587) (lf 11476967587)) (node (lf 15638077639) (lf 1116998268758032448) (lf 15638077639) (lf 15638077639)) (node (lf 69826438291503) (lf 7231790286609372577804) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695919) (lf 119852807553035) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 126450683117608) (lf 102816082649251) (lf 102816082649251)) (node (lf 15101206673) (lf 1103486371437723656) (lf 15101206673) (lf 15101206673)) (node (lf 1121530463204868280) (lf 8560036929110215540756) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 86871553228934) (lf 102261292744715) (lf 86871553228934) (lf 86871553228934)) (node (lf 3959857203) (lf 1116994970222805044) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 101166076616740) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 882806693040783396) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 1117019160754192486) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117023) (lf 119853479051318) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859683) (lf 1103503968455868496) (lf 1859683) (lf 1859683)) (lf 3375425))) (node (node (node (lf 1188959098322862084) (lf 3187075) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 55528894308389) (lf 119852807651368) (lf 55528894308389) (lf 55528894308389)) (node (lf 972891882010476680) (lf 1144037464882528340) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1007715) (lf 7453178237092054122508) (lf 1007715) (lf 1007715))) (node (node (lf 14026940557) (lf 954857684640038923) (lf 14026940557) (lf 14026940557)) (node (lf 103915728511147) (lf 1144008871808237612) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933972369429) (lf 891789700288266252) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902398014) (lf 8560145016600784257046) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14564139157) (lf 1035933476472012864) (lf 14564139157) (lf 14564139157)) (node (lf 11437512784544503578662) (lf 15033090100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867162) (lf 1103492970520854566) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309861) (lf 882806693175001126) (lf 3309861) (lf 3309861))) (node (node (lf 2214846487) (lf 774704904525938716) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 1008911882130030650) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 6051198663690790535176) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 837755299309240348) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1144037463137697850) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 828753600028393480) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 85770967105564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95668720124038) (lf 954868679756480552) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249124504285802479684) (lf 1144040757645852758) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 958565) (lf 882806691430170636) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 15033524276) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 1144008871808516140) (lf 4228243495) (lf 4228243495)) (node (lf 48934106587159) (lf 1103478675795738646) (lf 48934106587159) (lf 48934106587159)) (node (lf 3178761) (lf 765696606430642202) (lf 3178761) (lf 3178761))) (node (node (lf 120407194837147) (lf 126450683002891) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221082) (lf 864793387331960886) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418639) (lf 134705074077790) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522861) (lf 972881985465417790) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (node (lf 123705863938193) (lf 981870487385358364) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027664488512300269574) (lf 1035933474257289280) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 8191327221019652587528) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187975) (lf 94560953106443) (lf 1187975) (lf 1187975)) (node (lf 10920940888539839889416) (lf 126450683002920) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14027448523) (lf 1144040764222718054) (lf 14027448523) (lf 14027448523)) (node (lf 17114800375) (lf 7231844334202947633172) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295408773) (lf 15033491510) (lf 14295408773) (lf 14295408773)) (node (lf 11215908654132681342992) (lf 5771804724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1549304248486510676) (lf 1103472079396962336) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3178773) (lf 7305658340891777351716) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521685) (lf 126458870415371) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823350956079) (lf 123159530078262) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025212113) (lf 1103503967650562116) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473719) (lf 8560199081786545356862) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (node (lf 12013854883) (lf 954857684640038952) (lf 12013854883) (lf 12013854883)) (node (lf 15637995657) (lf 123159530094676) (lf 15637995657) (lf 15637995657)) (node (lf 13503584176538181550126) (lf 7969660049559096819724) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731789) (lf 6711214087) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 1144040757645852712) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1103500665089097736) (lf 5839167571) (lf 5839167571)) (node (lf 1007725) (lf 8560027923010472411158) (lf 1007725) (lf 1007725))) (node (node (lf 14563860629) (lf 1144016568389681163) (lf 14563860629) (lf 14563860629)) (node (lf 3691405347) (lf 981890277923356724) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357961242) (lf 1103492970386636836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440925) (lf 1044936279626416164) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638221) (lf 85765396955164) (lf 103914654638221) (lf 103914654638221)) (node (lf 1144019871287689390) (lf 15033204790) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6913024035) (lf 134704670818392) (lf 6913024035) (lf 6913024035)) (lf 3522881))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 136347495333928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044953874766004360) (lf 9150621005030519259220) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 811059) (lf 6125039685380314759180) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 94564711235595) (lf 11879587985) (lf 11879587985)) (node (lf 103915728511141) (lf 1144008871808253996) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972254741) (lf 1103466581033435156) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204243140798) (lf 8560262110191096102934) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14564139145) (lf 116554004594699) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 139646433148980) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 134701315375142) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 972878685722574886) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 837755296490618908) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171361) (lf 1008922877246472250) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616135) (lf 828744803935240200) (lf 61029942616135) (lf 61029942616135)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p36211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea89fc5510ba944f608184c101b144ee08191398986036289bc3eb044944d63f3871e8e27018c0458713224944ce3a987e8a2631054242512f900613323fac8790fe91cce048832501b101e603180bb0e6621dc38f8079000e0a2a852c34d01b11fae05d90a5029d1cde05d87330e6e21dc433871f0fd601dc004843ea007400c266512d80de0c9c06c512983fe021c894511f80c6447a895c4c30b751e061b98780a253043c1b990c68e7702ec39d91279062215c32f51258956018c20a8440a247018c220512181ee0c3288fc00900ed1cf639e80baa23b1bc41e6511b80c6053a88cc3b704491c2e031870aa22f1ccc05d428b85160a6242fc87f10be1a0a88ac063055600fc03a511386961022888c3870795443e86587a4a15f018c0208076a1070fac1a0478180c642bc4188781052e004c0039082a15f018c393874d215d1f4642a87d0a21b0b7c1a8510b8e921d52846c0190176423438347f18faa1fc2884c25705011cd639a80baa11f0e1c05d908f0329400605d84cd20021cca883c06301ba026403b90cb0e5d4416087814ca0d701bc835510386520f8a163c089058d440687382bd0f0e21c2873c69d21cd43fe19a83f0a1fb0ee41f650fb840a080c82e838b21f322343e2c87f0f8943de3a4876a8f2321543c850f58a72173a879c0f506020d4285dc08d01ea0c0485d50f1848e1752877c86d0fb50a7e193829ea1db1b24875c6e510d621fc43e50e98f661e1e42d87868e331c64408506b864e41aa873c6ab0d914396446882190fe2082826c6b10d920ddc15883ec8f8741343e1486d90de21b2871c73b0175438626a85d4901b21fc40650df8d460d5c1b6505387da414c3e150dd86ae0daa86dc21307cd43663168feea1af0d741e2838a9113222c444905c8e831d0443c8720a1ab1a741ab838b0f86222c43486c88e2b03c438a50c58d460d5c86250d385921e3605d908d0f191e2e43b878aa1a30944305829ca19f219c3be50cd8ed6432e4338722a1930fa41a050c780ca02ec8528152a18b0dac821838aa187222c3e150c181aa0f9a856c6a306d6416c36440a3811a028a396d0ad0e5942fe3c690ada15a0cf2838c8790e593fce838833c8e3b1a0c3728ff310b91bde38e86f6a17b1a7438e905ca0f31a0c83c8836a177016404f50b390f21e32851c24108151de603390b28e2b0234027809e8e271fc405d87150e791c163bc87810e0a1c4c38f87ef214542e639b80ba8e1702ec39987370e0a1c2c38f87eb2147428c03c50b790ce1faa85ac78110621fba859c251053142c620a8531088d42be03a8005029942b643c87a2a157024c854c4bf01b1429e85280ba8e1f1c3c05d474990ce1d22852c74910ce1cda387c70f0e710cfe05d873b067e1ea638987a8a1470024220474590ee1d12850c065007e039484fc07520df02ec837871ea13b0cbc84dc06f053d426642a8756a12f09dc647474b8fce1d9a387c70f0e96053284ac08d014141fe83f8778a12707f40a6509190ee1de23a9c8790ea51f9e43b87e6a11f1d4c846c8790e69422e1fd83e28363023c0d8508981820d42843c0bb0e661c143b38226a10b1d2c42a877ea107053403a90818e8a41fe43b871ea0fb1da483dc8790e8141e6445885ca0ef1c4c3c0428b8f0202ec389873a85070a0c010828a8367023c0d9507584a20a5a0d9c119036541ce19d907181761e84837c8770e6541b6037832f20d7095414f5069804600dc14050678dea1c76444871d10f721ec3725065811e06ca7f1c4c90b751f063558fe287c313242e643df87c2034c1ef471b8e361f02821d0430f85418e12f82610d3140d6352854920691c6638c8872a0c31a9c376505f824a060a82ec6ab208d40de81b87c2a0b721ac3d7c87f0f5d1c5e43687170fb60fb282cc33107d9415e06b85b8a0ab1a9481a50538e3a1f5a828c25700b20a12827c6b70ded413638e87d707dd412e3eb87b991161ee2824c5552065411e36c86f68f631ec41f787170fb54116444904391161eb2820c36d20271b9480987b08d971a74365503f86aa0a441bb486190c21a0a407c86f101d207e40f888b0eb540f635f86fca077209c41a87caa073222c40f5037911621a281ac63b0da140ce35286410da140c612085d4a05f1c5c3de8378902b222c40a502d90de1ec2815c34f068e0362814c3af0dd9409e19682dca04b1adc1de837684b3096412b83a2a0470f4c1cf4ffd88423ff2810c3a90745407e10c85b2a03b0eb437640018012001400084ad0a5210fc0a7901b8fda406642a874a8c2f184c30b8698a02f08640ab50158dca20ec809c86f1101404612c825b0d31403e03886d10d82112a806c4c32017083c2d9482b90ee20aa36bc54f0dad402635286d6a00f1a9435f86d4a00b034c12450038fce400643b88029ffb024c262848c8b93172437645b5812610747fe45b18b6a03542d84fff841e171c26185b69ffb12fc2464ffb8dca0fb443e887f0fb13fe61d886ec9fef15747fac6e5103e3fce445887a9fe3097416e4fef8d3a1b242f98fed90d620e643f88389fd71b6c2c1865305da3fa6372879b10b6220a7f3c4cf1fcb135c06c4fe38d921bd47f0c8691fbf222c4444fdd824206ba7edc69d0d621b2a7ecc4ed09de00e27ebc6dd06ba0edc1c442a784ba0cac1534fd585220af2363c69d0d8d) (ReplayFast.packedGroup 6 0xc541f583caa3eb010407382bb00e947ce2f08644a3e316540f851ef808211048f6d13500ed47ae00f9094a3d3084408c81ac9fbb15bc7ee51e78bfe196a8f2c5510ba5478e10183730299478608a8209039606b28efc71f00e9477602d80a2a2b317a48ac51db8aae16ca8ecc4c30b7110962cb86ec884710942118698a11f022418d908e8f1b022418d83870f1941fe83f8298a20b0dcc8829085052d475e01f807a8803100437651d58a4a053a89ed13d0ea9096612c828690ff00ec43f51d3a03247463928076a39f093488a907f052d47362578834a39703041ee51c980da085c06c51c787fa1bb28e2c07723871ca48e0c80b099946fe0028076a37b412c1f651bb80ae028a8a4c06d229146e606e91b7807601da8dac5d90bed46ce18e90b8a363171c12451af807e01da8d6c21b07b946a61c3831b0ea21e2c8d48013059546ae02b9094a34703d402c91a2a3530e1c0ff8194a34f0f4406c51a58652086c89d51a38602028a3bac24f05921dd413f51a1881e10fa8cfc11302ad46762c386e4a337132422551998626180432d412f813204bc3a1872ea32f06e411351958ea2065a8c9c35707114646431918f8ffa12928c6d0dd20860e228c5c36b0f5e1f641f65189829e461e80c870c83c7078c3765185906a448a8c1c0f703ca42528c0c6a50dd943de292822721ee053a8bfc53102a545f627f8130a2f709641405179829e442c0cb51778836112a8bac029050145ce1c183dca2e317ec225516fa19601f28b6c059212945ae38887aca2d31304225516783b242528b2c04f2129458e2ec8feea2c31354336515fa02a17da8a8c0f30145453e12890bf862242fa89ed0cb00ed44c607b9094a2530e0c1f483dca2471c7c03e511b81ee028a88bc057014d44463b68226a20f1b943ef83eea1f7080441a41df83be078437650d786ee43563dc87aca17f42fc16447758eea1e3a868c49f0ffe21f2396c72d0131028602b81d90141431683b872700f942d685a84408517019c14546f78db21bda85ec6b121a91c4e2598712a16307f487d470580d21c12850c1f72141420e18d9110a09f019c8a85017895e1332807c3152105222e0459130910f0c7c894488580d24342441c4b52161220636c90bc90ff021488347c18db21f0243cc6a5201d21de0fb914e90df01c489e486783ee446a432c4ad2245218636e90c490b71b7486b48598db2413a42bc06d202d1b5e35286d680eb018c03a407b80c601ea03bc06300ed01f6031807c8acb1b6c2b245618db615822aec6db0ab917d634f85f48bef1a7c2fb4195810e065214bc067052d0b2604482c8832f021c0cb419b810e066a221c0690885110603484408133021404c443f80d210fa223c069088d111603484448333021c0cc429d80ce0a7214cc06705310a6e033829a82a701940a9414f80ca053a0a8c06502a10536032814c86df1a8c1b7436d8d460db21b8c6a306e1142635085088a0f1a8428345058d4214121b5c6a306d50b2e04482ca890b022c24246c98d3a1b22379c6d90de50e2636e83888ac71b6c2b1455f8db6157a1c7c6dd071d0e3636e838c87171b741c546cd8d3a1b32281c6a10a051bd636c86f48bf31a7c2fc45f18d3e17c22f9c69f0be521564378860908f21bc42347bd90de1ef241dc86f1075213e43f88648ff321fc3fc479790fe1e5a3aec87f0eb91c2643387089037219c40d477590ce1dd23a1c8670e8520d643b91168e0721dc38147f390ee213a3f0c8770fe51f7e3f087de8f9b1f843e647b78fc21eda3cfc7e10f3d1e263f087888ecb1f843b24827906a209a408c83510211ffe41a87fe8ec720d43b1484990b621223fec85b0ff920f642d883c8e23222c38842539116094a421c88b10851f563ea8858909b1f5442648338faa20ca405c7d5101520c64188856909720c4425477790621dda417c855105d207642a881c8edb21543b6470790f21c1a3f2c8790fc91dce43c87728dcb221c372487d910a1b92432c87d0dc9218e44186e490bb2204372468390ca1a0a3b8c8630d051c4642e868284a71dc412940198e220062386c70d00311c2638480188e0f1c1c00c47038e060062849c10f00ca424a8adc1f522b50a7e037829ea1bb1a8c86e50358d8240d2813c091204d1236049848c814f023405342a380de0a8a150c06f05410a9603782a485bb024416e4ff181223fc2368c6a50da11456353851482af01b40ab409f811a027a052c08d0149146e353851a8a2f1a9c28b45138d4e144a28cc6a70a311b4e35286d28dab1a9436a4fdd811e3f720d7c08f035d06b604781aca2bb1b0482a42a780de0a9a8adc087021606dc0ca51598bce00e28abc7b30f37216c3cd41e9875a0c120f3c1e90dd6079a8aac31501d60fac19d5111811207fc1c391110329454e154833ca20b07fc0338373220940362e3900c8143023407980a08e471c8c433876b044d112e038844aa2231d5c16550758b8a1e4610785b88eaf1e443ab47d390621f4a3bec31f00ce07fc888877d20e9454618f81ff070e41d41e6877d8efa219c3e747f78faa1fda3a8c8770ea1011604280e105ce011404c514f821205328a6c08f042a44ea8a5c2771fdd452610580d8a28f00dc21d514584aa0a1a8a1c0c1018a16ea8a0c5ff0a522afc64b863319391e363c682ca8e73130c33440bb8e72)) (q (ReplayFast.packedGroup 6 0x4b5e2f992d5907a1eca969c35506d94b1e1d7808d011e4b1a968c58d0dd94b3e41890e2939b3adc0dc8e4a91c72734471862d11d127363188633139949a693486e4a59b404c86e52cb90d61ebc86e52c98d0e192a963c595048207b2962c4e10a094af6049808f0b1e4af2961c50525830db495fc7b710254af6275857aa5770234048830aa5730eb495bc08d003a024401792b5850e0c2a959c863107a17c2900c4b324014ac618592af803a00bc143529f86f24aa43644ebd8dba213a741c09301221922738ce71253e3af40dd8e82a55b1f143dd4f09a05e223a738ce711e114aae95483789d5f1edc75752a98e3621d2953c357208139e60de81b71cf14a9642a888ea547497c28152a19072213c33b85f29d5f21d43644e719d5e06f4738529f836e06e472a4e8b83763a2a94ec3272531098e13182650d314a6e044831121c54a6612a82a0a52f446c1d89094a52b019c1268702a527182c2225291821e1faa947c2bb1f054a3618f820721714a2e02b928981ea0be4051528784260e6c0d652858d661bd2941c0ff041a0362940c0ff24ff083c06c527d864a49f2142c2df050949f617a927b84ae0b7293cc20d06520fec1ee4889911221a27f6cfed0d9149de92680d9011e0e8a93ac49124e7123c72b5271a1d63f6a8f6d1ed087d4396872855ea4df1234326437d820203cc72e437586ea19d41be526d83fa043c0ca526786520f72932c0e909561faa8bec04b22f94936048832d01b148c627f853c8e8313fc3a08076a44704240878e468e831d04098520f8e0e1c823f5c0650fd5442e0fe81952216053a853c061050d2766188824f05c20b224eac4bb0bfe11024e5c2110232055a4dfc1f7214e05424d8c21307360cb41ee499f8736409a4c5d02d0fb5251e4a3840a92f3091c2c99266928f46942ea49038bb217ca473c5530b2a173a45bc5930a2508be11789470ec6021448188b7010e071410f882711ce26fc91890e091cf251c3b18085120622dc04381c711ce27542a6920f131508be117864f139508be4a3822f13b21b649114947a49a240e4df859511ce275448189b10d4a08bc4ec80870116267c273859b0dda251c2b2903b12f1495e327925692b70cb41f2492789d6144a481c9030b224992481c087010a02241d883ab1206249c4ad8357071e1f243cd865305e209e44e5526b8a8a485a934c765038d499e2ea85cf08164694203526591ce46044ea52638d4a3fe2930c3550f6e0daa92fc81110f9493e10f85cea42f163c275851491cf485c435822f13b2439c47389caa42f272c327822f13b21a7436c884f137e493441092310f8a485c37686a7249d497634e86d90afe213a92dc80d107217c433e8502a4b3161c92bc431094949562cd8564a44313ac28c5217a42e4882929c3b9071949461aa83bd06f1493e2c3898a91cf18cc473524d8b1622da925c7c7205a437a924c2d52041491e29d920d0a09491634586eca42f021c0449216a48309042035239876a0e7a90ec591034a15da906c81110e61b2a905c6ab0d95429619683e2912b0db433a86ca845f26fc44a89b10b1a169c11788290f9a021c044920b0e0215dc1da86fb071a1a344ad839b0c8d3fd61a290a4912b26fc90685ab045e1b6c44a80830b06487491c86850d1a1afc37689d50d3a3fd432989030c8e0b3c17b8fe50cd148e637e83b5137e16a42d5822f104a20a43e6879b112a020c043808501120e344ad83d91fca0364334834d066248e290ec9bf133e16a42d5822f104a1e6c411886d112a020c04280890b2616fc4c586690662487437e832901b20d3491cc9030ca60bba90ec6bf128e275429d8fdaa41b08bc41189bf243a15fc2c9898b09c21bec35f899f13aa14ec906521d845e20a43e68765104621b44df8087010a1bec38086850d7e0ed4376894713aa487445b8585038a3f6c10f90f4a4670ea4376422f937e48e4117920b8d1e1bea1c9c581241508be1c988b7137e48e437d8685045d0e4e4df84d5137e48c491c92411316162404380850ba2173410f8539246607141c9875f0dfe21b435f89471fb62752919c9bf24721a1437d4393876a26fc91892392482262c2c49233136215dc043808501121bb40e283930eb6256c861838ca48743bc1f75241937e48e4918923f89aa48f62a385cc92f30ebc1d5921d12f20edc4ad523b827a1452117c6bf13aa1aa434689bf247248c438086ed0c8e0ed41d783ab065a48741ee87c7045e21b487a86caa473021c04585990b4e26c44cf84e70ac948de09681c6900320043cf82f0a46b14ec9095233810e022c2b184e7133d48c6043808b0afe16342c989b12416262a917d0c30eb548b63438646a4570b54323522982ee07aa913c6e50cde1b2a912c87b06ae430c1c7522390fa1a8c49352218756256a90fc2d507394876043808907560e344ad521b87a61bf290cc34b0cd1485e493921586ae0e3a2a4c5492065484e87586caa4231be41cf520f825a249a906c80f0a0610c44e54fe589863f92905c4e10ac5436e196839b21b5482603387ef216e41dc85c800f0531481e04584b71069481604680f301b10a0600f82808ee3183c4248770a407016c84a51b1820246c2900c41523ff110489a8074a3fb13241048fdd0ade08fc2d951fb841e040489c501b80ca14c4441901b02a547e60de8098a3ef) (q (ReplayFast.packedGroup 6 0x1e360ff878ca17b1b7485e536b81d2133298cc62d26314d16075936a9e6703a49a24f2b9e563cca997c085265d4a36033928ca78b0394113501b840a406a8f3c4bb23cd441618f91048e2703a438950b18db242c2996c2012659239e11d88e6a52712ec949528386524a0a885c10f221547e602191f8a4ab139c92a501781da405a807c0eb201d4f0e25b8484911712cc4454885863a2212441c06911051f0634e87c0a5b3164c96c53b38b1e4eca9e0c25f05454e560309394a71b08549c65375842a4dd2999c21726654efe1de8858a52f03dc94b51b1841e46c243bc06510ed408e1d390228adf08542b753818c2a4e02480c65312013f7610a8fdca307015c8c14ff186563fc29dec60b0e094eee043808924294ee636c8862a76f1b6436d89b4a76b09e417853b3834a4e4a9d8c25521354ebe7f482eea75b1ad437953a98a864ea29d5c68f0da14ea627588b6a74f18bc139865112054e9619382a4a74700cc00f82868e6f1cdc001801123d94e8612a82a28887103c221539fa33e062a8aac0f701493bf617091548e0b3bf43825325900a1332788c25126493a2e02e81429cf739ec7458f10a73b164c28a539b8d721abc35a8cc8a73310c463f456f824215ba8b2c0f122c94e5e37582d306154e5617a9108a72713ac2bb53918bca00e29c7c3e707ca0e9c1d1538d898e15c42db49dd93ba4e344fa827713ed4e361388273141527764ee89ed04f2277a9c5c5951ff14e26617853b18a14e1e10b83e4a70b0b54182538384720ebc20353818d1a1a1c3499063064e0a829bfc64f0be14c6635685d926321b224c2c9850a7626529bec3550e394dee2ec862d0d9221ac41c885f0dbe17c299dc60b26754dae0de936aa6f316042708502a52309349485377877a4bba8edc5c323b54dd62b881aea6e707dc07587eaa6cf197c1fb93669cf706f40db8e7a8eef1ddc13f537180da061a9b7c20526db14c40a7536b85ce02629b4c2031d0d45d600d9174a6cf1bbc1f25365839a42529b1c7b706e14d8635786caa6bf1b2482d836ca6bb0944145535b86e24d6696a85f88ef30c643bc51cf8556473a9a3c2c51fad4bbe44490e6a58b0b9c7f9529185524d0a8ffc6bf0da147be75792d2a22b160496247238e4644528c5c67506d93f4e4358fd18f5e4b4a7e7c57126613f2e363871110d13e6e3f690b7203242e4006814e9f331ecc3c382be9c5f38bc7134f918fea1dea786c5d90be13a1e18f87808c4f1ebc1b846258c4e1a343124e759cea3c340dd8e869ceb06f40db8e749f1f1b0c9a34f8987724172701c1fd252137d64358df38f5e0daa6f5c27721b937a66f48df51bce06e46f94de99bd237ac0dd8e029bd306f40db8de89e0309e432885f89dfb005c00391fe9c1b0eac7064ef98fca1c82772c65125dd38b61d6834b081503462aa80d09c03445438f829510691b5626f850281a30344265807100d61b524b8c3552315258e20791ee921b243413b89708dab190423e40d18daa034482448d585520aac71648c7a5aa0daa068c0d1019a4d6236ac6d506fe1554700806f1f2201b477e8fd111aa258c06780cd1dca231c1b98fc3133a0f92772c2b3055e3f4c3318f9a9c03155446a8e0100da01c477c806f1dca258c3208f010c060acc8ae88e49c7f24fc4de829111b5380636a837f00de01c446a85291f1e3f2c2aa8963019e033470088c706e63ee41f28e398d7e40ca700c06f00e23e3c15982af1f9e198c7cc496380e201b40358e3f1c0214a471c48d58aaa1b544ce88d5134a033c066806f06fe258c1f28939077a3e224cec6bf0df51b562aa86d500da01c40378fb31f563bbc7c0852911ab40cc360899d12720a4446a46d581a2033436a93598d7e16e20a9c29d210a054a9abc3bd10b24d561f693538fbe224a717c2a91c5d38362c881a503d5382e70582b11c193cae15982bb1e554d4617a8350a69f0f4c9a6c3a708114d2e2c886ec9db33b646fd82b31da54d2615782ab1e994d1e038806f0c4d4ad637492b4a68b1c943f6911f087d47de0fc91f6a6870c4c14547058e0a0a629a0c3a9073d4cfe2c881f0a67b093499dc32105314ce62cb8512a66f008c0158031006e3f6428b53358bc2193279ac61b25313cce79a82af1e654cce19783e6a6631074246532f862e038485c456f8ade4192996c55b03354476103832322394cae0fe810f02a54ca6032820521c5027e07981cd013d4c9e2b88ffca64b0c6414e532380be10ec287847ca64304740ab531f85324c7698e87828f270b243c9931d8faa196a967d2cf0cb54c6e1238182a63321ac41c85f0a62f207c0e25315874e1bb2989c6c30df545a623d916908fd4c4633f836ea58719cc33a92c2a61f16542e8530d841a4932985c6ab0d8d46ee8dd81eaa6131ffc41f53078ca6025c982c8630ffa129a981c65104e60cd41795301877a0fba97fc547242d4bf602d80a6a59b1a8c96652fb90ba40b41b552f9885a145a83fd07f00e94bde26a8664a5eb123c7bb52f3876a4bc636186fca5df09cc2fc52ed8bb21a7c38e52eb8126023c2c88578a11b105484652e981260244346864aa5cf091c0c246838d06204428152e58b0e484a971c3af25c31a9c2124ebb8b661c02756cebb1d5a06e472952df8c56199a96ec36d0f6e21d436549018c9e240296dc08d01220c2296cc5430a25) (ReplayFast.packedGroup 6 0xf6437e55458b521c02a47c4e1291d550e2c38c70a723165c28a48c7918e17ca2f1c5e3272141762c084e10b364172a93c6512a4d54ee34f86512a755506405876eaa7f1a7ca9d505d90d621a44108fdf20ba157a9f3c6ab27cd549e34f827910ba20ee41d902d06e20dac092867f2a4e1462a9ec63314d921561aa86b710a90bb619882ecaa7709e433a5539a626199c8d28664aa6f18b43198ad0a9d321aca745535858a0bb2a99c6b70d7a3252a98d2bf0a0d54bea8987acaa5b0ed4a0d50e58d6a139c2cd90e5208d51be13c946ea96709dca59549784f2525aa73c64129cd54ae2cc86f6aa5306340f5546fa8de2bdaa93c42d0bed54969df9045a08a5162a91c13d0a9a1452a90c6b30ded547e3cf88408c1f0a44307551d898e16caa8dc6bf20915466211844aa31f463c41255178d963f8437a53cb8d3a4f2aa07c481281d545683d87e8aa2740e42af54e78aaa539aa88c05b03dd256e1d1895b073d48a60be9228aa1f0cd49ab550d818a16e2a85c84f111a1bcaa84c355208148d63579234aa0f166437f550586aa0de2909c5872425489e19284088abb16642ae515183d645440f752138b0631a233ad2270f6e0dac33d867524254bee13892faaa070d543588376aa031ab45cd54ff866a0fb2012c08f004a53c2a7ed4ef073953ee014826705ae0362a7cc9cb031152c635594b0a9ef131c4ce4b3f8d621abc59f54f5898e16e2a79c20d03d54f2634e93c8a9e30e7c1d0809129df0d941b38038a4cb022c93254ed863e473aa74c6cb0d621abc5d750418d464102a18d43129d1489e43a9226a9d704c483e8226a9d30f4c37f54e786fe4022a69c59729a553962cb813d0a96146aa43c13d290d504e26e86812825142e347850b0da14d569aa86f4a9c709c41b553ad8b364eb2a70d40b077a4d52a09d4130a31537e2c18bd4a9bb09a4856541d89ce5072a69c54d29a5536e1389458a9b30ed47fd53e1812e33aa96ed3e10cde19ec96e54d7a1ce53567f7886b0cfe37ca463c675118d534e09e851aa9a304942a69216a99f1a8c3af8765205a1b9433d836ca99b4b5448154c58ca25312a65c4e70ab9532613c827714c9531e2c18ca6a98b09e493054c38bca1a62a60c0f50cd152fe13c827714d552f62cd8c92a977329c2c28a4aa973160c5c053e18d3a4f82938c69d24e22faaa5bc69d242552d62c18c44a96709e453154b18d5a1abc64f54af8d2a0e72a56c125038d4f86a15885d0cea4f82a55c271159d52a696b8370a94f162c52554a38a72528c96954a58a961452a51c125242d52862c589eaa93f162c5234a098b16282291cc58b1415417682e818d247149863519260a93b0ef47fd549b866a3feaa4ccc71161a4e9c5585497a05a5162a4ac6a3109d1c5e38b86c8a9270cc43345491877a25c2a47c4e718c95236328884ea9171bac2ca81af0745322e26f8c8a94bb09e413b8a5ca91320c43f75487847207c2a42d09b0c51520e41d87daa90308ec987547f8862496aa3ec59b191d51ee29d8c94a8f31904804547790d651d6327884ea8e706bc1f283a0a8e31a8c97d52c189aa4792284d2c10a1151be13b8a6c8da718ec360837f0da551b6350858710c551ae13c90d98bb21ab486c546986aa1aec3885059876a4162a33c27714bd519696a8370a8c718cc55852a38d424a8aa30c2791beb37d47ed5309894a4c242fb542f8d5a50baa2fc62b28bb0cc4335545b84f251661aa836aa6c74d8c37254578a76323aa2ac27906e1514e04b84a4a8a3040c1a85261a4c21b92a27c2470b9d51367f482f0a323025c8c8544b825a4fe2a24c5870b1628b2a23c58b146150de1aa9436a88b0ef4883543d907e21043db8811287a0dba9c4c331060930ee9c48c3aa7f34b0c9fc54438a762ddaa20c3bd27ed50fe096887d285a0db4408943d8d02141a82dd05b0d8d50ee356863123dd50e63dc8376a86f09a41b55435897e19a2a19c277120550c63489022a85f18b4364542d8f6a1edc40886e50cf2141a98cc64f263150ae3519212a85314ec51a54278d561acc66154258702060280ad0150be537d61aa8df4a847437c1b68355175150869f986caa83f024c7ec85130a2a107409c8038a83b166c2ae541b8d6a166c37b541981aa0f92a0bc69d0d3e2e52a0ac69d0d4624a21f1c32d04260f8aa09c12506d950461aa836ea81f06341c9540d8d020daaa05c6b7077a1bd2a04c6b10d91501e11580d8a80b3fd433452a78dba1a8c95354038a0e5006408883ea7ff1b0c314516b86aa45ac96953fda08a1bd29fdc1b707dd4fe636593cd90d61ebc40693cca7ef1ec496953db8db24f6a8c5c84f10ba21ac816918b0d91497e92f8506a7eb1eb41b553f38c4e21aa9f8d25b10d5452e319914aa48f137c92353ef80460a1a9f6c6850dd94fae9cf8188a7d30d241865215a42a410c86e53e791121b2a9f2c3b9184521ce40888732615491e09686af248d3f4e7e98fdaa7c7490c7ed53e1a05a0db29efc69d0d422dc29eec20901b14f6e427886b21cd26fe03289bea7b31b64427886b26154f5e43586c6a7ab11b422a8624a7a704540a153d1841209229e7c3c510b643e437a53cd8a0a1a041b652258dba4892934c6a1025a49a29e5c6d90d56484a9e4d0eb0d992d2635586b116914f1e1c08d9aa60f162c98350f783f643da847c1ff211d)))) (q (q (ReplayFast.packedGroup 6 0xdcc7ce566580a60a1ab31c0ed044d59869d18156acbf0974195909aacbb1314210844aacb7180499e8783109a18d2b2cd2090882595e008801705155226a44865aacab12f4330565380ca019c1bd518786f6592c032918689d31d2438484e92b8159462c685a70aed535663e85471975231ea6a8671118d5356a6a86c8a2c71ab48b153f9825a16249fc47198daa1c649b0564f90d24d82b26c6bf2a9548fe2c9923e90e7137c29d88730a09553e26a954eac970ddc1bd8203029d4a969529046ac93131c246564798320f145ef56458bc2188ab21cfd90a2550d6a1a8644ac83122c2ba563f8d3a162c9ed5113875a444ab1ed03b0abd583e29d960f241556c635b95b0ac77156c78c4f098d6e3c2442c50a98412023c08090a8ac7308240d6508b841a422ab1bc063213d58d683182a2918302440468307118144f601e810b036e039489e8196ac67081429295c0ac6312e48d0562f895a14a48d0513981fa01ac10d9138ac5b024419580d8ac5712cc20a843eac53042c0fa819684cb0b741328644ac4f07ec9e2562582324dd23a0c03d0e81588e0fe814e87eb0fd4376517f840a45fa9c9c58f272558862c89180aa0f0ed4a83561f81ce01d248dc2ab123521de0728877007a474ab0ec5e124553f467e8888cac371a9c98a56198a7248ec4c252118d221a3c0d2921d07564842b0bc591034a0eac9145615834a584e1d5839ea16b12ec12690b4a477165c91d5611825a4b4ab06c597027a5292907c3570715477e2a592169c7f0d741bb49c780da0dcc77749c1875e4d2a4cac54b1efd25a6002814e927f502cac89024923700fc94a91de91b7483c03a40d191b6246c4e086412a9658344b4893f123627044ca80d1019e0334038806f00da1afc36089c707ca38fc1de8f870a623b8ab06c91b29ce27024dec35d076e0dda4dcc34b0ccd246e4dc960d137a1764356864f1235583e435880d0da95836038806f0c7a189290fc3a9243d56062b38644a95f48ac16a94ae9237452c48d534580864d12799c4ad1e6555b62c8956caa47165ca91538587524e128fcc0df23f1505e2c89580924f163c493537d8d46505a9bdc6a326f938060338e00a09b1a7482651ed8d3e4dea387c0650e1d1c8e07287229f3701947cd50b58c1642d499d48679e6640644338015000a47b2701c0871c05523634f948ca5431a7c950434986920d0c06c560b8b0621722e8c58d0ba1582626d944eac0f54e49785605825a437ab01d02b0cd158062a3939ca487490c36455ff8b521beaa27c3d707aa0362985c547289d17462d385d09113222498553e981364fa27f8c6471fe218a27d9c08f012615ea7d4cfb30a623ea2afec68f0d22048a012c3ab018e03241f28024abf703c4051539b8d564e6aafcc3af048247c2afbc4e10a0d57d62cc85ceab6f56dc62e55f3841a079aa78c039034253c2720cf691c820aac7c955f1827a08ec2a385cf03ce15bc28a55ef841a256a9fec3b927fa4372af6d5d10cd1493e2cc924f07dd57ae2c3858316d157a62cc85470b9d579e83e8130abab0d5caea55e5875655eaaf1c12525fd09d613a90dcab6709c4ad955e185c20fb2aefc2e123255776329885cabb70b148c955d98b0e31d2aebc21b073d57561dc838aab03068cac055d38b7215e2ae4c0d72b9157461928646ab9f49f432355cd864a0b72ae5c291189142260699088ab9303141a855c784264192140c0330501571620e943509194f6634e93d8ab872ac41488c72ab8304240a755bf86960c32213c427091956f610b9320aacf52f465347b18f620daa0ebc1d70dd94f7e35193dea7374e6cab355bb865e0a82adcc1cd039e062a928c6b724a156de61483b717dd56d61dc83eeab6753fc4c590dc9917523c6458c6cab63516486a9250ab5f067c2bb55938c16258a955c6ab2556482a5dcd593177156b601e8076a693194c1794e2b9c5638549a48f3cab5709c415e55a984e24372ad3cc350772300aad2c5470ba9568e02d911aab4308640c44e2bab4238aaa8bc6ab2a2d2ee65fd83c51771567e2d8959f0b71568615a82a91c3d567e0cf822b03d5567671a8f97055e3e0aacdc5971fb200e409c851483df07c40f7822b20c94896351922497470ee41de8ba2ab3308ec2e9559787720e22acacc5f0b3631a2715cf6f269238aa39bc0690e6d2fc65f883c51759564e1de83b9175556463de888eaa97155436854078d56552a11bc237280d55f6abe8f6f056638aaac7c5910ae956361ab8355174d562e96590e6a08b4114a05558985224092ac3cad3052232f2ac2c5832835560e04d81ecab0313cc2bb55018d92439ca80557f876e25c2abec2b10576387a972c69d0a764b92abdc5950dd9469e1e791a6aaf3165480e55778762026c1a483088057006c015806b00e210ec23b557584f252a2ab9c4c908f955c627085812a2555be4e58182a6b34d641b554d784f2535aab6c1a50af555ae3478512aad305b423b55678d663272ab2c0c301820f92ab1cb3304f22e62ab0c23b0ba949de26984db24ed557e26a847ca61f1664987555d86520f92aadc3bd07d9556627084df1871555e2a890e0a8cf09e4a335555911e502aaa9c4d30ba955462a790e0a81b1edca065513aa2621eaaa7c55108fd5536a8f82f2aa971ad435b8bd0a0ab1b042a79054aa93160c2c38c6caa8f) (ReplayFast.packedGroup 6 0x18cc13b93f321cd36c636194c29b030ea417c83290746084c06c4d1f8dc633d631996a099e30b541d4938519c70c2c632c0f52129049e1ad812706d922a632882f32a3e17da099c43116e104ae67a8d291a4e03a44b1409f825633c429c81250266027c6d096bd09fe3192095c12b0d4a1a244549619134128d66f9867f0be9027ea648db7013e1a1ca1a409f8cd2338ca6481790266115c231809f0e8e1d3c80c907b0fe21c9451a81091a3e336427f917d036a360268fc03d00ee02bc0738d872342361251acccf1a3e00f44c0c0e700ed027e671846308ae53240bc81330d0e1a9c04f8f33199e347c6c08aad13020abc11b8d1d0656191a04fc12b2992087c352963324860e0411c824307f2027c51a8db0a2c715c48054f33a9921a9427f8d2724863ccc6d34c658d4a1a9c6328c612d76193c8b1863d18c5443e1438d8d85a60c22697d10f0681338ea648179026633c43528ce31a5e363401e80e700ee1c7c3a292431b663cce1fc83809b6f1a94201838099eb34ac3318d1e826753240b1816119aa00f40998d9901d201dc392881d246253240b1816119aa00f40998d9901d201dc394880b19e233d2099d4c919e2058c6d0813309fe118c6c94133a99204cc11c8d8199e21a9c6db96c716cd04cea64816302c233546788da1041604ac799810108c609246c984ff2d7604cc6aa80dd01ce0a0c67783011b013cce09594c902c6058466a803d041633c46cc80e900ee1ca44058cf509fe04cc12480f3092e33ba67acd991e6636543f2c4ad099904ce0da94c902c6058466a803d19e214e43a08077002a042c39087251a6a1f9483d881d2b7210d4099853f19de193cb52887e89ef294413b89f2825704aca64823b19e236dcb6484ff09ee04b467a91ed2d6a28e2b64c12b299208ec6db8cf10d4e5b1e63096bb2d815b163588eaf28b104aea64824719e214e409286a50d4e04ac1c08b6709fe5af60c38d9308d63682095d4c9047633c40b181612d7a281427f812b1b26368466a8f3308c636546cc84ad238b03a48e256c394f22e2c1398aeea9935b0c29c86e721c22ddaa55d4c929562c9ab61c6e70a7233c4b6190e1212f425c55d56c3ad8614e437390e0ad871a946478c932d83193c46356bf8cfe0daab5ec6a716cd5aee3538aad18c209dc5b356b98fce2062b5bc6a718e22ac413b8b6aad6b18f497b56b3a912111289ad1352c5543ae875942ead631944b5256af8482173a8f6c5d90d5a1b248f6886b06d220e42fa5079a0f217c2932d13500f5490e10195c09f6717649594f339b4211446c94dcb81d242ba6dbc6a51b6d33d667a8b789b8b1b9c119821b0b9d36de5be86a50d4e31940968a3a9b571ac492149858d4a1a9c06c89851341351e0a2818699eb04b451b4cf18c5633c497b8aba99e318ac3528cf125ee324a678c62b0c664bdc6474cdd8d4a1a9c63286a718c218cc5564c5f89ae09142ea4a358d0a083c1248a3501ae16e41ea86fc946b083c1248cf5115204248fd80d90952131c62f8a350406053c3a790190fe24684222962b1b6e373c6e98f330bfe33742358dd0946b36b46d5848f1b4e12449018cf0813f22a46e58d47041e28d467a91fb013e57041018da91b8a317c1244dc581fe19a204fc74920321c9404f80db01f256b466d409f841e33d44548a35013e092267ac6e70d12032c7d985b2813f083c06c91fb0952131c6e3809f1b52317e1fd8668813f37140458dcd0212019437386850d120ed410183230dfa42e493285b101c603bc66d857b19ea361c03f834b013d28d610786850192030c06b82490b72513c37e497d8d4e28d45bb812d18bd22a6353897d115204b448956ad84ee562a307c6bb0c1d5aae9d28666ab5743a4ad55431841e0824a18484390861eb29c4c3b71fae0fb41629388ad53162482056a7890247ca212c6a7076210928c6c35723195a9613c88c6ad4718a4831909c85a30b4481056a184ee231ab4fc3c50d6218c471f92a921cd5a7626391f2abaf0854aeb4f738d86188a71fc2911c7d38be7b98e2f1c313dce7b982af05563d4a7b9cf43056a3dcab3dd673056a59eaa6bc6ab0ca2535ab4dc6a70b1e1bb2a75c10903ee53aab4cc58d0b2a06bab21c5972c8557ee02795faad2f2c0c572827714b55a5602f8512a77b0f141ae83889e0f17843234e6fa77a3c1c73756938f4a0cf288dc0572235045e08a81170aed5a462cb8518ad1f1ba437381eaa77b06f47374e6d837a06dc736505389764ef27cbc0dd00e93d360fc80ed0e793c2e35d829113793b0e7eb83b720a53afe75c8f5f1f2e0aa47c14eb99d720adc1568f6e9d733d341588f3c9d6b4d4c9804e858a8a1b42739ce73037606dc7424e739ce606f47854e819d023932758ce5f1d6a06e47614eab9d6206e475f4e819d5606e475c4e6f9d0206dc7374f0783763c1ab46cad914fe09e4535568b84e209cc5ca5689ad122d141388afcad1309dc1398ae2ad0f0abc74b5673807e59cab42c2bb00f91e9e3b687a6ad0700ec04c5681821e053ab3fc10f032d59f61d781ec9f9f131c7e75027898e4cc2131c263204d59ee887833aacf3164c830567787e61bb2b3ac6150d3159ce15a8074ace314a429e566f882a12cc220566d8b26151c2e781830a2a086499055a58b2656921c5c35d071559ae23285d4acd30c441a056679ef2)) (q (ReplayFast.packedGroup 6 0x357c25f91491a36081441a8323064235646a7820d00de4932673d2b519d200ec06e80770e52202c24b8d5b19ce1f946ae4ce7899611443324ab5895e47124bec05702851dce1a2834b0ee6039406e8d3f21e6339a3b9c97d0ee61a9c1a2834b156a35846dc90f305ea018479d843a956b25f409586a705be2ad46958d671a8a33cc43f81b5037a3a2c6864d6785ea3cec3538d3180c210ea695c6a71a7e356c674887f036a06f4681805f02852ad64be86a70602356c02d8ab51a53107421d4ab592fa0c046ad805b05f2354c0448d3f00c604ac3538d5f095634a403b803d1a06050c0e78d3303ea2ad439e831d1ad12ad62558ab49a5312ac3948ab590164daa4bed2b506960d143b9897d156a33a468ec2f524592ad609582df15692b5e2498dce956b2ad424b8d60956b1a9c43f81b5037a3a2c24b8d1092fb34fc6a490f3092e339a3b9c6630d0e1a143b986230d0e3d7c83586e92cbe0c2a3b9c6870ee60a9c32347738d0e198c391877305ea191a3b9c6a71ace35a46a78d5b0c020acc56b843115691c8e33186870d0a0d1422686210e460a848538d671ad235746a783210566414a391c6a7085f00848a342ad86420acc03c427f8dd20d347fa8733011a4ac2095c6a506960e0413f82ad003e0d3409580e501ba35048b38cee825709fc08982ad06960d349d18d55007e10bc013802d1fea1c8c039818909a204ac6cc4723895204d412484d3238a3662217c0d504fe044c08a8d35274635541568033068a10bc10d8d9f055a009c0168345006609fc08993a31aaa045469a842f250635040728d21020e00d48d7871f0e4a1d14391936f03723654677844b05f23c1a391c1fd222110be6908d91213635b4155824d220909fe15680730d161a94344834b04fe05540918209284909fe4be82ad274600cc1a2827f02ca05ac08c909b1a8234d46aa8d091ada06dc0fa872284ff041c9d182ad12fa009c0168ff509a24f1c01a801f0d4e09fc6b08d031a3600f4b5e80771aba1c7c3a2936f1aca131c21d8d5f091e356a13fc2ad12fa009c0168ff509a24f1c695812b855a00fc2548073020e00d400f80330d4e0d1419882df2d7a01dc38f87210e8a424421d84790c7a0a8413f8d311a523474305812a84ff09fc6ba8d7326de123c6be84c71aed09fe3b9803f00c61a9c155824d04fe35e46da8431085e23443834d79a6de4cec6e18de3091e131c6e94d2b855a00fc083897d068a009c0168ff509a24f1c0198d2b2d0e1c7c3a296bd1b8e4dbc6eb8665098e18f46e782a10116105494a8d78ad7b116c3325687a35e0ab29e3c0e901ca35240be8d9892fb25f41a590b58d4a4f1a4bec539055a01cc013802d069a0d141a5897d09a20364345868902aa048c104818292fb14e49d18027005a1b9c4be85d50b9a4a0426484c7095242d40b196871a06344401f91c4ad0f00f404f91c51b8e14a469550b58a7201cc9d181070066061c08c909b1a6a36646aa8d951b2e35b404380e9082a246a6bfcd551a12349e6e6809e92fb4e8c3528d7f1b9a0e046aa42ada74600cc373834506965af4156845f0c7a11cc23582a1212e349c0ad81610232555cb478d551b3634246e6897ca12f1a941c04dcd9b9a1a94b4396b69b9b1a94b5b853b1972370613b8ad29aff027c5bb90971a05349e6aa8d931b4a366c6908d951ada103c294860b216a2dec13b8c9699bb00cc14f42ad868a0d2c1a696bd0cca4e8c013802d00661a1c342845908ca1354268846f0c420364150815519ba37046938db51ab636ec6b98d7f0a520ab455f4cdd8d0a1a1c31093a31b9a359c68d8d631aba35fc2948cb7086233726e6c6870d0a18846d085ed196e35fe6bf86010c0637326bfcd7f0bfe35d2b5ec34b2d771a941c08cd4ad5305dc66a56a582aa048ab43c53b171d567697b8248aafb0a9c94e830aa5d312f485052b58d0e3d7e17c86469b431a941c08da09e7700dc01192b49e571fac7cd8ed9802a10fa71ace151ebe3e0c1558e349c2b3b6415982ad1c293b6679e82b91c3d3b5e9d28e93acbe3c1a6f8d02104260e726f7c2330b9d37b66f88e931bde0ac46f64e9385660aec7494df19d3a5a1c6f84e0faafa56722b4c2150ad206c2705cf2b1c16383a717c3b9077a2e9a709c5b7266a03626feced91c2637f41578ed69c3b047c0d64e13a5d20ac46fc4e119c5e387479d8e111c5e387479d8e12986f2f1c60283b7186d5a866078bd3076e310ab0cca7314ba2a9a70ece2f056e0ae41568e1c9c230ac470855d38ca60bc288cd5d10ccd1cae087872f0e561cc43a487510eda424c88c81948acf159c813551f8b2a08ecaab52e58d5e4b924ccc9870a762662a64c097025a0722a61c4df0a76141281bc12d2d51238e0488f0711c53ac67ed90371fad39ee73d8eb0a7e7150c87049ab8d56419a476c5831355238e47188ec9d6b3ad49df53358196031c049808f2ba54ba615982bb1da540ee81d85629f2f024c0489334909b1a4434a86208c7300ec31c8f97109a1ca2781c097094d27364e68ea89cfb39f478181bb1d6d3cee15982bb05723cea846c4b3211938f63018e3c9cff06ec73f48ed91da4ba482452439c9617b472b51ed8b7216342bd48ed93a20244476862f1e0e275a899c0930122192a7ccd0b708813cce06580c70b71220e4419133265937ce7cc836e9b6f) (q (ReplayFast.packedGroup 6 0x393a95ac529029a397c0fb817d1c914ac62638e60a52b1f94405874ea4ef03fc8a451f988be398a026c04d081e12b40348805216e58bc8d084411c8a14842fd8e61054e08647278089049e1c240838156a3e3392c921965aa3db180473251e78bf6459c72e832b1c9e02241938e511cca0194187929b106a20c43b3865f01ae034c37786f11cc216e42e38e4907d608a28b3c32b1c9e02241938e511cca019418780ef09624b3a8a9c20300ca0dcc0a990b9218e433c009829c82a700340078152a28f0c3c19383291c9a3954128837322830a74842932aa2530c44888c2e1067943ce72d965d1cb10b1e18882e12cf644a41634dd98a623762800c4af200143262588e5ca16b47b42dd50a7a0da392a84bc015002e053c8428298a1171fb43f7901920ee053c0098298a0ff198c7314f5f88b239727a7c06b01f603627a4d6250ae247c41d581b29e8f07e418a88349e77022418d90b89db7058c7294ead9bae0df2737c46b24e937c640190169bcb343c7224de3862e3992688c205040234447224de19ca20ad40778317054e0cf41708e4e9bb3055c7224dd7896239926e9c45f08b219926e7ce4f1c96394418382e11b9d374612e8e4f04d203ec728830705c2117c2298e632486373e15b8a669b8f03a403a4dc381de13326dfc2e122a536e603d82b3057239346dad3b11c951e4e18e87929b67424c7234dad882a104472c84531cad369e044935c9b43393c4d88e469b2f05e47294d1d864212ec3058d7f1af234726bfc2b1055e398c6f38d7f08e239726bfc3210c1612ec693c0ef0fca349c4044d798c1612ec85b90cf0882005c99d4d779cbe35a60bf8e529acf03bc19082af20a5358607581fb1a99357e6af8e4f263a1de26afc4c9043601ac92680f91c9207dc4e58e449a83180415888e30626466432c84bb096212f43778e591cba398410d8d41000e0944727832d2272379c03a87270f5243241f24d418c020ac418982991a8211646f34d4d8c020ac41898d4d001e4c7a6a6c31300ce4b3a156c601055a3526001800f20fd351604584ab00f13506848871f2d0934f603e8de68f031e047224d3b9c8a34e668b8e529a570ad47254d279062196a68ec8510cb5346618b80ef095a479c3f9912e9a2f058c72481f51a23272c7234d0f82ce394a686d24b241d34161d8809b03e13406a7f898b29c51ce606c87390df533fe7378eac99fb4f9462b4cf997d631641db8c2499e733a45da83c517f133a61de83b917512ee65dc95b697ef3f6c5f54bb397660f145fb422581ca0892673c3a91be133462c895ae930b1cbc76d84931cb91cbe24b869b891e396a13fc27f1e8e0c547a4427f86220c6c7a7412b8d3604ac3978cd1130a05bc0be8163199a337c667809f0a52149466d8ce100e209fa4c2c69b19aa1cbe09586a506960e046a0872f02f642d2397c34b0d4a0e040958d4102c234843978d0900d6027c29485251b2a367c13fc20f099209fa398cd631a3635746748d028e5f04ac0b9816d1a8104ae34d812b0d4a1a9c1a583812d761cbc028815b028605d469081b503ee1cc46cc80ed2cc61dbc40584cd09623692398d0b50d4a0e0469086870d0a198c22c8da11b4a365431091408e5f0d2c34d96bb0d4a0e0416f8d09130a33bc8fc872f216e1cc433184651b4236946c984591b2a2b5e20789d48e630d2c35283811a120b7c4c28cef23f21cc43b681bd0d365aec10f86e71b322b5c6908169216a17546bf966303e6598256bd1f90e621db40de81f72cc526161a586a50702342434d96bb043e1b9c1808d552aae349c85a877388de11cc332415183ee14a40a8472382121c3a34dd2b506961a6c84b8cee8d371a6c39184cb0dd209a4185807302560b7c43f849709221dcc1a590968ee706d43538d931b2e107421d82d500be199468484670376062cb1c8d348d371ba439182690616024409586850d4e0d341a2834b05be2b5c4c28ce70286006c02f8cf301ba21fc8db858b0e3e1dcc9438cf90cc6469437d8cfd03721a6c6a64cfd8d3634f267ccd49037234ea3b9c0dd010a018c67c8dad1a921dcc0fc81b91a764dd46ec8dd7064633ee25e883499f3162c06e808500c61a1433186fd19f2124c34d8dd11a9a37946d984bf03720c8c0fc87331a7a20d410a84bd1bc11a6e15c84d50d3533e60428da71b8635140fc8323037220d469c84bd229a36fa34dc69b2d6e2b5453c8acf0db217b42f5943e99e733e4679866319fa0ae42f684d5159d339e35281b510fe0e046774985812205c40b7815919fe083467381b5047621fc67c8cfb1b9a13444c24ce78d4e050c00d805f19cd33feb2f8d2119de36446b680dd06e653b2673c6e7041a493412484d319f21734263877295af1ba439182690616018c09586850d160d341a2834b05be2b5c6888ce5010a037443f91b71a3206d438f8ce71a0246c437d8d17097a343467f8201106a0c8c1908d0b1a0a0834845806f24ee0922686c4d527a1339e0da8085037233fc9438d0b03f20c8c41a9207097a343c9ba8d1695af1a941a6834b05be2b5c331838119cd33a6294809e99cf33bc43f81b5037a06ec6a08d350412567256bd0971b311dce56b8db88e47347495a877300c61ba41a6834506960b7c1858ce90122021406e803b00ee21fc38f81b519ce358439191b11ad2356c6b28493097a) (ReplayFast.packedGroup 6 0x2612147c28f0559179693a8e5a851f0514726831f052a0a3c72a8dd30bc90ab62fd81511cb2051472690031cbe441472b84511cc60acc15680032b5d44160a28e4d00ce07cc02090af2b5e1c7c1488745106a021c0068e47029a0844722500382a239640a28e4d03e6116c2278e631cae0acc020963701164db27a6c077001211020a8c0b91cba054472282111c8e021c0f981451c9a019c1058e4901da085c72a831f088708648008e6082a302e472e84ad028a39340f984431c9203b40a885311cc2086c10a88879caa391c911831f06e650922e9d0030889054605c8e5d0886392425680ed10ce379c0a88d76888702e472e84ad028a39346cb8209041e08346f38e471cc239540748531110d054605c8e5d095a0514726852902a239246cb8209041a379c7238e5501d2221a0a8c0b91cba03b494a8150817302e46f38d971c92174c72f84430e9e4a34722910502a3051472681511e9a4e3a946c0b919f7343c6f345d3817235a2221c7f119f6398c05c8de7028a3934237845908ca397c72c8e570c06110c29085290ba63982882c4591cb133ee05c84711bcd174e10c8e44817302e473185d31caa083410b82130436392472292231cc2039423184571cae396402091d326dd174e05c8e632b3a174c722820b1c9203941088e47010e086473081451c9a0abc0a28e4d063e019c0f9900f1cca33ec3d045d3828a393405c8e630ba60abcace45d3828a393405c8e6303e63a1c073959c8173051472682b301720394724820b041208347228e471caa0dcc2e991052032001c392807a855b051472682b32b6e398403e871f21961d149468e55042e084c7228e470a4a488cb1140b9828a393405c81f3055a3992ad7c1451c9a019c0f9909f010e391c10882132b5d0ab61598321055902e60a28e4d056602e473255b7828a39340f98219043639147438e54817302bc05c81451c9a07cc25e8e610432086cad7c7811ca94e3e1b98e54a6db597472d52e981d6039c831ce491b2e379a7a6c1f3042e084c10d8e4524464db47304db3862e0d022e9c20b0412174a2f2c2170426174e6d98e44828b05142e98de6828b3d340a2820b1c92039403182191cc2085c72a85e503e601d4865965f1c9e3cec25e8e649e9b034c01f8db484bf186c15041459c8a051412f4dd3a0321c9403e425f81a6426c724820d1caa082472385e504be097472783a5070e08cc54b41459cca17940a245d38bca034c84d965f04be374c7278e591e9a3914729817f1cbe14a42e9821b042a395472383a5070e2a522e9c5e52cbe034c84d825f1ba639647a68e451ca605fc72f85291b2e2aec26a85d29e9b393c10b8211043205a472a8e47074a398472f83870a422a522f2c5e51c8a343c83145e5acbe393c04480d321360a9403280c120c6365c72485e508b24e3c7328e5d1caa0c7425880ed23823d322f2ce5901a6426c06090631b2e3924b2f8e4f0112095413082a50bf607cc73285e509760c7472a95af1cc618843618e5302fe397c2948f2b088a03b43f68e5d203211940a7924324464ba464d55af9b2e392423984711cbe397429480ed1e5556763318e50a9db12ec732506381a60a948318e631bce018c0f985fb0c36399472c84bb29da391410b82110432082c72a8e471cc2392419186f1010e039439d54eda0c6398c069909b04aa392c72994ed0c760e02a76cde71ca60ad4728840307ee53b47245063a0c6379a9e3c53108894ba637893c6828b0304069909b2cbe0a9412a8e4f1c96022418e814525d217946f34145acbe393c18e808901a6426c12a8e4b054a07cc72981451ba605fc72c8e5f097614a479580ed1cba11942388e571cc617b455e41459bce05148508e630976186c72c54ed828a398c6f380e51caa07cc06980632762597c1528e4b1c9e186c72c8e65097650fe79d90cb235d5096043870e828b051473253c7842a39820a2cde701ca395406981451ca20aec80787a52762432cb398e4a828b379c07281451c8e08549e380d3284a0ae46da54259cc212f48358e4b21424f96b2f80891c9d05169e381f31bce021c0a28e590bfe12ec3859063a84a0ae412a8e4a828b087c0a2818d043a021c9e380d51bce3394a12803704c2095412e8e4b08960ae430f90a120c612dc9f28e5aa84b034c84d53c781a60c74727825d2135466603888e301b24934187832f0652393c7268e5104a247b414c87830faa46629b5c4a909824dac72e538f99ca186c30f8e650bca398c8318de7271e56f4722538f84aa392c01f82b904ba393c18e8089065e00bc01492e901b212a426484c11cc23974102935d81d258da974c20d043639249748e608bcb17946e98e588bcb09747278e65063a022412a832f006600bc2fd84bb0bca11149ae931f1c894d763f690191b2e39240fb8f9b029e03ac07692231ca239741098db189a244b22f2c033263e39149e38531043639820a3c25d1c9e022412a8e4b1c8a4d7419785311cc2086c12585fb19ca399425d93c70bca396c0a38e5d06fa040c7248e51056a42822f2c0c504ba097c197821b0bca00dc9f28db1228615c49c753e58ada49ba9e3ce4b1c8a14a472f85311cc2092c017802901b2130c2638e5d1cb6051c6b4cd691bcd051e20a8069007e449438987e9028e1c1a9aec25d1c9e4cae18e8e64a63f085c0ab531dacbe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c3d482850679168e03392e90c3e15f408c8e47010e047408d95bd006a438c3d490770b4639544438de71b2e403c72448878c3e019c08c8e47010e56f485c857d01ae00d44438d791cb1221e22585fb00f1168e06b80c3065a393c128933b0b46396230fc57d01ae030c08c8e47023a046cade8035004e00b405580b703ea07fc7248e551b2e4a0c1978e651bce394472682af0b46414c72c45a3817233948cc8e630c2e112a2bec11d023600d4013802d017233942be80d90c3e39642d18e49020249dc728844b28be185c73145a39cca00b401380b90afa03642d184b109b2397232fc7f71cb5168e08c8e4703ea187c72c85a31cb6197c3fbc5fb2cb9197eb0f8e4d00ce046472380872b7a00b401380b90afa036406d90e31062196c732461f9cca197c0168027017215f406c80db2c3e393408c8e472b7a182c25d861e8b47399432f802d004e02e42be80d901b6587c72681191c8e56f425b85a31cb2182c30fc61f1c9207d4b2c461f81b6365c8298de68b47168c2be811d023600d4672844b0d86187a2d1ce65096e12040168027017215f406c80db0b463954b0f8e4d0232391c08e95bd020e1fdc85a8e608fef019c0438201017642641f383832659197e0168027017215f406c80db0b463954b0f8e4d00ce046472380872b7a1984731865f1cb2114422b845f1cae39746f38041055e39449418e4903ea447c38f8dd71069197e0168027017215f406c80db0b463954b0f8e4d00ce046472380872b7a39943058d7f097639449418e4903ea394c87183f71062197cab2457d8fee587c72681191c8e04741568e5d1cca130426184bf1cb239842be8e5b0c16156c67d88871bce039c0728e511c92059472f8521220a3222443ce47055a397425f8e5b098639842ad84c11cca365c72480eb1ca2221c72682ad1cba130472c860b159133ee6bf8e5119f6214e159907e8fef34e4254961f1c9a019c08c8e47010e56f487188311cca1fdc2628f4c8fef0464723961f1c9a396c73284a9010e56f4033873d0fee42e486590e31062214c2ad8e6109923d3672c860b0cb5214e2548485082a104472c8e5708a611446f38e63056601f2417d0b30595198605c82b1056639447a78de68b47046472381ff2c3e3934ade8027005a02e4732866101b60ab406c8e5d0982130c72c8e610c161bc42d188532ca9168e1568e5d0986398425f8e5b0ab602bc41785a28cc3399433081191c8e021cade81ff2c3e393403390f321c620c47a68e612c46182c3008e591cc6597422b8e5b08a249cc72e56238de256f4b2a4f4da1e600d48cd8e591ca6587c726860b00ce046472380872b7a07fc85c90cb216e059c7a68de6a1e712ec25b90f28cc33994b0f8e4d00ce0464013802d0172588c3618661095212f42588e611cba3f9c2dc46618bf6399472381ff010e56f487180bb106242643b686610de23984b4e81ff020e009c01680b901b216ec2dc8557048a066c72483b90451588e08e811b19ca187e2f086988c3b187430f8698ab7b0c3c019909b2b79587e019909aab7b3934adbc3211cc956be37d959d8d1a1912ac9cedb1c914e3e01b844b2cba396c732938f1c9a0974130864ca71f022c2648e61055a092c0338321271e398c9b58de71b2e3924a12c1fb20014dae300832105660a643c1880b26d54e3e2289274a6db0f9432fc6ef0cbd450619085310c16450294ec4b1097612dc72e8e591cb6024c4375295855a01da946c4b1064642e2911ce55040639140fc91d382c63922831c2af2c3d013672c90630bf617fc3058e631c9a11cc94e8e5f1c96013480b50639cb2103c2568441216e201480b4f999cae396420784ad00d2024c15680b9098e39948e98e4920c601ac07d8f4f225a1ccc1948e4d1c9e395430581f91f323cea831ce651cb2395c6f392230bf6418a911c4ad055a258a8e9ce59095a395c15680b91b2e03fc6f3912d2b2639328a9cdd71b8526162fd965d130926064c08e4d220a35fc72849818082103c25d85fb08821fc43949153130239428a9c041064e198c6dc8e62a23f039403b5105887a221e33186248ba71e0c84887f10e3e1104004807a888712ec221820503f6391472488870bf6174a443c4bb20c6174e15681651cbe14842e9444389760c7404488870886418e3058f9ba74a3932221c089063a12ec03482ad0e7a1fc441a871f0885221e03482ad0e7a1fc441a871f0bf6110e88f8864851f0c7416441519f3610fa0a2c0b9061e0c5c7a78e50817302e472e8dd7017239740f988871c92051472a82170426086c72292231cc2054472f8525029e44143a74151a0c635a20a2c0b91cba0ab414790631bce05440a28e4d00ce07cc18f9153088639128a9c1451c9a019c05c8e5d055a05440f9831f2172433c1b9829d00261c3a0a8c0b91cba0ab40a88e59028a393404380b31c8e084410982151c8a395473091530a4a117472f50638172397415681451c9a418c0438003001a391c10882131c8a39548e991e2a0c7221c72480b91cba0ab40a28e4d20c6398c15995b71cc201f439491059016405a831ce650172397415681511cb20514726806703e60c8485c90cb200742bc6e9c4511cad221e05c8e5d055a051472681f30416082410688871c890ab607480ed20c50a3e2fd81511cb20a3c6f384531cae054472c965d0172) (ReplayFast.packedGroup 6 0x450429488850242398472f877b055a1d4c72e91db0335186603c8e5901763934305811b1c8a041c013802d0172186406d82ad25d2185406c8e5d1ca20dcc26184bf1caa394c7308e5b07ee45cc441461980f2396405d8e4d0c32187e68e8e508c33046c72280bb1c9a048472983731caa01e472c84bb03fa56f4043806521c620c430580b926cd048603c81211cb1185603c8e59023639140838027005a02e406d82ad01b2397426184bf1cc2406c72d40bb8176047601982a2817700cc84e8e550176398c30a811c824312ec08d8e45010e07f408fc1072b7a1c3a08ec0791cb2399425d811b1c8a07f404380652b7a041c01a803319ba3944974909b2cbe1cd406b8e4f0ea60e1c0cd855724dd02ee08d8079031a18acafe884d0c421a4c09140798c3e379c08f85fb023a046c72295bd004e00b405d8e4d06e639547298079015608140fb81fd1cc2392472384c907f226c49418e4f1ca2094415790c5053101e608d8e45023a02ec7268e5306e6395430f8de70c32047c2fd80652b7a00d400f8027005a02e4672874d0f9e394443783f71cba0f941ee82ad0dde1b0ca7780790566398c30986991cca048472380870e7501e6016811b1c8a04741b98e552b7a047c2fd86190c3e379c3a680b91ca61f3c72883f710de39741568da71c9e26c4723808700f11f3e30f8de70c32047c2fd95bd25d20abc6a480788e9b0ca41968e511c9e4ba41578da68177187c6f38619023e047408d8e4500ca00cc30d829f2cbe426c7318e511c9e0cbc97482bb1caa080c05d929b076e1ea4b34461f823e17ec08e811b1c8a00cc6cb8e4903ee1d3430f8e548e9b046c7228d971c9207dc30c811f004e00b405c844908b2117c0408e5d1cc603641568329065e39947288d4d1c99187e1b98e4d2136459c7af46198c32379c732861d88b2432230cc6190952047c016803301721874061861f1cc60aec1598e51225a393230fc61b1c9a399415784b11ca2214c72e461d8172426c72682af0956394230cc619015e01f230cc6191bae397230cc4a9020e02dc08d8e450e3e1d140a78073023a115422b8e5f1cc6149473085a31ca20aec30c8ead0305186639387a90e3e424405784a9023a009c01680b901b21864726832f2c5a399472a8e4f1b660edc05d4619823e17ec08e811b1c8a009c05c83730ef239549268e4e8b47046c7228027005a02e42d1411f806a047c22545a3a34a040c72a912d06e63932142c48f264e396a08fc11b1c8a56f408384a9099213142608e611cb63974102808b055a1fac2608e5d055a046c72280650952132473082052b7a131472d808b106a1c7c2928e5f089e117472b90af1bcd047608e84c91cc2046c72284a9040a130472e82ad020e56f42628e5b01161c3a08ec11d20321c9430e8de7050a393408f8e5125d242bcb4285a2823f02e408f832709550a1630e8de7023a4064392874d20ee56f430c82851ca202bc08f461d823a1d3c40584591cba454c7288dd7023d0a16ade82850566400c7314285850a01d230cc2af20c60a160038296823b046c72280b9050a395430c80ab016e07dc08f8e491ca2365c6f3811d1c9a0abc30e8e5d06fa399422b91991cc51876ade8035089617ec14d91c10f050476197811c8c33046c722810702990a1608d8e45020e080c0a6411f8236391403295bd020e00d408f832706520c947328e4d1caa393c1018089050a42e41568e5d08ae398c3008f1120ee1d348f14617a10a3c4208fc11b1c8a56f40838027005a02e406c8f4f01b603fc6f38e4903ee053438790190006474208ec02d004e02e406c811b1c8a00cc672820503ee07f47308e491c8e47f408f861d054102ee08e8e510176337472644aba53a399205dc11b1c8a080c04480652b7a0dcc30b84a9099202ec7308e650fa2447208ec11b1c8a080c04480652b7a00d408e8e470c32396c30f8e4d06e61f4c14287cf21720f2c1e691f7095612d41f486ef1c92397473091b103463ffa3e9c4a909924a6c73087d31cc9187e08e8e470242047c0198ce50c3a187c06b82a08fa71f4c88e461f99ca0474723811f024218744174619823a391c090811f006a3394262861919f6393230cc4c50c2f046c72295bd006a09441b982850f1e0b2a142d0cf22e23c4208ec11b1c8a080c083811d0336155c14284c9098a39842ad8e5a850b56f408d8e4504060194142929b10623994417857d8bf6196a142ce65096e3ff472d411d82363914101808900ca56f43aa9099219602ec73284b11cba113422c84571cae379c8fa8e628237399430f857d0232391c043811d023656f467282851ca20c941938e4f1c9a18643bd8d390bf61de46878de70566398c6bc86171cb135e6726806709761cd415691051cb934e630c857d050a39441938e4d00ce0464723861f010e56f487987351a1e394c6f380e523a520be01a844a8c330464723857d050a39441948e55064a393c1c383271c9a0944ade882e850b15f406b811d023600d467282851c9a186472c8cfb8c3a112a30cc2851c9a4ba46878de7097600cc08d811d0c320464723861f010e56f401982a30bf61c2a30ccce50576398c15186192ce90a1614282af1afe0ac46f391f91cb1221e8078e548b47374c7314285a5d256f400f80330b4612c425d8e5d1cb2113422c84571cae379c73191f523e2)) (q (ReplayFast.packedGroup 6 0x1ac05c8d1d1ca2343c72283731caa0ca426880d8853703f40a88e6300d602e414d8f110562393c72884d10e6505160a282a71c9e054473193a5274239441838e4b056e0b845344145853a396425d8151009a39742328e57081e110485b80691b2e392401680b90c4a05140ab8e4520d6597c83681f71ca2393c72a92e91e7505160a8829d0c4a013472e80fd00d602e40a284d12c590c9e18b90b8828b0544731804d1cba119492180fd11c602e46d88dce809b35dc026822f053a39640a88e63055a12ec03488e31b2e1f94402880b216e110422284150a4214a472d8e611c8a0c9c26381450e79013614e8e5902a2398c68c8e5101f60ab425d88e301721894896804d1cae11a472f87e5100a42dc2208445082a14849588e5a809b0a7472c81510c4a398c47180b91a32394407d912d1b2e39240268e61098e1a6a14ec29d09820544332429d82a2398c1e5829d1ca20ac415b8e4d1c960f3612a9664853b054473188e3028a365c724806b017203ec3998f4f225a393c1948e4d011209446878e5500ce39140fc845906e6397414e82ad219e4a321e5c1511cc6238c05c83cb1c9a0f3472880fb22590f3622c815128b90f2e0a88e6311c605146cb8e49079639840fd84471caa15f472892e9079a403a2bec3cb1cc2111c72a86f102a2398c471814500d602e407d87331c9e1de43c187d52ca9111e25e81511cc6238c6cb8e490172358472883291e9d0f2e0a88e6311c605146cb8e49079602dc0fc81f51caa357c72343cb82a2398c1e58e5125d218746a643cd80ce054473188e300d600b43d287a1219e481c14c933d1cb6092c725842100a600e21e5c1511cc6238c0a2806b017203ec3998f4f1c9e0ca472a83cb06e637921e5c7790efe1f443bd87f5005a02e41e5857d209e111c1e6457d8ef21dec859825107720b2a1e5c02d01721df41e584479c8e0e0c83285570ae2396c25b8dad090905460a8845f1cb105462238e511bc6343c72284711cba365c72482ad1aee004625681f70a5205440088f2a888f39942358e5708e239746cb8e4908be01347378e611f32396a193ce49017207ec0fa8e611c8e131c7a485710b6505460fb852902a1097e9c7825e8347106c21085e483370abc974916e82fb3914101878082a70c5c97493a11c9a35fc8294121a50e391a08fc0e52b25046e47192e91ca20ab472e80b900e604744378e5901ca3924722811b0a52397c0be8e528237391447192e91ca20ab472e80b900e604744378e59015e02ac056811b1cc244ec261806f1c9a198430190972116110208dce4511c64ba472882ad1cba02e4039811d10de3964057811f02364f1c03786031c99047e3f687f120321ca49b780051b7104766f380e51c923b6c72292e91ca20c9c72683291caa0dcc1598e650c020c94727877921221c7c3bf901901560534002807a823702e406d82ad1cba238c9748e511cca21bc06c8e59097e275420a8e5a8177046c05d8e4e823712048f982a681771e2c05d89d9214d02ee25b87f31ca215f49d24079889a395c02084571cc6238c2608071099602e406c886f01b60df472880751c921c7c39387f30f523504443402d806a01e472c80bb1c8e00b425484b9096639842238e5a805b3994016811d1c9a56f403c8e590c165224949402d823a39340a98e6100f2396408d8e45017214a472f802d055a4ba40cd8e5d1ca2035c2e185a3064a16cc7328e4f0c163c447c88618805b01e472c811b1c8a14a472f811d1c9a054c73080bb1c8e041c013802d023e07dc101814b1c9239546cb85c51bce185c7328e5b0c16105409091fb1cba21943f69019256a394a090c5c50186035c83a900b07aa068c9e8411f823a393403c8e590c42395408f8329065a39447278e65011209443058d7f2685047e08f861f1cc9047e08d8e45023a393408f8e530c42395403c8e590a52397c03295bd017242e439e90cb0faa190c3a681211ca20fdc9b68e6482430abc090474d823a393405d8e470236391403295bd0066369c1458e4f049a0e6c4cf89b11c9649f416f83e920e63942321c29100fa35a2310c11b1c8a04747268373023f399408f811b1c8a56f4083870f0c3f01e472c811d1c9a182c0a98e610176391c013802d01720224045822f1c9e396c263857101b2450c32193fe823f047472681531cc202ec72380791cb202e406b811f0112022c7278e5b0ae239942dd86430c164ffc117411f8236047c722411dac3e04741938e5125d2046c722832f1caa080c8f346198176391c03c8e590aae15c44458e5a8c2f131c8b14615898e111e2b8848c8337009c01680b901b60ab406c84c31cb9054e01981531c9a427472a81531c9a337472892e90236391410280330546479c84d4153823639140a983730c2e39520a9c19b1ca201e472c8e650c16111c08d8e45040a14c4ade81070c2a054c86346178336394403c8e591cca182c22380bb1c8e046c72295bd020e009c01680b91ca60fdc4d88e4f0112185c06d82ad01b2134472e4617840a14c43f5444780f2396408d8e45020e0c941948e4f1caa0dcc30b917e83373994974811b1c8a081403c8e590a6256f43058d7f2412595c223412182fe379a05dce650176393403c8e590c3e186406b80791cb202ec726860b023639140fe810701720c941948e4f1caa09448a3838706e6) (q (ReplayFast.packedGroup 6 0x5f62e2861682a700fc15a96368237046c41a870f0e3e46fa08dc0bb0346391406d804d1bce02240068e4f029a4e5480c8e570e4a42ba05dc1531cb205f405d84c91a22398205dc1531cb201346f3811b01763934157817d034639141018e55017201c49268e4f06264ba40cd871f0e4e42443d48779067a36fc2fd82df1c9641a4225419b809a379c08d80bb1c9a0abc974807c82fb05f40a98e59023602ec7268313009a379c15792e90336395c02096371a92022c32f419b82fa046c05d8e4d062601346f382af25d2018c0cd90b91cca0a2c2fd8d488517054c72c80bb1c9a114411786011cc5066e0268de7023602ec0cd8e4c84bf07dc724417d82a63964038811b01763934189804d1bce0abc97480b90952068c0be8e55249a393c6eb8e5d1cca113472b804100ea115c38f8e63212218043bc41a3805a02e40ab41539cca01346f3811b0176393418982af25d2414a0a8cd671cc9051603191848177046ca4980bb0656393c732811b25d201346f381451c96054415d8e6308ae118c72c8e571302054a0a8c30f1cca0cac727832f1caa035c974804d1bce0544891808925d201346f3806301721e2c3f087f3106a3d1c32e820703fe392437783c71cc2391c2e385b705964e342ab80172786396a0a8c30f1cca0cac727832f1caa01346f392e9097612dc25e8e591cb6398422b844d1cc6395c8fa871f0e4e1ea480783411c920fa42e391b1036a46a430b8e46828b00fc15a80750e4e1ea489440bb80de046c0268de70172051472e90ab1cb6054472c80bb056a36d20a8c1451cba01bc05c84c101b2238c22b8e628177051472e806f0172120405d8e61098658b432440bb8966022c08d92e9009a379c732831701761c2cb1b85fb007e4a6472540bb809a379c1038e550176448a0a2c1450236132ca2e41458236051472c84ad02a217ec73283171a4d054608d8331009a379c94c8e4b007e0ad46e387270f52378473241458c36097a08dce510236398c0d181451c9a186c9d2414582a239746eb8e651ca205141458e4f0632054472e82ad009a379c031829b0516393c1288e531ca2051405b922306520fdc1a88e6505be1e4a14dc089259d0a2e0268de70516394c1558e4b02a239741568e51034601c403180b90e660a6c26484c508060fdc7308e5b1cca392472a808b064207e4800428b82a239741568e51034601c40a280b91ca60ac4399829d095213242628e4b1cc2396c732824d01164cf4190907707960a2a158ce5302a239741568e51034601c40a2811b1cc601346f380630172393c04483190ef2433c83b82b70562036425484c921c639841e5cd1726523912158c093056223a215bce4f01120ab40268de700c60ca47328e5524464a32158c6130c990a760a88e5d1ca2068c03880b90e664e5426285e482a3054472841a38236398c33181a31cb201346f380b91cba0ac472d82b71c9e02448968e4d1cca49d4190829d272a0aac72542b79cb205140268de71cba0ac472d83cb0886393418c82b71a761c4a221c2c50562046c2218e6287970b141588e5b1cb2397408d8e6307963934221d3810c990f2e0a2804d1bce44943f490b304a20c643898e531cca488c147832922190ade256804d1bce0ab40318e5307ee395491183731e76433c78842b1834602e4049912d1c9a397472c804d1bce3994190829d0556392c158834b22ea40aa158c04d1bce399472e8321053a0aac7258ce505621bb417f8282856301346f38321053a0aac725829b1c9e110c73084ad055a05142b389631cad0a6e1929350834739640a2811b1cc6068c375829b0cc6399472e82b11c9a18f4abe42b185be12a40268de706420a741558e4b05ea393c1288792853b01346f382ad20a50a6e08d81451cc639940268de70cc6397415695c90952018c14d8e4d0506392c729840307ee392472a81f92cbe50fc727429b809a379c25483211ca6100c1fb8e491caa07e43898e5b098e398480b86f1224e20220d1cce50536068cae4429b85be05142548ce51cca1bb417b82ff1c9e392c12787928347471c7294151823641fa0a2ce65023a39343058e590236398c22b8451130a395a08ec5fb2749046e08d85fb1f3647b408dc04d1bce046c0378e4d0566239408d807100de18ac312411b809a379c08d82b305720514726411b9cca238c0268de701720544726811b0e660364727811d218a1de20a8c1511cca238c0268de7017244b42248e590346397425f8e5b082a27543f8872920d6475c72541a3855a068c0a2415182a23e6a0d1c04d1bce00fc254802d0172480403a8e5b0e3e131c3f38e611bb211120a8ce6511c6013405c811b0e660364727811d0ef2424438f811f809a34f208dc32111c601346f380b901ae12a408d87051cb221bc26484c51cba398472d8d4526d6080410382511c8e3954727839b24fa0934725411b809a379c08f811a828b41ac725404d9cca054473188e300d600b402686010bfe393472c84591cba0514725805304aa068c01c414582a2398c02685ff1cb2180472685fb028a030c6e882a0828b0544731804d0bf617fc72c84591cba12c415686011c9a0a9c727831d11c602e42298e57099a1cbc40484c50f5244b472882b7222101360268e5d053a396425d81511cc6119472b840f08821fbc83b81451c9a0c8414d80fd11c6) (ReplayFast.packedGroup 6 0x42b2330c32f235902de07980a4815f14f440c881b0fce1dac21f80b7015e089a32fc4b90a4210fc32cd6b90a79190e15c85ed00f63be421a4621897e123230fd627219a447a30ed66320fa45f230dc10b0e8118660f6805703d5185e045908c8c27217433b85f08bcb0eb4b4d45c380ae44c22dbc115041206ba2d1c2770c6652a22becba3175d12ae329864f1645112eab38cc0888f0694706928b2cf9110e31d9606879755342f9430b85aa0ea418543c790721ebc98885f286fb1a8c7fd4351970629dc57693a717090d06218937e865719dc7f743278d5e1ac45e442e5876207aa165d2d50be90b1e13b8acc8577164c2ea4245848a479215bc093098e49fa03cc0791d3a3a441708e9a85630854a8e42ad875e490214ec34b08090a6e1d783a703590a5eaff8c5f01b10a2e329919084bb194c04b858b28990936175915706d50486090868f2c19052629c923a8243093434781210d22052436181450b2231c460c964728ae482c9f3886b0b321f142bb818d241e2e2a126c24d029204843488c711946515c2cd920b27ce591c1d5825c84bf404ca6d41458756051212ecc7120ba328a126c149191d0896b2f8ffd0c490526354814910d61b243198abb0d521b2c29d8ab082a30de429288588293054409086d9036a1a7436186a90f8a0894126825d06ba0f1412f853b09be482c95593e72a2e217c434814b0292166c2ed87b906ee0c849de885b05921d5c0cb425f82a2048412e83c506ba1b0c112824d0f8a06d4347825f190a164442d818d0aee0a2c2cc8f08851742c40879178850b18f44dc425f8db21a74142425d8d8604840a88225049a203436c869d04ba097c64282858b0251d208dc68d0d220b5408d940f0745097e406819a84bb1b0c348868f03362c5c60383b10289093658683b1049a565412e83b5077a30bc11c911284bb518c977424d8f8a1ebc348868f0b2205145ff83c516d6437c9078125031a15dc2bd84c72b3d089640682250c662aec0cd8ab0844b2034b588b7703362daa0d1c3bd29fd05460a88bdf03462becb588b4283472f7c090815121ce21ac4068bcb084a2efc0cdc53b028d05465ef86331511051e26f84310b0e140a0a2d21d2ada575ca7a41218d8604845c8886b0f5e1b0c65d86c317ca516413b8ad482431b0c64a8be50d1e3f6c29c853b247631da08fc21b0b71046e16a864a820b0eac97040bf8db61a84ab840bb81d60c9a05cc3af081101e603c8f9505ca3d4a03cc2e705c63d2a030c2132be500b607691cc801300b4726800926564c72026c3810d9e060a016d5b7001302ec004802d1d5a01e2016c02d1ca201346f382af00c2393203cc009009a00b405d81051c9253b472c80c31bce02e472680791cc902e605d80c31b6a01346f3802d1ca202ec06d80c3017259cc38f87270f161ea405f8e4f1dfa048472a40bf8e4e1ea438f87f3005a394405d80db054e17ec7328db3201e0fa472a95650dde1962030c02d1ca200240268de700c234aa016c02d0011018605d80c3009a379c0168e510576398c79a94ed1cb100b605d80c3017212aa004c11b0012393401681a31c8a02ec06d80c3009a379c84d82a520da392c15a82b91ca2398c08180ff0c3639747248e59028e219a016c1a31c8a02fc12f80bb017e047c38f878b034639140fe8e470236002472680610336394406d80c3009a379c01680b9028a393c09090a6828b4a1c11e89b08243093c16340bf8236002472680610176036c0268de700c60a2c84f40618176030c01680b919ca022404580871c9e396c723825d07364a1c4cf90650ad634141fa83dc8013046c0d18e450176036c061804d1bce00b405c800900c2392c12680bf0e3e1c943c5876d1ca60a7472882c71c9e05141f483f91c9207dc11290a1036a021c0904145809a379c05c80611c96093405d80db0186046c00480bf0e3e424414b878b053a39441638e4f0532068c722829b136238040fe8e4680c3002405d80db053a394403083e91a5e02fe004811e80c30a7472880090236068c72280bb009a379c14d814503ee39241be811f0e3e424403081511cb1018605d81a31c8a07dc724837d040a39840fe8e470012031405f80bd005a01841428e5680c3018420d803904960a642fd9176823f02ec06d811e828b00240a280ba853b002408d8e5307ee0a6c0cdc1a31c8a02ec07f8e4903ee051606d804d028a379a004c11b0346391405d80db018a030c05e804d1bce018c15786611ca2398c729810301fe0fdc72e8e4903ee0a6c41a90b90e3e42dc857819b1cae0024002870f052221942288e58853702240438da0833702ec06d804d00ee379a08dc1a31c8a02ec06d804d1bce018c72a82030336394414d8e4d06e6473c08d8e4a8537066c7288e55009a379c8358e4b007e02ec0d18e450206397410180db00c6597c7278f3b21964a520cdc04d1bce066c15a82af0536392c12a8e4c833702ec06d804d1bce068c7228e550406066c7438e4c833701346f3819b051700fc72582550176030c84d419b8346391472a8203009a379c03180bb01b6427c72a81a31c8a02ec06180890006003c727819b1c96095c14d828b0e3e424414e93b11c990a761b98296853702ec061804d1bce0abc84d8e4c851702ec06d804d00ea379a0cdc1a31c8a39540268de7056a4f9472683731191)))) (q (q (ReplayFast.packedGroup 6 0x1f9c4328eeaa0d3049400d86d727ee25224bbc55112ed3e7e0fd822692ef01b403589769de341a427a806d00d60624013823b01a125de4bb8188919b01c4035835526be033e315955e819b006c06780cd077a0f9446649778476009a486c8cd00e201bcb3383730a523dfa466c06d119a3b9c2948f9e919b01c4037806d2cce3bc200dc90d12ee18f400d854f00de01ac71a88cc921b153c038806f003624347accf591e7a182c7b0490d921a2332014c4d50cd1006e00d8029050d3f2e26f8fcaa0d7164c91e46d78c821b5c068454f8a9e0342834c55101a13bce29d86d49c4b0ad47124b599f6e3bca2a7c38109aa01ac320854f16b1418e2c993f2a0bb08f4ac1505385b60e8a828c05f2a21413e9229248a0971abc3588938a08701ac9b84181939606026a4cd4906da19ec340925e9fab18bc7ea4ec18b2e146a744d0d506f538fe1db8e3f2552393a58bcb170a762c325c0d4ab2d8527365c089cc9cfb39f40dd81b91d8139f600481b71d1139ae04793dc970339f40de81b71cd52dde5bb8b809cef02140458e76a06315b42638426a037193ca0d4fc387520e727dcc5430b26146a7dbcfb90a6214947db4fb99f7214a47e1501389fe197a616c4e7185910d627f804b086913ce27984f100713e762948f9ca0171bf42dd433f87d60cfa801c53b157504be021812ea00312c42664fff8baa083c2e64fefa1c21354ab44fe9a33611da7f0c059050d136e26d86689fa30f743804f9b8db21b746144f998c9e48927cac25106320b227c8c5e91f1f0b4c3234f898d46162409693629ee713cc0914f5f810e43ea7a9c5251a21387610983991c392dde5c8859b16ed3d3ea3e8cba9e9b179c2f4813e9e974b2c3634f49874e0e7279acfdb1fc2502a795cf2b13e218b44f74f2b8c5e18cc5294f118db2498277ed68b15353be6a378a811db709cc13b8af680ab015421d4ead8b0e511a5bfcb7f0a762dca74ec6930c8904be08581bb025d3a6e0f381f10b22571a743cd4906d939be87482c28797194419a82730795399629085251de1398e34886950c4522ee3278653165d1c7613b8deb0c5e53321f0c3b1149e0ec451d871d14a61ae41f08a310b0e137c50783a914420d5c36e8e5e8e3b0ec445d8e51149e0ec41f08a310b0e193c1d88a3b07c228c426f8a0f075228841ab86dd0d461c7443d90c31cc90f867318e6f0dd61ba42a192d921c2135428d868f0d2e05b433284770c7a0f84a8c4e6f8762283c4f8842d1cc60ea451084d5149e199432782770c561b3a38eca550d6a1c72732c3b1075228841d68a290bae191c9a38a1a9cc70ec45254e61824a477a72fc64f25d91e2e3c583ee9cbb0edc8de8f0a9cb737849568f0a9cb34b4c8218de08f870edc3e18de09caf1ac49af4e558c9e2ed2729c69d2315394631e8d389c9f1ab431886c89c9b3f449df4e4b9bce060a1f0c6eb09820f82724c3ef21de439a6f3c0350046050a013c01b004e01ac6f34e47858a3c1a722c32726bd38360c7952f21bd38062c4818f09c258f41c54b5980e211f2511cb59144604b46024de78286061a6f2c21f2be922561f787d90fb61ebc43688949bc73e2487c95d49bc30edc1c54dd9860e0a9c7084dd7836e56d267cd2bf06dd33ce6798cf89ba7199c23886688a6b139c2cd853497df501c35e8bee827f04dc09f80389a2f07d468b48838c9e220a6e8c1f52279373e020861e802303b40084dc781da1f926dfc6332d5936e607396849b6b091cb364db3875e4fa242ac6d910a934e669c92f09b63162491b4dad855e4a3a474c59311d1369e2a58984848b135c1224da1895a46826cbc2fd20a135fe2f08f7283d30d2c0f44d798a4258c26bbc1b72c5100c6377939a804b00c401245b7839616da0d9c211036535a607b92029acf1b64a224d618d4248d26afc36529f51a0e35086829a9b0eaca7846758d4619d26a4c6a12859351632793089a83162493449798a8e25e269ec5952be1215635188549a7719449da4d399f1e54e2697c58d291534ae2cb941e804b00740124d27875a56fa68ec0f3240534660799364856315c41584d1781be465a688c1fd2d010b8e171968281c303849624d0f84264932396c0e10e591cee10386f10e750cbe19782a4909b1764316853b10991986989866125e11c3e387830c8d9b4fc43664cfb8a9a4eaca914ce58f7a0dda66ec6bb1c7d3216226862497930d2c38795be909b213436a42c18c620a4416049d988fe45dc23e499f89d658324c2c13f0872145a4c0d3a7290643fa4a3c6b5077243f49a9904691d3151428a42ad8b2a0ebc4a382ac91cb10dc289488b8a8e48ea444c585031e544a443c5952061221609295289107161ca3f486f8d3a4f6a433c5952d5d183e2ec860e90a70edc1c581b727c52136a0085f0905f164c9854809924e10b4983429d875a0a723f7c5d508ca060a3f4d46f12051f860fd81f911111f4e2d686fa85e7025c2c58fe905e51f4604490d2870f3db41c38f748f9f151480447a58bb20d020c0d5fb03011e2e82583768f071ac43c0c69d21d91dfe35d83768efb09dc2f9477b8dba0d7442f4779908e183a2f9c6a310c61b9441e87b70be51d36328827910721ebc2f9d6bf0be51d062eb86468e5f4b2c9054713a05602e2387d10f05051c2e25688668e0b07dc11346cf86ae4d6234dc62d0d5a) (q (ReplayFast.packedGroup 6 0x47a4b1c8188a2532b1c3188caaa24331543188aa6a23b44748905127848e555a888d111159d44961d79486a2473d3c651512195b618c4662511d8c5a18cc56f51118c6232da0cfc22d075e16440cf91108a3314542308518a237099432442bb8a8e091c15d5111a37659f2887c6930ae944361d7933ea20b52cc53b50fb818254327aac05b03e10ae671882b91ea92f261d68bc8a1f3134426c80d8a1e70cc433350efa64611e2876d53d166143a67f38664a1c716fc33250d5842a15ea7f0c3051fc20c22869c4d301b143260959088a18f5a5428a42f38ca60bca706c5851c19431621b813ea16b16249234245a28609124c5d0dd131643f2858c139007142b636c906699f3137c0968cf90a0942ae1d494aea1530d54a6e507da0d641f26f2d1071bca1bda853c64f0dc9428e2a385930b9d4286075827d29d50e2e1e28fdf218621642cc838b031a4e4a84fc24101714266096935ea12f161c437486790f6430c42d42ad84824b1c156886681a303449775011861240447f04ea39d461bf2814c6bf0dfa267410d8e830dfa25241968ed292871bf438086910d1a250c1cf5005a2261c0480692189f5f1a9c2c990289f4b0e9cb3c4fa386aa1a6a14bc5930a8e58043478fa32a8e0a5a7d1c5ab1bdd08ae1d5822a9d8f4c5c2b14ea39d8e2522750c0c320093a7e2cb92170a2a13bc0f74d3d87f61bf2445c88b1a7a12442478e9e9a7b3e8c24b8ea091173a8c7d784931f4908ae09e85970476151c0f885d52b463b020c3c18b030e08ac0ab456f842653ca0f3c5971a7a222c09e854704763b042ea85cf00b615bc0f34235869e0d1c11a954501b13aee1e98ebb24221bf275dc3d3017208b490d8ebb21231a34a1a508daa8a3f62845c62b2d61421607a80a49fab025c1e5478984e64e9c19a88410f123f52735c3911291006e00d8e6a9e9b006c7a6413f803604fa687c01b1a1d0ab600d82ac856f006c15b45e38036178a221c01b08851c4e00d8712852f006c14b5081803642aa39cc01b0e71360600d8d809c27006c709507f8036590a83ec01b29f90d2600d8348a0ef006ca275075803642a2839c01b2c05353600d8d4c846f006c11b506b8036469a834c01b2b35413e00d94ee9a57006c695504b80364c32399c01b0e65410e00d9280a057006c926502180364a0a4bcc01b12f13fd600d8ff49fef006c9024ff1803647ea7f3c01b23493f9600d914c9fb3006c81540d9803603627e4c01b1fcd00e600d80389f7b006c7ec4fb385aa3eca7dbd22b05aa1a54346864920420ac437d4fb392921bea7d4c6511f513eae4d0922a9f5309e47c44fa788621a0a7cec81129853bd619686fc8ba317442698ef49f1b4554a6080a49deb006c74185a70e0258242e84ef380360ebc2c88e830dda1a1434387d30dfa1bec322944f0ae20d3c11e968f20ba59f488d86689de31c0437d868f0d1a15dc4d88646909b10c442649778b4e25dc69187010d1e191c4d896508ba3091c2e84eefa54619cca5b4eed91064f5a775c2770bb20d54a3493f49dd34b549d34ee78aa65582769c01b2bfe3f94a024ec7865a09946fd82629d0b03d40f649498c922524323434d80364c4c978821b0d8617848f98f072d3a3ff46fd848d249a4ffc7f896a300460d348a286e9224219a272bc2c50c9138ce2f091f32d3a3ff424680372909382e265849e9bff006c33286671d0656bc32291a50d1a1bf26fdc68f20621bea6f6c3a9209d36de1d5934a89e7006c27996410071348e3468976938f16342d387010c8e25dc1c893ec934b1a644d0c01b22b1263616d864692ef169c37d494b868250040a349498bce59224a1c2b10c89090e12184089277169c2e749398db63fda497c64f0a8124a61d790a281a31664433401b80360342490ced31bf60aac763491589be1a0a015d38b0145006e00d82470055244e3178f0c921b163c91049079d0a1514347939c919b382c0de8dec913f12b421f489b8aae123244ac557032d21967e48f8d0c063ef236bc3b72bc23f5a0f3c1eb252e079a304c64f19e900ae831802a8a9f0ec418245418db6582a20ccfb71de9033e1aa8e56819b11b43344071815601da037d0811a2101b626f86d9254500ae2a884d50055006e2a7801a80d7162477940278c9e3eca00dc0d10832009c4bb891300d601b42a881890476410c10f81250036412c49c854128822692013c06b00da15440c4823b0832009c03780cd120e087c00d807100d624341da93e31b5614a4292862b1f5646c423e40cd91361abc038806d00d6348c36b91b10b4e11f448a862b0b0a2484327878080df009c2a8892f019a241a013c4190d5e01ac0368551031208ec10f9043024a01c40138541019e182436b806f1f511b5e038806d1dd23bb42908eee8c131abc038806b236211dc23e842d0c564d7c364867f06aa21ac4a1883926fd01be00d821f0c1201bc038806b121a14a4292894b1c663de47d591b11f4e03a44a18db726d11826038806d112a3e7477340cf803601c403583b507de1f6c43680cf0d911506466889f09aa1a74038806b20d611f42d3862b1276250c36486db0b0a51da20ccef10dae01c4037806d00d626342a590430312049409e821f282a24a44d0894906aa1af496987ad20d20ed44868d231dd237fc7708eed0a4214742a089c70e2220648d886090832) (ReplayFast.packedGroup 6 0x3bb45df4661909e1eec78546298bc21b0c33091f31ffa18a294fc3d525e1348e358835d253d169e0618345065a169a0f8c4eb1a4607c29a9c58b0b06290a921c6af24854d461398f4086870d0c20193499f9217529a3c6fd0e021a34ac040278862009a802d00526870f541eb933fa1f2486299ec09716394cb60b98e4084c30a8cb2f82610c8d4cae8018ad2a63b2b3c55895371dd94c5e7de9600a62310c463a52d99e0e4c4c97882cf25b13bd677a91aca61b55cc4ec530b8b16294a8afc69f22bd4c2667e8cc6a03b19dc80e51ada35a1bf280ec6db0dba19e44e2901d17f93aae5898097146139ce7398eab00113e566ff8ea31f2a4ba63468646a5b316ac1ee52cdab8e419410a8700a597191c32485e709194b1e2438644a58b33c402b830aa35b46b437d52bfac921912955c64f25554ad695a8ea30cd21a34ae68646a56b3a8c310959ca22b530c88a52b18ce23d02956cbff0a76301a7cac6670cca573401b86209d473a8c37d4e2f8c564bda3abc1f5021e065c3ab8f9497e7161c5ff4bb397e638bc5d952ab8ca62cc2954c6d90db632d280ec43128060d0280ac58b012e4eba1f2c39d07ca0e7410983a298bf15443758c5e9f5b118c2ea4f87ab424faa672c1a50b2213c4245857a98a7035ca0c45ff8c0217fc7c3442b8d1e1a342154bf3983e314c1db8be48afb15f4b504ba38d6e1bd4672888e8afb15f41e28ba317e53dc636c950a9ea31b6436d8c6e986f193c61b4ce399c60c1261bc653161d2fc661b8bf107720ef45d04f418d3e405260bc6db0dba305a4e2c6db0dba304a4ccc999138939b63108ffd08e938a606083e69bfb00dcae64df9812e4d226f4ce291bd123364668dfc9bef37dc1548df89c7b3a6c2044e29939a0aac7364e258b165232711c5932039180e71186010c063eb2711cf790bfe3e1270bce3d1c4617fc71442318462036214fc29f213a102246ace2511aa385c1578f509c4b3dc47128f409c7b180471e524587f64912952c03d00760022951c0e50451430664c8cad0b36331a7ffc0d7218128f62c1858b14793fbe9518c309fc7164c28d84d5247e3fbc7ff8fe2a54714ec61e4a078b16281a94ec58b143d4a6e4f585851589375eaea8dd721bd4a66327886ea52f162c2c18a14a323161c8c84a17942e16145ea5295a1ba2e92309c6c910d621b441c86129277163449d52938dba1e0a947c839101a17c4945c67d0a0d4a1e29d8eeca1330d5484c4b1f962a14ec58f5281a50207aa941cc7d0a76326a940d5fb2add23b695e88eca4ff03a403b4a078b06281a1ddd44316d5052e1dd814b06f149f61db8de1036e36aa0f8c6c303e21a6293ac58b0f0530aeaac8c2aa4e70eac0f3527184ee516252eca5d2c3209cc573514da29a2e421e6c4710799069e1b381a6938f348c4e3505d875a4172800c0ef200138fe3568e3e97df1abc5f745358d6a14d2171c0dd05c50cae337832a8e17039438541f18d2207c2862d2bd21893b9e2ca8ee69cef021c73b41518d6a0542875c6a321d513a608884e88c271a7c309526f8db24a9246dc06311b5190e01f8642888f1644223461780d2185a145c58b051536060468d808e5707fc3954d5f805e357a195c6df0655046e1d4811a9e8f03ac7a3402d83f600b2934c58b299149863519468a4bf1b7496641f18d2e07c4b284c2d80be10ea070c08501c130ae6168c2aa22b4454643524d8b1629420cfc0c1033d491e2c38ab092b706944ad488989ce166c44452458312481498f52438d622a12920c55121e146662c59198a47b1edca6d51eda3da2efa91bc18d038948d62c5858313d148962c585871405488e123818aa44304b4a6152098d5e1ac45e652058316044c0c452019fce1bea8fec43900ba146a8fdc231222547e67de88e58a9614542a588e5027d47de35886ad17cd47c686e9459175147b629d8bcaa3cf51ec63b43cd88b20f3431251e386425092782c5ab1d0308cc8f24e7f9fea0bd46734e6d9d0239b473f8f04a3bf161c2c18c6aa287515c63851218d5a450a554d1210c5a18cc5545111aa6e44420c3c13d0a9658342778186a3b7161c5b551d78b0e2f1a8e9c587177d47469e592708e27030c06080c5047a0f9c38951cf8b16285a8e6c58b0b0e28ca8e0c5870b1628ba39dc4bd0e7546fe33e85f6a0fb0e9c83e51bd8a96249a8acc58722b146ee2c58a24a353162c50c51a78b16277a8d2c24720c53a1e1aa812d08623a1a898d1552261450e35786b1179d3aee2c18ca49c3b0d2c75d45a7a2860c12284c589025a14220f8c5a71c3a1bfa0c0c3af027a08e40f8818103d5069e0d396a4a333160c51f51978f5a1ee481251918b062ef2642cc850cc93e76b02812d1f3a1ed28c5c3a919ce0c14184868b271645b28c2c101003545fe89d8afca2f31ebca6d45e38bc6188a8bac405080e08c47ec517382e205dc2035171a3361bea8b7c05900ba07c28b3c6d905e5458e20385cf1fce17528acc58b13c9400e8018ab0a2a70eccb3c514d96a20ee45b0514789a219928a2d429145929262c58a48a28745b4184514187ee199a89ec0c501aa092289dd20b10ea1f7c43587c507721cbcaef90fc9d83164c353813d0476151c0f38ec10baa0eac91995a303e144c697e95fb08fd44b61dc941aa18b152c90b90c5124d41a621b9068822f485c9c9858f022e))) (q (ReplayFast.packedGroup 6 0x29a42d18edb0bf220f4438867d8d925ac45a445a3a39a27ec57f8af7162a04b421885a30cfa4f0a534cb9717d631f484c8a50909b29a47aa884d21ce21ac41c8eaf0c9e3b942168f518b261aac36c8547124e146c0928f509d5f3e949c0484d9eaa3abc327884c9d5f164c3538eae9eab151c09d4eaf8dda4c541d793809c97391c1784a6994d22e6e2ca912694d3439c43587af078e060432781eb10dd0f1e873886b0db20f1c0f5948c878f47049e641eb9a3e48920c0cb0f15e227dcb088afc80d701ac0c0911d25c646940f583c729421b64567862d14fa531454643c794ce18b453441eb8db21a743198631293e2cb4329885d205a0f1a0c0c06b1c9606040f58340966b535c53c434194da2b6cb588a8083d70d041d7859703d50d06a50936c830352c40c092ab06823b6c86c8b9b2d622cd21a0cb9717d63abc598418180d6392c1a08f551f4606043278fb49f47439c4358f550c9e49727aac34100d6392c7aa961b03024e027aac57f1ea90d060358e4b0682193c7d18fb5075e07ae09e9125047207acafd89cb0a96060a1a0cfe900d61a9c9c083af0b2e04f4892823903d657ec4e581830a72471c1a04fe980d6392c7d1961a9fc721bc67a94b89f6b21bc67a8a089f47439c43586d90d3a15fca3a8f559eaa21ba725d1a500d53906a118b9697a711940b9851a9623162c4ee484d99ea21bc2c589f4855b249c7f1413b827a0ab409d8db4833f2bf4b4f8b0280d701ac888819e878f18cc3188b2d1726536c5f3419f80d652c40cf93f71fda500c5c085f912062e3465f90e710d6535c1e384ff1621067e03594b10d8e21ac3d7819f1512491c9b687e994da2b6ca2d8a80858708e405c419f80d60b0c3f48bd3109a140c0cf484da9621b1c4358839143a4f2436d867706a2452c657419f833e0ebc11c840b01720cbc42685910dda1a1c720961708da57b41f34e419af636241548d62909b08e4708817f10992f4e0358a1d0fd221ba58fd541202d140e2c893350a052876aa18d1f23b521367da8e41265a57ec88647e980d652c432786c710d61ebc5c093d725e1140e0cf89c11fb21a1c9f24341875e02e420591410cd211b4238832f11a90b0e888944929624fdc7f69403058629e443787e9197d0b0e4378cbf1db6240a160c2771f45091652892c3172d04eeafd81732bf101aea8f9405048e04ec12291272582287428184d5048e4b0429c94b100d60b044379283163e2dfc42682730e9a1e141a085bb099219a416184768683449c37582472582086410d8e4b08120b0e039833105850b0661b92ab09fe0d02122c247280a04ec89392c1143a091405284d5048e4b042a8850329621b1c438878717a63fa4264866908ee0cc403982c09fd3449c3758247258215442dd80c7042a086410d917508120cc48e88e4b9c963fa28e8c07302e60b0c73d89dc97a74da45e9884d15b52f4e9b493d8858352c436388710f0e0b0c4ee968905822f4c9ec8edb19892f4e61b93f927c5140e8e091591a3e281a20fc08f012615e2119d08522aa19b209dc42d17a604ec88894b1242608cc28190031fda500c7728b1682772f4c21693f30b220ebc11c813b0876107c871c41d0c892f4ea02842d048e449ca8f92c10afe01ac50ec62b21c501ae9bc91d10c9e496c43590e7109a2c7c5bf8ee5107e210440887b729b628745e3806b17a547468e89283186e194cb078b18a6f352c4363937910d6496c8e854058b1a449aa01d543280547468e091d0a8072f7c364886b0f5e2e2c59394db10de2b6a9fbc6c910d62e0432787af27eb2f7c9ebd4591715496e41c8f0d0bf221bca378b9aa3a321bc5f58caf14a231f49eb8b968a07484ca5886c710d620e43d7880d26f2140c786925b17862dbca2d8b108a07140c8e853798d8e21ac4068c3726f212aa9f9d4b122223fb4a2493f1170217e44378cbaa7e3193c7aac653164d08ae11581e6827704ec7aa4dfb9bf619120f7c597003e05040f751258b2e44929f4c653296d26ae34e89aaa7cb12243224fad88ce3eb29e6c65310dd4b0e09692c3279a1b1a9f1c65315e54f7612392c0a7b7091c8f253d789c24f0a84cc6b121314f1e59f8780a78704b4a9896109d1b0a4413880971d19416e358905b29b54ed6364886b0f5e536ca7191cf0cf61e02757ceaf29b54ec61e983a712854ebe84685ab0e013d46364886b0f5e4e343c045038cf2140c7a853ab99e2016c185477586321dd29cdc58b09494e5610a80d8a71f09c4b62538da52e4b4c503507d8b16514a16bc2d720f94e0687388690d561b643c9878126e20a3494ec65315f90a361e2828c8f27466494e91c1071646a2146d0e710d21ee443587c50f824bbc25e86ab2d3e0d749de8377051a194c3c953718ca62c0a9b6c6ab0db24dae3c093698c9e4da2439c58d0aed0d06873886b101a1b8c61b834110e619f4329850708622c62426cadf1572213456153698ca6299a6f7c0350066191432386212bda0b721a0c6c910e621ac329883906822c62112cf07044a47ca460c5e10cce44643f7d4510cc908ce9558c372c1e194c3278b18812308cc6f782190fdd01e604888e3011a01e470888c0a6cf02dc8aa85d482f305e4b35536589861c02974c9f1012e29aa769d0f90cd11be637c8ed29f670b549748fb2a6b3339c0d74fe989aa3fa48f252f197be) (q (ReplayFast.packedGroup 6 0x9964a484c704c9121e1eb8e831fb20f4c77983af2b5e1bec24386850d1a4ad43238def00424a2474d4347a286445465b8bc119ba3002176cef3075e0b0c37e870112861a3495f8dfd129108c631582179bfe199c1a58347069e199484083d70dfa1c0434886851fca16bc8118f94819b09dcb6240a180d602840f480cd0cfa597c95c92191372115c34d92432686444c380900d0bca400c98e40cd8462182403580a11a4e459410b92b9243219f40f4965f0696033446a93432286444c17687008d3717849ff42ed8bca4032118c06b0142349c0f4867d0462193c50482ed167e1e0436e8b5084630bb416292b906962d4c5a2835d0d621b2443587c5071219a416783b501ee444c9b2823085db0f4c166911328623fdc9b2921881430ff4050806b27620bb4304936929421a6a176c06b07fa4ec450482ed26d229c49498a6e85db0ff40358a0901424ec432782ed04e60602176cae30d620bb234dd6b114b64a4c52c43fd9d0601ac34d806b1d060ff234dc3d7048e13548f285a920e50ff638085ab211a00a21f9cae315ca2bcc5758ae906ba17641f942ed8f02060436e82732d2d0286050949f00d64ec4176936915324a4c54542eda93e0ff417686b115fa5a245d4855d8ca6497a176d49f07fa1574a4f8781276a0bb22aed49f07fa4dc4364835710d61ebca718b2687fb2bc45a28b530ca64a4a1f9c69d0a763f2a176c6dd160502860358e831f1a028417683fd2cf200a41f993ae87fb140c8e083e707fa27b455e8f9d1565140e7418e5087fb470427b826107f913de50c8bc11f3a2f321fed1c107fa27dc5178a370a76416a1fec3fd1f3a2c3c7468c7887fb2c647468c9687cf287c6008c090a764b0a176c06b01423e345788a0b012e0bb4353967907ce07c41a643e7968a29ec1308b9300520a441fe8e9485db01ac59f8b7901422d4c91c8b451d061a745b6853b09be1b1c435883910421dec2eb8645048e3944a028481258215741a840a19d060f4c4e38701129216a42d582d91fb23b4a035c06b0a06028210bc34b03d2349cb2f91651c21034631585a28143085c06880a105da182456a421780d6085c1a5874c842f0bb4068884d00d61aac05091cd0c9e085c1f3827709ee2ae47ce8ac287cf0d5c367869b08625ad46404217953a288c602827708624d6a050c0d11976034403583ad069607a46939679270a0b3c63e8587048e1d348899165048a02841f38539042e060a223d1df0f01034642684470fd201ac6d982ed01a2295c0f449fb8b0e27ea52bc2c525720d2c873886b0f8a1ebc11c9113076a0cb47ff91c923262a5c5d386690cce09dc236847120be504250eccdf1b120ad46b1492985aa33c49d592c5003e2434915869526b249223f4c06b0fd20bb42238a1d125217944378fe3294128763278447909a1fa4873886b0f8a01ac0f482c5088d27ee32794948fd31fa4035492999ea456443747e9848e444c1da92ef0b324b02050c0a1235638a488946cd88622dca176c7e905da2e5c540863325c62dcc2c384310c9e2dfc36647e985da2e441768b97150218cc3f4806a909b01ac1a593848fd3091c5cb83ad069607a4693967922264e14167916516e62d241f38eed0182085c29c91ab03051e4eaeb85b885db01ac28182ec8e9b55e42ca83ad1252427c9c28305065a436c1f392291b890bb603582ed0e9a10941a580d11a4e025432791db21ce21ac3fc86690996129c2188b6a8e9b19f450492988d571a9c711467d89aa4862176c06b0a060bb22d1c34b22c1140e31589b8888f2f7c9de8c1885db2e2c0358a7b168a0bb422386a70b264c54b1f81e71415111e0358a7b168a0bb484b8b6c81a3165412083ad03d2444c71683b521b648a406842ed851a0d2c9c28b5283030cac9588780827710c45b7406b80d604ec315818125560bb431992f715a90bb6876862b172e2b6c5f5827129b61ecc783879b058a0bb43334181830218ac1a0cf07044a46f4b2f8c84830306041a08e2f0c66193c923900327950d0671783410a06111c2cb83af0a7204f489282392501140e71786ab0db2550c8a193e8868338bc36c869d293e194c37287b70b45060635586d90c563c1c332822525ee597c3338c8527aa140c493944927e22c5ca5b413b827619f40c08341166a29920c0c13b0cfa060459596b11721060609d81810e9a19f4873886b10723b9421694d70db25394504948c8e9b04ec33e864f1702231c577467d959e29a4873886b0f5e168e5c093f4888f2e045c58df517bd060609d818126d20d0436c90e70cfa21ac426874d14f1060609d818114d22cac75784311dca2e445f283c7a47a21020c0c13b143a01ac94c8a1d279a060411c8a1d15fa18f4437828d1e0e08949b884470ccd0606873886b0f5e0f1c0c0413b8276168c1a08f5526d2439c7d28f5110d621a4216883926da1e4c58885f88b47168c55c8a6d15b62a4454084310fd2220e96a8f008b474da436c90e710d620342d183af0b2a19f442694d714ea220c0cd858708624a3c04f86ec909b295c52f8587292919f6559858726d9168e8ac936c8277213457b8edb0b46151c09d89fb065619f43a68e25142119f6435867c93f7151c09d8edb06564aac4fd927515fd2bde4268a69972e2fac9c78b308b472e6c42692ab14d2168c57b84311d5f5ac45b94af7a556) (ReplayFast.packedGroup 6 0x1ac0678c9b179a0d544bb8c8707ce1b6ca159509206e14e4092939d18c119362af828d0b1601ac09d80cf168a2e5c4bb8b830db638bc3c1455f851a162c0678e2f10dd0a36035813b051a282c50c8a370abe466432689772499193609d919923820d541de92ff024a3f4c96984950f59157e09d8a1906aa28dc90480cf09ee29442af8a1f1c5e04ec3c186db138e28fa2afc3550d3a1b7492f83b706fa4b9442795090092441c07587bb29d60de227bc69d0db24f2c1de849510f50f9e3498dfa851b38bc035813b019e46ec61e8a2516c62ed41aa86af051a1e049af86db024a4bfc623428d98623fbc961424585b61932067c55f0ca604ec122828d019e24a459340cf8276033c31588e3148e0f9c27b8cbb1a7232dc7278ace89ef21ac43a87af0f8a1f7c5ef8b8b25a630641db93fb1bc10f9e90486ef19d20f9c365853917be2e2c1aa8c19191e12543d687d725a64c0409281b7242e448c6f144959fbe1ee40a843e799d21bbc43484951fbe411c891838b1831033e09d8a4717be4824364886b0f8a2e2c067927d18310a36122813b0abe194c146892915e22bf458c8e2f1202033c09292ff052e12ac955859b26ed0a36717828c871f21ac43a87af0f8a1f7c6eb428d80d604ec90483e70dc61b2443587c5104213dc1c7806b02764824364886b0f5e454c146874d076e36ac10f90628e9b14e42c98b5312b2508c0928f91262e1b5621c851a851b4824364886b0f8a1ebc14689770daa3784429818f019e2e0a36ac7af24121b7c34e8b5318263024a11835509ce049442f96010bae37ea1c7cb45179a2fac5d4897706ae2f5c273818f0ac60e3c2408e5689ef164c6748e4925de087caf4449590ea1f7c43587c50f5e2d146eb8ba887cf13d409d8a0b14321d3446a89290d925b140678a1f10ea01241db8d230fbe36ac53483ec848b04ec12291431716291c9fc8c70848b194c2af84951c5e0912146cc2510a63902122c9eb00d604ec371828d048a23640d792090d9221d43ef88690f7221ac3e284f707ce0edc7eb8de1137a0fbc1f68251036e088c85f80cf05222e4a122cc7d25060912146c9eb035e04ec90486c910ea1f7c43487b910d61f144f586e319d20fbc97783ed043e088c2cc84f707ce4e244de86eb21ea3ac4146914e87cf0f9c5a944f7968a13dc5d4449580d604ec90486e30d8a28dc51788d50a761b24435880d0daa125426a855107023ec24f5c13b0e9a30dc57890b51631157e035813b2412194c5128e55161227ac4948c4d1c5e2d8c5fc86e30d92033c43581251042580497f84dd188e063c2af90bd0b320ed43808cf293d701ac09d8a2518623fbc371944b16c51b3e3c186cf0db6049490b8cae93bf04ec06791a90d9d1cee4378c7d0e762e5a46ac13b13da18c4b5a8a4c835f06bc2d2c695245507962188506835f0c2c6789249243e4e140f2801f042606bcb4c922b0b4a122488747e9a43e41649c246cd812e4c0a314c64f244a21bc366861283d7155c7fe413b8c5201ac3278cf5027607ac5048977140d07ae09d858b0c9e18a43f48cf50c6607ac50389fd1422439c1de886910ea0e2c3ef89ff29fe24a44fa413b8c9e18a43198613086206041398cf500d61b141c088d50f0604ec6d148d9ac3a4b6209dc6dd0c7a09846b78291027629c457948d5ad122cf44948b390dba4f1a3f4c62900d61fa468f858b14011fa6327862919ea1fa435886290c9e18cc03581810c261e0413984310dba2b9c5ad892916951fa6327862900d633d459d466f858a565a314c62911c618b44f5866f1ca22b42337c06b0c9e18a4471862d135627ac4f489df11b218ac46a8ae50cde2ae488e8f07044a1fa42c784eb14da0b4c47249eb9c5e18a24f4caa92d6a2a924efc06b11b2230c53948d98b1626aa337c8d911ba19ba4d5c9ef2d6a27aa46aca8d2d6a2a22461c8e30c5629bc46189df118a29f43378d39150118a646a862922b252842c5858313c227a435895e323dd220609296008c53235432796b100d61b141c0886f0c261b3c2168431024a18a43c186db0dba332c440890d1f722b12440ca9315622abc52f858d246518a609296b100d62a445418a59121a3ee4494862911022a3246ad1a70c9e184c216843114de29d43c186db237a29da3f4d53b0a720b7ca6291310fd1220609296b121d61b7436d8afb177e24a446a46719bfe19942408e0a8cdf1a7436c8d67077a3fec11082231356220418b84bd259d184e34e86130ce219bc9594ae58b16193c7434ae38a863ee44938125271929c64948b5494d303aca754a578db22172511c32d0c8d2356608890d17fd21361aa92d306f604946a347e984f24f823a6c65313ed1cee09686cf9ca619bc33d935e868f0d5c1a3460f8c5e183a363c5e7258d1a6e36c8de48c131a8c8b544f38d3e41e2274c06509d1121e060918a883f161476343fd86461cea1f9c0ed28490d1e2c48cf885db1a8c7754265883e13ca0f2c0f51b010286347958e80d701ac11880a103ca0d2c95c9343058507961fe806b0462028474182171de64b8c90982ed076a0f5c1ea83d3069a0cbc76983f724f2198c7ec912104ca1bec2438685024a467cb3b901d03ca18249b59121068e09dc13983f28c133d847938e8f1dba3cf47ad8f5d01da021403291e2868f44848a186c710d621a440687b9068d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc40958873199243f43ec87af0f8a221c658938b14a6063caea8b98910f4e2c5cc90df024a4bfc4ff487382560d142538c27028e316c4eb938b1732294c4438ff50b562fb438086fb04261a3c4398cb1031e3964092960113fd221e06a85a91fa1129e1d4967918fe1a840a38c5b00520cc409586ed25a215fc6588a050db653648554147894e309c44383cf13ae0f4499f8146940b193c661485390a641aa443c147094e42ac6134813859a0c223fdd51f1979129e3fd8cb11986193c2538b988ff7051c3fd85e518fd1fee5cc8cc30c9e161c50244a78d3e2fb42a0902d24e22b720a3ccbd1986558c599865117da2e641aa8147234a294c2c58c7f13fe4e641b7c36f287a1ed42fb88112515051e5cc8b3317da330ca4b8cc31666194c65e8bed0ff632746938c7f2732161c26f8147110e132c253945b012a1ed4afc8811024a07920a3cc9d1a4e31fc6618bed166614e40a388130f6e33e2693cf551979347e32986a310b933e6a6d8adc940b281492f4cf18db252725acc6a31d79286e07290869137286c0968bc48bf304b42fc441988322d622e9c03d2389005e44d8196800f12ec30585d32676005c00392650881332e04491b299371da43a9810f032e32162ab85b093eb27d457a4c11ad1a3024b4594bf15e9302656c968b165d30169178db09803086c8154337897a0c5c0fd8337210d2dfe442848c96f31adc1bb959110b12d561aa82911d12536a5a4d4db066a56aa59fc6312d89096e1e28cdc83d30e9c16a834b03d23f8412d922a9673409c2da85cc966b1f7c3db87cd1bad2cae1d482d528e52c9e95280769623451452542b39c623dd41598fa0961f446487c4aff81ca01f257dcaab15360ee45704a5d80d2022c25990b8933f2974b0c8b6304e22c22310c63d133e0892144ce831bfe199c3328103097e0a2431086470d1a480437e4621864a1ccc2d78ef10e0216441ed927b019d0a266ff8665097e199c0818621259600dc01183250e660b7414483db019e0eac4a14af787a642aa579d5d70b7519be33f866f0e812bc613c91b495d71a8c9b14ae78c5e17643084ae38bc2191c557c2f505052a4e06191ca951b1d143f3853109723b649b74a7d808201dc6e580e51e61108e21191708833399420c4307acbe4e941834a71abde4d02534cf7909723e0252fd0a522060c2218cc33505e5094612883190fa128f673e8f0f1cfa39e47594a379fee0c3209ac135049128ae2c492209417379c8b440b78e2a02dc505456d8ada16ca1a3cb13163a27e41a38b0494231b6436d8cae941b1a8c53d4a0ba22e062a502c27715b917e6a1e85f8940727c43178a5294032b843178cc893ff31fc0968a5293fb04b455b49f5962604b44fc49efa20a52cc1398aec93d7165c0a090512d2127a634f8587004d277e2188c82938f161c58644d389a619a24e2c5d9115126ae08190d292b30b4c1324901a9ca583421c86931f1e3ef20f7c09d03dd23662c38c2e91ab41a483f48c78b2a08ec89f48c38a9604f474f474d8d1e1a4c3a642658b22505c1324885806e4fba389d0df110a483a1ebc13b0e260b0e0358783255e0d2c16183d507ae3b4a437c3d707aa41dc84887388e2704ec1d78783256e0d2c03582c30e264e8c1d792b7069648647c884d1050e3f84835809d00ba412c71e47138e26214e16a95768faf3e441434783850601aa3a6cef50c8d1cee32893508d9f3a5c3058ea48ceb3eec3058f8a8ce33c1cb2f8d7e8c9b1764930455f85aa0f92156c54305590cae36c86db1599060635890a9019d04ee067813b03020cac2af8a3d28923c1c12b90c48abf0cac067864f04d219d446388e30c563c1c69c82570abe479c86282248abf47cc33a8539118e18ac34e86d91e22218c372883d0f6e0dac1b8867f024a17dc21691ed242e4cdc736432b819e09a43279537118d07c67888be08303033c134813b0c9e38bc463413b8656193c067826921b204ec31981811412230a0c0ce2f0277193c06782690302162c5049225027607c4508432b865618cc4f4832b019e18ac4dc828289ef4ae4728432b8656162c32780cf04d20602195c4f70656238c31686330abe28ac7288a268abf08c44f9432b8abe0caa314d0050505157e06782692d810cae27b8a01142208c427b8a1113fa1ac4327855f019e09a419581f114121e020f8c6a7019e09a486c8181141a07c4503455f94064a1c50244f7827618cc32780cf04d243644d5428d8c7a089209dc0cf04d2193c873886b107217e421687af0dde231c950862915c62822067c13b051a157c32686cf0e76033c36d8ca2819f04ec904949f019e1a7442e88631ac21e04a5b902d0ffa18ac6388bdf0a724b4c1aa812509ee32ec33883e725f11cee367864d02764824146949f019e1cec36e874d216a31c42c792bd09d61e0c3eb88530a72306490b90c71e9a26348fc48538c564b749b0812510d624343fc842d0ce11f5e36c813b19751e0e09d80cf051a1b3c326874d216a31c473089de8e9b04ec1468a468e771a7442e8d61296e40b463894a317bd1b3e09d828d1715193609d828d191d157e035813b189a0a36146864d00d604ec2af874d216a162c06787d71c5e01ac09d878313be1b6c09286cf1d0625dc635829713891b3e39d94d50d9d1f5e9048beb12ee2f5c36d8e2f0f011d362c5813b2412) (ReplayFast.packedGroup 6 0x468204ccf7723063a540238f790a7212fc0498f8308f64464599816d1e5a037c32f8f8126ea44e410c8f191eea3b840dc910b0e5602641c182df05ba191a08bc50f0a1a11347bf8f7908ca118c7c1884b0b6a12fc53e8b33173233449c981a9022d2e6610795a09667238c7bc802d01b20c3c7c2860309765aca53ec5290a423b847c08a058432467a425c463089a3de42878f7f0a22143427a8f7b10963e046ff85b121aa4762425c4150cbd1d66b5c853e8cbb344478c46378a5218d689a91b88933197c80f8f8085cf0b7c17382831e790fd60b68f2c81f3387c07480871ada0fd42008f751ede423c18a8f6d26ba365c71540f5a04219aa079c1651dc103c62588f8481b7374478c404581763e12016c6351efe03c40168e9501e63cb40228f7d01ea3dbc06080db1ef23e1418b8011273e3b8206dc0f91eee03c470f802d1d2a01147be80f51ede11447c180db1b7103e60788e1f005a3a5407980451efa03d47b78a7d01b71ca440590011f0900b605e80c5005a030c07c8f2d20863dbc0788e1f010a018c2cc80451efa036c6b584910932126c24b8f7b1eee107430a8f191f0a12c418b91b90e3e1fcc41a865d0cb607fca9040f981e2387c01d802d008a3df488f87250eda345c78c8a051eee124431b40f1808a3df40788e9512e203e42298f7881f303c474a80f91e5a00b40228f7d10963ddc2488f7b083a409c30a85571e3206e40fa87591aee065c76a810f14a51d663ac880b1b8d2b762948a5382b63b82425c0f1140a3a5231ac0451efa18d474a884b12e3125c7bb484b88d200b431a8045017a0314061884b1e5a410c334484b9d2a387c0228f7d0f521dac24b8f770e4f345c2488f190c6f3f3c7bd46358c6a03c407a8e1f1ede18dc7bb87271b72119c7c14727808a3df431a8f79095a036c8e1463781e2387c7bc80db008201dc394880b008a3df425689708c6b01147be844f1eee116c7c18a531d2a03c407a8e1f1c1e3dbc8fa8727091e212c7bd965d0bf618d431b85ed02763cf404d828294a7113c7bb8a05808a20ce24b8f7c87e7124474a402d9f0200b47bc883307e63a524e3c1591dc10fce7c283f31ede03ec70f80ff1e5a01147be9017100a1ea686591b887e7021403480451efa0c5c80083f3100a3cb486580f90f5120ce7c080451efa12bc06d8833099925c606d84cc906703cc79680f11c3e01147be80db12e2000a016c02d10663a544b8c0f512e120ce7c0802d1066387c07d89719ede0c5c7c24833808a3df425780db238646e203ac4531c3d00b60228f7d1f0212bc03a8e9501e203d40798f6f1066387c79680451efa036c001c063100a200c865802d000601da419c0451b863df203ac0451efa3e0425780db010a01d47708065040a1cf4419849709223ddc7bd8ffd0aae1684292844f1efd01d60228f7d1f0212bc06d80c5018602f44b88f2d01f249dc70f8f6f0076271c03a87291016370a4e3ce1f1ede01147be8dad092e11447bb4971810a01147be8f8112e2271c01649ff89223dea4e3c0630102387a4b8c0451efa036c38f84971eee114c8db8e1e91b3125c74a433b891e3dea0b4c1691dc101167c280fd1c3e03dc74a803b01b601dc0228f79097623647c081031ede0c5c07e8e1f00c603dc74a808502023cb406d871f067620d40fa8f18808b011422a8f7e91b3040479681fb01ee3a5407e8e1f097a040c7b780451efe23647bb8063265e432c8fa846d1f0525662498f7a8f5346e470f404582063dbc18b80fd1c3e018c07b8e95007602140808f2d01b6447c38f80451f0212f40fd8834808b036c08180fd01ee3a540808f2d11b23ddc70f803b223e011439090711ede0cec78c81b905c6026430d8f6d05be3b5402e910886771c84838871f11b23ddc0818f6f062e03f470f806301ee3a5404281011e5a036c19d8f47106a3dd40fb8ee109263dec2b89625036606d4171839b1ed90cee25d84b71ef24c9c7bd40458e4e1ea4390907121963dbc18b8e1f00c638ac79e9345008a0b9c76a8493036a06e419d8f7b1e32088408a932f26ea12f47c048d982063dbc18b80fd1c3e018c07b8e95007602140808f2d01b611347bc84bb08c2447c38f883503ee3b8407e810101824e7a3fdd483274d1d5e3ab92470ff609c48ed47fba3b6474c3ab87fb11b2491c19a921328921b8ca6d957f12e21ecc5f983b50f360eac0d2953507411fee3fd857f28920ebc8c095d88eaf1d5c4e3857f2892498caec87fb87ae550a3abd2130aae23643fd95d9138e2564a2481b50afe474c35886c910d621a43e287b913ae2fcc1db8d231fae37844de87571b55275e0d28dec92b35764aa18633248d24ee1d8830d060a02744ac47fb938e51242bf92628cf340ac80544a789c204b43044147894e1fec98587fb14a62ccc0a38c7f173227fc33c8fa9198519e636c86db0dbe19e433d8cc91962533c1b687b51022141429c89d7043e24ec65e49d78ff649a4529414795ba2e643518b330ff6294c0a38c5b066a09c44eb90ff043e32f42a38a05199224ec65886db05e528160a38c5b0ff6294c5998335173209c4351916693af2ccc5cc8271028e316c19a87fb14a61f643cb8df892871a544a183970c8d221e35186dd0dca1f3492f826906fa464c19882c50a9d129e2538cbc90e71a846a444a78052129c613814718b6)) (q (ReplayFast.packedGroup 6 0x6549d18134832b46e438f8f830fce01cc03780451eee383c71a8f8515c62b5cb2e8f7882bf01cc04c815f1d1638d20afc0451eee026474581359f063a5479e85ed019e18e2037c1351d2a0264037815f000a04d474a8189a30635b40f1415f822625f209ac04512b23dda037cf7b000a00b4770813508da115c2388f7f1ef2387c294806f0c6a29f209acf7b008a3ddc0af8f7f026a015c16e415f800a11547bc84b302ea387c7c180451eee206c7bc814f81ca180c4b141359f06238c7708045000a026429c81350a4a14a47c08f79098611640a781891fe246c43c8929f1415053e29c8f7b008a3ddc2498e9503b2062209acee11ef601147bb8005026a11647bc962b0fda40646888f19029e073c16e414f808a3ddc24991651d2904d67708f7b008a3ddc04c8e1f008201bc03e871f0e8a3444224407d9c3e01ec8dc8e0f1c6a42ec74a406f808a3ddc02084931d2a07640e78f2d1e3201bc88f4045800a026402f846108ca11347bf8e1f1ef2011477085291a523dec31a962b1d2a1fb46b49019039e1972022c05f013234a47bd800502b211347bc84651c3e11847bf80451ad23a5431a852100f9011600281591e5a11347bc8f7b08ca387c2308f7f036a011403ecf871f01011629084272c4d00167be807d02b23b8407880051f0201f4107815f1eee017c0228f7f005a053c2948f7908361144264919b1f061e4436188e301b24a7c09a85e2829f01f40af8f7700be02640ca8f79029e07f478c81cb27a506560028f81041e057c7bb805f1efa00b420d845108a613247c18e1f11c603a406c830f1c063c6408a81cb23c24f4416b8038829f01147bf8f7d0002005438f814f24fe387a0a7c16d00fb057c7bb80451efe3df4796807d08a6056c7bc8ee10a5212b40fb80151006371a00ac7e70e8a10fc00a814e80fb011403e818882e346e4392876d0e4d01f6089800510ae3e02002cf7d00fa06d40028ee102b6387c0ca81711e59065600289c682e32c7cb13400580fa06d47be84af008a3dfc102852502e2387c0ca87450372053c79680050c3d05c603e81b51efa057c7bb84531ef22ccc1fa407d9efa12bc0228f7f00fa3cb40ac8ee1037206540b841b98a4a08143a2882b1ea6168478c85570b6d065607484af225d01f67be804502be3ddc03e8ee1043e06242298f79151a37c203ecf7d02b6000e70f901703f603b440288070006432c3b691b900fa46bc9518e9506663cf485d8f6e82bf01147bf8f7d02be3e040ca8f2d06be3b840ad8e1f0372373a1afc0ed06be3c6408781b921ed0d7e08b81cf11b106567be815f1f0212bc0228f7f02b23b842928195040a3c642db85570b4205b44168e1f2196372a0cac15f1f0201147bf8f7d02b23b847a990190e4a372c0b8c16d1c3d057e0af8f2d02da00b404c8045085a057c7968f7f1efa11dc42584c90a1a401c4cc8de70932466a0afc15f140a3b820afcf7d022e07dc7be80451efe02640da96630ed61da485b87490ea658bc24b8f791d2a13240e78f19021e326c84981952cfe401c2ab85b304363dd49c183b7187501167be817102ea057c7968e1f1dc201147bc844f1eee372c392876d01da1c140dcc1b5022d01160b88f2d02be3b840fb81751c3e018c7be80ed01321d5c6b584ad0e1614c42978f8108f2017c23387071e32021c3b88755008a3dbc1af8e950372126cb3f849112710d7e0ba8e1f02e23cb40af8ee103ee3df4076870b0a623e0423c805f08ce1c1c78c8087021e3e0c216852f0a6610f42aa8539013235ac6b7888b15fe1c7c3f387452126468c79e803f06be3dec20e932286bf1d5c20a966f11b617f41af86830e22593c55b47719c3e432c4ca47079c3e018c1588f7b0e0e432c8dc807d1d2a383c71a81cf21751c1e2568a5d1f0a332c18b84911eda3dbc9448e9488f3057c77081711e5a3df40ba8e1f095a10f4076802d1ad635bc7bb84790082372c20789630c561c7c39090cb0e8a125c74a87071e32073c8d547078e1614bc29981f700c603b4043810f21261c1c1af85df10be1dc43dd928d06ed2cce0768a8d0ece1c1208bc02d022d29f68d58e94932b46e403e8e951c1e222e8d18e349097076446c481b82e23cb23a5c355232e4b4a286c48f1ef6131c3c895a10b7111269e98f18884f1d2cb154099884e3dfc04c8f7d0a1a3ddc493881b1ef211dc56e84489037123c7fe8f7a8893109c2868f7708923dfc04c8f7d09ea206c7bc845f1c3e143c6e5481b8a1a3ddc2138f7f01323df427a86591b41143622484271efe02647be84f5005a143421b846b08a2387c7bc872b1d2a58348d5472ba3721c943b6872b0a4214a47c08ee102b23cb468b8f19092218547bd472ba372143e392881d0a79112609e84271efe02647be84f5005a11247bc847508fa12b4901815b1d2a3b84071967110364c92224c13d084e0264224847f124e45947fe888a889304f47c1842701323df4016920308a63a54224965d13fd112670f803b11c600b42248499156a3e0224ccf87041e1e4406c929f0491109e2878f7701323df4016813d022f46ac46c4099822e3ddc04c8f7b005a04f48d582dd89263a5204cc995097e045c27a8539124e12342138ffd006e00d4011840d0852144c7bc8d2b013214a424c8ee08133460c74a8f791eee02642388e1f1f0a46e425d871f0fce) (q (ReplayFast.packedGroup 6 0x12347bb8f79081a404a0c5c571042a185401a80230bce41940add22b014502567bf80051daa00b402180951e5a037c0de819700aa3e040ad8f190ae208542da90811eee13fc0c594eb1dc1062e2b881b305b225220adc0951e5a065c7c080051daa06f402a8f7f021607d40b4821903721d0c8be815b1eee1da42da8753112902567bf8093000a3b540e88e1f01ba46e404a8f190376186c0ca8055030a3dda04ac1d10902062c7c08571201a12040e8818b1f02387c04a8f7901ba3df402a81b52c4a073a04ac48103a2062c7c08e1f084202520e8c1d108b2074422988331eed07460e98f7708ca07420e9cf791efe05847708529000a3b540e991a109763e120e9c4ff0cb107467bc80051daa3df402a80e3036a06ec78c8161039f3b840e78f810ae24dd401a9648839f12b4546912e832f12040c580051daa3dfc06f81fb037a015411384650ed63ddc85b8d7902bd062e70f80dd026905c67bf80051daa3ff490b844d08ae11647bb8f831c3e13fc0738f6f23463cf470a85ed156504d67bd80051daa387c01e8135156a3df206dc0051daa082c10880db1e5904d62cc8f7f000a3b5470f803d00ee1c7c3f387450fe658cc7708171089a118c7bc8a691f06148409a4171897e3dfc0028f771af23de40c58093005a45241878f85097a1fdc32d4075a26a01da02acf7d12e23df44ff80551efa001476a804302e23e0425791c500e905c602a8f7d032e3cb40b88074832f015420d8075012b024c8dc8ffd0c2a155c0ca8f1880ab065c7be80e3000a3b5402180951ef212447bd8093083a073c79681d10ace185481890271e3214542ab80551c3e06545934055883a01520e8cf7d1ef212b47c091c5099a387c4018a8d02c23b820e7c4911ef6038c6e388070eda089c68b81fb1e3218547c041979efa25c42348f7d01c6387c24b8f7723721ca4405844f0fca3de20cac0051daa06ec085871f0e421d448388195032d01460028ed51e3206ec70f80dd1eee125c30d8f7d1efe11547bc846d081e46e40288f82832b001476a81bb005a08040ff8f811eea131c8259021032906660cc846f1c3d06667bc81990e3e1f9c2308f7708da3e0c56b8f848333039400295ad1da9056e0028ed5036e042c7bf819922fa056c70f41b9805a420425f80051daa1d548ad81b91ede1ccc19483868373001476a810b03ea1d540cb85571f0a06e40e5cffd1ef106e60fa808700d212ec05d4199800a3b540fa96631efa039430d8f770b6a155c6e841858aae16d20b4c21f000a14e40c2415f88b23de20acc0eb226d050e6bc951522f9045e290853102d23dfa02fc0051daa086410782151dc23cb478c81b70e0900ee0bd8e1e80570cec7be4005805600ec7bb805f09aa001202fc1171ef9015e2478f7c808b010488f403b808a3dfc015800500763de402b8f7d1ad23a5402f8f7b0286387c31a85211f02171c7c3414380ae044e2328f7c80bf011402b8f7d08ca387c0158d691d2a00ec7bc805f1efe46e438f87250e8a1db440e815909ea050c08981151dc23c642948d1082b301147bf802b2ce214f47708521022605647c093750331015e01d805702be30b20cccf191a2e3cb20afc02b005a057a02bc02b005a015c0afc41d1ef6480c1f9405789ea3de40af8e1f008a3dfc02b872b1d29057e27a8f79008a3dfc2568add0a7a11ac40c8f830fce04d63018444807701d401d844d1ef900ee02b8e95007603c48e24057805a00ac8d540458aa20012015cd6d000a011474a802d00ae00aa04cc4651c3d01160da80451eee04d470f815f1e5a02647be817181ba46e40b887251f021db47cf409981323c640af8f2d026a387c04780dd036a00b48dc87210e4a41c43b682272c4e07e47c08f750986343c7f381959eda0b8c7b7409982be3cb409a8e1f0132345a0afc135008a3ddc0da800503963c644e381fd02be171c2e58f811efe3d4c3a387532cfe155c2ad85b51ef5057e70f815f1ef905d60fe87450ea220d4849926d061e0f0c1c183dd1ee9057e0fe80dd2372124438f87291ef61d44405967f0aae4cc425484cc826b0fd40af8f7d000a01147bb813502ea3dfc0da84531ef212b452981f70e0a14a400a876682bf01140adc4651eed04d606f806e81331ea43b54045808a0012037c23b1e59011624b84d51ef9001609a81b5000a057c74a804508e2198c70f8f6f05ce21fa022c135008a3cb40ee81db008f35b437640459f060014037815f1d2a04d40228f77013204940ca8f79081e011c7bf81751c3e46e4028c71f0fce27547c24047808a3ddc0928099000a01bc09a815f032a14e423d90090132056c77081f71ef214a402880451eee103c034815f1d2a011c04281351ada4cac0c481992312043c78c81d103a61bb20ccc24b04d60a1c79e41959d2a06d43ab8d6f08aa11647fe8f7f2012387c2ab91b91b9e1c7c7c08751264e3c6424e81f50332065c1b1904103130eec5c7415f826a06240024135805a46ac00280451eee04d470f817508e211640ad8f7f1f063de4770852902be3cf42f69009019e32620afc005026a387c22c8f7902ea3dfc0ad8ee10a5211c47c183cd0c06324209ace95010a00140228f7700e6018c8dc80dd0e3e432c3f3813508da115c7bf8f790cc63dbc7c28317097642e48d081f30a523b840ac93ea826b3a540228f7702be) (ReplayFast.packedGroup 6 0x3dd419184531ef201a408981f900063dec045802d01da421c015c1b52405004e0238f75064607e40018f7b0116011470f801300d23de424784591ef9004e0018f7b011600ac7bf80471eea07e419180451c3e004c07680df01d63df474a8f6f08e23e0c02f87e30fce2b5c0af405f80063dec20880051daa10d42f691a31e79004e0018f7b011607e419180451c3e001476a90b90e6a481c3a190b30ece124c74a804f22ca57ec0da82df02b245f47b7801325120a3c7b6404580c60394837804480ab042c78c40479f02086c0168047098640ac0018648808f001476a8f7d008e174c70f40479efa000c7bd92f51efa3e140238f7900063dec20a805508d63e0a02ac9d5216e20146e3404780063dec247804680a3403c7a387a08077001476a81bd00a900ae015803580063dec00b8f79082a12cc0028ed508c211a42338f7d1c3e3e0c076803d00ee1c7c3f38603088100ae0018f7b002e3de42598f77004611bc2368e1f029e3e0a011cf77000600aa00bc0031ef6113c7bb845500ad000e0028ed5002e00ec79680031d2a06f402a845500063a5401d8f2d000a3b540de80550332005a001c03b1e5a01447be80ed0046131c0014023814600ec7968017000a3b540118f791ffa4c9c2ab845d1e32374470f40238146005c6b680231c3e4594afd83b1006a16f437640358046387cafd82df22ca06d402780511efa12b403480a300763cb407680051daa0ac478c82e5010e042c0fa85910b66086c7ba908f1eda4a247c28f6f06460cfa011c0511efa02547bb8dcb0e4a1db42568069014600ec79680ed0126001476a802d00be036418780ab1e3215c430a85bb006a008c214815b259902ae04381f5036e286a051c03b1e5a01447be80ed00073e040fd80a3044e06d48b28002814702547bb80170ed6432c6e58e1f014611747bc40a3812a3ddc3b590cb1b96387c85b8f81022e368203dd165271657ea028c03b1e5a005c22a81988077001476a80951eee012c00b803b1d2a014422a8f7908de11b40348e1f1f06028c1878f8527aa180c56b84bb045e258c0558e1f216e1fc485c872901ce01ec7b791a31c29028e00b8051097e11547bc80951eee024c0028ed5005a0adc83a91491f0229a478c8ee10a62042c051936e80a302547bb8093005a3df40288e1f00c603a46e5871f01e63de426280f101b20adc00d820d1f023c647ba84af1ebe0c8c7c240f18126005c7be805101e63de4262845b02ca3b8404a8f771c3e372c86580d31efa387c0748063005a03d47ba82030cd603c43998f3b1ed903ce00b80f3095a005c09a80951eee014470f8dcb0e3e1d1486580e900c600b49b78f810b8a0ac415b8f19061e021c0fe90b8826b001476a810901e501460bd80168077005c04a803b02f6014201dc085002e001476a81651dc204240be8f81040a04d483a830f02863de453485310fd6037401d414388aa005a09ac01702ca3b840be8f81040a001476a810900ca021404a8f77009600b47be805501c606d409a84af1ef2131400d845d08b60c3c837807c826b12b4057d36f0a62028e3a787f12341025600b80051daa025474a844f1ef2028c7be805501c606f40dd8f2d1e3205ec70f8b270e3e05947708a8d02fa3e02051c461002d025620e801700b6152c21d4017814604d400b804788a63dda00bc095036a04d421084c5015e3c640238f810402001476a810b1efe45f439f8751002d025604a8e950146013c0169094826b025474a80a3009e00b484a80471f023dfc7bc85210146001476a80af1e32042c0da81431eee11942358f830c061894acc8c908147011c7c080951d2a3dfc2408d6d1c3e04d40c580e701ca3df47b78f2d02e2468c7bc81df0a42001476a8d69019e3ddc27f87591af1011e26380051daa02bc78c810b012a3a547bf802d032a3ddc02380a5014657ec0da80231c3e45f430d848d0e7e02ac2ab9194808f001476a81951eee012c26380af1e32042c04380951d2a00b416f80470046013c02c848d1c3e3cf42ab80631ba23cb415b830f059e3db412782c90f1e432c3848dcb00ee103c7be81711ef1011e0ca8f77012a3a540169095036a05a479681e1008d05a60028ed51efe02bc78c810b22fa1d0c0fa861d1efa06e410c8168808f0ec40234195812a3a540168d6d23ba159c7fc9202815f025474a802d032a3e0405781b523d64dd2057c0af1efa3dfc0ca8f81098e15c49988f77000a3b540d68ee1021245f439f87e72c5e072a0d6c1951f02025474a96252b72025474a804f032a3e042b881b30232024c7d595fa832b02bc7be80951d2a06540d681cd1e5a07ec0768b1f044d06b604a8e95090202bc7be91650315065604a8e95090202bc7be818b036a45920c5ce1f01d204d2057c0951d2a12040168d6d03163e040ca856b015e06d48b291551c3e04d407380e51ede3cb420083030b924f42057c1950ae600b404a8e9503163e040578cd1041245946b48f2d1c3e373c7bb40af832a15ac0029217005a025474a8f7f1daa02bc84a91551ad245b400f8f77019e06b427f8a3107524602057c195005a025474a818b1f023dfc0498481039a505c79680af039e387c0728134839f013cafd81979f2200e2057c0051daa103420e84211eee3de427f8521015d065601680951d2a062c7c084bf1efe001476a93311ffa)))) (q (q (ReplayFast.packedGroup 6 0x53e5c090d882870ea41a28812826b341482e8125031a343208bd5d128a1044e73790dc819b2a5c0898c1d18322e9c5a886330199044e01e8a9716a2306c08b8113180e008c26f951b183e2e9c5a886d905da3062098c269019d045e60e8631174e5b1413b8c188227306c60c8a970c5e539c2a68641174e306c54b829123fe2ecc1ef96ab1f15041e1a38af481f31b3c75340f5a67a28ea079c5d112ed03c613b8aca81bf09e492f40db85fe199a057cb350dc902b657a8b1313ea21ca055c12d10e5028e2d485ab1fb1026644d8b46812b1bac1ce83a106ce5a6203ec6b326a901d62c595dc80e30f449a6406fab9250d202fcb05166e0ee45854057ad1229bc52c82791515015677c8adb166209c45cb404f98223552023c6e90d160e8a021d2cb18a642aa01dc291000100d687990fc805b5724844873280570274184402380462c340168bbf00760eb402195c3069600d4182965f00550116b558f42808700ec369802c807700b401d803d8d8218ecaa5403b98e22efc558803b0f761ebc9388b6a807730bc5df8b6b00462c345588c731e162ffc1d48355007656241da8c771286487a01dcc732b861dfa01acbbf2b864e84015802d956231c463a864f19ea2daa011cb6b156231c4328802318ee1b643ab8017177d00ae1bf80008047008c6178ab1177e0b7c4c38c7107ae31d42218c7316d60f1ca4c4023977e008c5ff83b70eae1b74638869f0ca6526c55840238ca62ac40118c7516d633d463840238ca62ac40158bbf0eae008a015c6a50db21b6c33b8c7718d259343158db7156231c47ea8a2c80472dac00bc6a304bd00562c889d68027240c42087b706d619ec2f94005837e2172001ce051e260abc78a400180263cb400b8f77000211347be80031ef6124474a8d1d0836016c00a8e1f000a3b5401e80e900ee1c8483d81b51a323c64085813109ea10ea00bc0051daa005470f803d0002004c79680031ef635b42478f7d08ae005c39091b9006a01f200bc0051daa005c7bf84ff002a387c0018f7b082200042478f7d08ae3e0c3218f3d00263cb4016907b09263a548b681b5039a01548be4017802e000200ac00108a6008c22c800180263cb400081611c3e00ac00a80031ef63de40098f2d1ada18d401ac1df1d2900ae00a80011ef2004c79680031ef6001476a802b1efa058470f803d01d201d2015c01500263cb400080031ef63de40028ed5005a058470f81651efe18d474a962b1ad21fb47bb881d09fe14fc8b680ce802b004c796800104163de4002801500563dfc2908f81007600d47be900d23b2485c8038b1100263cb410580051daa00b40ab89cb003e3c640dd90951d2900d60098f2d002a00d201dcf7900563dfc2908f81002a004c79685c71efa004c796803580063dec2478f770922347474a402b80263cb40b28000802b004c796800102ca00547bc802b036a004c79680010416000c002932102ae272c9c88107006a16442bd40359efe14847c0851d0a4e387c0028ed5007a000c7bd841500d2004c796808b1ad635bc2d8900d200e3df40c480e900ee1c7c39087e70e0641ecb3785df06b204c4388885f0a761eb43dd884d17c500ae009806e802b004c79681610003001476a8ee10212000c7bd8f790966004c79680011efa00ac7bb84931d2a005470f80af1f02083c2e380350a5247647bf846d1bfd00d602591a10fda1fc480c872900e2570200ac0051daa04240018f7b0966004c796804f22ca34640bd81b51e323dfc0fe852922fa005439f402b9dc200047be8f7900563a5404c80031ef6118431b8f7e80573b840008f7d00263cb46b681df1ad100060028ed50212000c7bd8f79082a01a40098f2d011600b4248848f1d2a3ddc02d8d1d23ba34640da81e11e3207f401580e901de387c7b7817b05f20c047bf8f6d1e7a14a4000824f231100ae0fe8f7900063dec015874914ba3e1418b831d1ede0be47b6402b83fa001476a810900063dec7bc84b300d2004c796808b2b824dbc2948f811efe083c0bd8e1f007a01dc07c81750e3d004e0218f7d00063dec97a80351ef2010c01d8e95002607ec0028ed5005a114c70f802b008d00d6021803b1d2a004c7be81fb00063dec0168415008a3ddc01a8f7f0a42227c3f6876d0056598a022c0031ef6015c021c01303f6000c7bd80051daa010c7bb804b00be011423784551c3e3de4072807721962972022cf7f00063dec04580431eee004c25a81fb00be011470f80051daa13fc20884590cbe3de202fc013012a017c70f845908de3de42908f7e80bf0254056830f00863ddc0018f7b002612d402f80a31ef2258c2908f7f08da180c7c140a3800a3b5401684550982115c7bf8f832c66238c77080d900063dec108963b01b5025605680951c3e001476a80431eee012c0018f7b002612d403b871f0e4a1f9c40e91a11ef211549188f7e812b000c7bd80431eee104400980051daa11642378f7920263dfa02fd0190e4a02b402190af1eed010e021801303f6001476a8099008f00f488f90cd2789010e0028ed5036a06f46b48e948027000c7bd8013096e3e12009cf85008e3dd40fc80031ef6022c0028ed50646004c7bb805f1d2a010c06f803b0132018c04a405f808e3dd419181f900063dec04580051daa017c70f8063007a039404ad06f223d017e0098f77008e) (q (ReplayFast.packedGroup 6 0x11c1bf951b008a0f344e488fb128205a41de83551a022372022c04507560754b10896683ab24d41e688f5008a021c045890f03aa25841c98823205a536c46741d58756165c8c0404583aa0f340438085011225ac4e480cd11f626ec92987c90f3634ec02241d5933a1afc37e81d5079a075c1098089010e3c7c3238087011217842f4822f2cba3c6c30595bb1e2d084ea7b86bf0d4a40f410d856d04c5075e0ea82b113390756352821303aa40f41e680870116022478e832d223507560ea81d6842740f4042808b01123a6473b832d04260f721f9c36f12610d9e92483671f550f361d884252c420f341e8c64f13750f364dd8757010e022c04289a900460e4c218918e878f4eec49843bb929e4eec487438da77e24ca1bfc4d51dcd090632092f683e33784484404783e2011c09ac553060d011e4958047120a02140448135074e25749dd87c90f3634ec4e74135808e24141208135117207c4043808b010a1bb496885931366263c1c9881f1b61090604280890d4e24ac4c789cf04821e7469d4047826a22e40f8808501120eb4355898f04821f2c1be895d05aa0dfc968804719da24ac0d5897d025a341a1bfc8b9010e022c04289b3072620a43b2819c848304d445c8087010a1d8c0cecdb1125504d61bf81f12af21a1c495819d076a165412083af01060d2ca1a885312ba0dbc09a8125144615bc06c437f86fe23aa1c3cd3b292e1e621bfc90503e2273c0ce8595075e09cc04380890dda24ac1418d53242a34cc1cd895c833b24ac0f8824122260dfc4ae81f1213e0cc412083af0106021c045808501122414475827105d609343ca868106a640e41cf8f492c2a067419289b313564c3c2b2437fa7761f1c816837f120a56a4475437f83e20904889437da77624aa1b7d24b27750d8e04380851a82099632789ce83e3539c4e141dd8d2613bc27584ed1f2248ac0ee8038833707c40cd826483e30f5c0f8813b01be2c1c4b6890084cb193c0b88cf5157507c632780df03e205c467a8a6483e307c4212813a83e307c4319862d11c618ac132819b8336008a132caad04ca193c3ab869d08620d8c54a86e51dde1f348f68fd71c8e32421b1c6d90dba303c69c8c0a84cb008c0cd843104ca5874648419b8d5e066c29d920c84cb1d5c06f8b170e3229820f8c7570c9e184c0a4c431004504f61d88591127645bc13240df827604f41b180df0512188465f413d81be0a24328946b1721037e06f806b05be0a0a06fc1f1019a0d8c09e80df296a13ac09d8b6104f2052439740df827a07c4328836f06fa037c59d437d8db253140b8436f8db22e7ca628b4a827b07c409e80cd0ca2037c0b8413d86c607c409d837d0c5a0dbc09e92170c423aea09ec363027a04ea1b7c539019a44ec0b841f182760a241b1802506de19441be862d02e209e43108ebb03e10df6a6b817086df0eac2758ce5034a05144f5904e86c70a243ab865106c6479ca9f817086c71d5c32886c506c606249e543638db21d5c32894c523da4f2a144c3d702e20b7c845828885cb0b940b8435fa0220c121a1c34308110b4601c904f05a10d3e2ec862f0e7508b606080c3017a0d3c76940b9845a02e21a3cd090dd90cfea038bef19410cee275912a866f597c9d28304865f13248cd863f10f10ca6441945a86470a9c9e0832f1f850c762c382770c9e10c41b7430f910a34c48b4430786fe51e2181c3ad080a0bd47a44301865e4e9420242f9968a04b450c42e78d3e2832172d0df01990b8e4908df7056a0abc76242dd800638241548e0685af0d54a9283bd26ae0aa45bc42b78f6e5afa147d0dd0199097e90781b721bd09461aa90d725a5093e2ec927104ee18bc96b424b8ff653fa108c6a306fa497c372833104d21f34aed8304841f20e413b8a34841751940f242098db6129a0f7c6b12a0900ae1d8802a83cb194457841e3a7420c1a0eec3b103dd076e2c381e48333162c0cc41d98ca641f20e9c0f3205107462c095f6839f23b43ab40278d3e009a0e5d163081506f62d586f883731a3495f41b38db622220bfc17f17a506b62c493c28333194c781414b8d7a052a0cac12d09c2063c70695071a19062e1b28fe082fb561c5f1417b8c565b120bacf4b019905c60b48b8f01c60f5c5c54169a9ce038a0afc3b519b904be0c7903b24a5038e5c5891f008a057c5c680e31ca22e44b0e80cd0dba3c1c162869f0c9e2d0c9de87cd0dca188450440e382be2e3448f875700462e2c72884310c9e1a84022815f171a587406686dd23e6120478382c516c20b7c5c8914d10c61b9443e87fd0f9a204424f84a5071a565c0718681025e141a0afc15914f218bc5c541598bf62d8402282df123205645c886b302be2e3ca80886b10d221d43e28fdf0f721f7c5a1940b277e19542cc8169019a56d487e8fd7137a07ec075825082d3011416a90ab24562e2c629869302764874965415f8c8201140ac8b910bf62d848248a790d221a345a196ab05220ef47c5911907be056e1d4855e82b3546c2fd826102b101160a78b8f0c8229e40ad8b8d16860a445c58b81050618bc0224117822e199a0adc14f007a2e3a0accb4314f20e0401d414f95de194c0ac8b8d029e2e2a0acc69d15de246448e8b8b0ca22d0c09d83d70d6206d45b0815917221b641de86210eae1bdc6789067066e441a0acc91f1ca1) (ReplayFast.packedGroup 6 0x10c1eb8169928a5164491412f92464eec4ab40a980d6010a023c087011624441c98916808b0114452896b0b2a25cc4878935008e23d47fc812b0051011e0428089070d011602181b5027625ca021c045008e233c0228047121e24d402188f5010a0224a6d82710f661e6cae94045808601144788043008a23ec0228043033a02a405a80b1016623fc2a988f322ba0d5445f822f24e209dc31782910d7617643d987ad107a1e1c42487b928660afc308837b0dbe1cdc29782ec808b0214044812f02d2087c46e80450ec21e6c4708d3b11890116464824d010e021402288d11b622312022c19d0aa609340228087010a164c2e78599118a070c46b81d50b0a52b20e1d26b01e6049472688ee82d304bc126819d010e02140b481c5038623742c28589024a235c93588d082d31d7c816812f11922314a2d88e0825f04bc1388273124504be19a824d008a021c042808905d61e643ce902d0ec6071c10f812f1b6205a41b88941126e049497f81d4838f1e6c3ee90fe825f093419a808501120bac3ce87630f361f743ca9039008a021c045821f02e224240d1893101e6245c1098393038e04bc488424d808a2284022889d008e22940218899112e05a61aa808501120cd4138824c8087011402188b1008609944d48585008605c4043808b132e139c2b18823205a250446e92711375010e132804502d2084c021836f115e1604453436f8b0a16244c14213922e161444e4043833a010c35f81690afe1bec2cc82650d4a01141099233114616144a94213833a0114023808701164eec1b787cb024a209c47484dd0aca22bc4b381bf0f8624f20b4c19d00861afc13286a5008a021c045808502d2164c91986fb0b32084c4148561115e245c4a993bb06de1f2c0928763038a087c0ea421382d206743528593246609940228047010e1d943e683bb04260df69dd81f08427021c04288a3038a071c10f812e82d3021c04581690ebe1d6c81690390426099402288af122e260c09692d3127905a61328045010e02141be8169115e245c6d8898286fb01140238087010a22944878db112c105a60228087011605a444e88a71142225c1c98823205a49c445a4169810e022c0b482138726158c273897e82d3208c81681691222234449b9271131105a641487cd008609940438085011236c44848fd71f66242a021c265008a021c0458085008626d445e816913260e4c4148765081505a602189c9008a22f413289b50b0a021c0458085134e139c2b1841f1052087c3b281c7025f04940ea4043825e099404389a90116010c92a899680870674097804304ca26a42c281690d464edc41383d110f904be0218265276e011c0438089025e259c4d682130752245c4a992530f8e40b46f588d6842709940ce86a50dda164c1fa8982825f010c13293b7025e266c2c280870116021434f864f06fe21ec43e876520721ffc0e285610946087c2cc84cb23c904be2c2819d0d4a011c043808b010a495441287fd04261bb42c9812f12e6495c4b0412f810e022c92a88271122166c2738585011204bc9df90e5076a42ac4994213810e022c92a8827112220a43e6859b09ce1614023808907520eec097838c8087084c413804284270994022837d115d010e02382650f96084c16a8042878f314c965437d810e022c92a88aa86c7516449e426584ca0d8c4988363033a03cc0b44363833a0d8c07983c707e6021c04284010f6a1d8c6d8802329a20df2200c0f325a65844a68802286c709941b143c784ca10041b1c9c9078e09944af83a906c60672200c0f312810fce022826507e50f1e1328045078e0fce45e80f311610f1e132819d078e10044e4926b024a0fca200c0f302e253441b743c7810e02141e380f302e2100401143c784ca021c0428993078e1f2c3b1840b9b6224c21e3c265078d100660293ba87eb022c042864f086251b43fe939a86ff1a7c8534265833a1a940228047010e021413288a512d61634919894f121e4eec3e587631b622584935812506fb162c0e342658db20674022826507520d8c4dd864f1162162c34f80870116021443186e50ffa1d9425281c7085a10c4092890d00450d8e2c6918084cb0674132824101990996043808924a61f1c816804706c609940714363833a0d8c12089ba86c737ac46e826584820672109c045008e021c04488a324a622920cec9c3033a26cc07989db0db2273c34f8045117202244958213120a09e412e42139256084c4c786a7033a26cc2c689cf008a22e40438089246625742c58f98842706744d980f313b61b6402288b906c624aa0cec0451172021c04285570b0a084c4148765038e0714092821f03aa06744c741d58b2656942a38fb92c0235a42da85cf1fba39da022c087011601140ea859506fe1e5481c90c304ca0df44d9895d07260eac830898e84cb0114043808903aa03cc4ed804712f60dfc3ca90c324a625741d586d90f36099445d946d131e1a9c968437f808a0994482804712f602144e7930311d509961328015008a09940ea8083011602144d9837f0b0620943fe82d51f22273c1fa864f013a1294218898f0a8623521fac1d5010a0224676938a84cb01144ae804506fa430c36e83f5131e1a842c3826510f50fd602281d5036a0f361f0967886ff0114109c0870116268c27381d78b06158a0eac9c3008b))) (q (ReplayFast.packedGroup 6 0xdbe006908686c700341fe40bb801a02ea1a8c00d230d0d3600684e8866f0034b1b4327801a246a18ec00d25210c6600693728603003499442f1801a26fa177c00d0fd50bae006870c858f003439e42bf801a1cd214cc00d10690a3e00690b88033003400c4289801a1c22132c00d1fe505d60ba8d9a849b05c48c680cc846b10c413b864f063a19fc34085f72802076a117d3a1066d084e36c886683e30a040ab41dd98a6047a0ebc6510be5070e328827925ae51620d1c19d0147057ca8d8e83195a39440d181c30146546c7418e51028e2e1c9d88bdb182e322c0eb40a39d063944a8d84d50cd2070c05193dc83473a0c728951b195a068c8d281c28347546c7418e510346070e13081c28347546c5c38acb04ee3a0c7288147200a4ec45928ee90345075e1768aca8387051c565838100762f6a0afc1c303ae0f5c4d7815f0c52033a0afc23104720f5c5638bd728122e0c1aa886b10d21ebc3dc94e3164613dc70e91131956057c60941d7aa3e033c13483d717ae2e0c51f8c8728b21ed44088a2b234a31aa0e1c1c303ae304c0eb8c4703ba13541a6866919560cc45638e5d17ad077665181d783ba075c5a789552d625b0458082691ca2033c60a8425263210c45fe41d78336077436e81d7064e1b2443587af21ba09a406784d50cd227bc095938a83bb18ac97b819a83af193c19386c90f0221acaf58a0710721094310835083ab328c1448b20838f04b472241c39f661b147418e5105060e0413080cf038627bc0cd8d552bc9070e5eb8cab00762b1a0d1d45925290676654819d0346190465a419d834632d40ce8593120e1f3c0b79550833b31bc0ce8cae83472e240d18acd0c620a3465941a3995e0b1cb60419d97120674522951f1951067664684df17ba10c40d64175813e34220b4ce271c76182c721414f8b5e1c020a0c28f02e104e62d685af1fb104c69a393ec825f05d40b840e393fa29fa05ac0a5050601ac0a38c1105224ba474740b38b5a410a058c14717d22a3c5a3871d1755022e20284071d0608d404540a9996e2b3c1488bde81171b0c18080010d7e05f43618301011602a4000829107ae2f7a054c3d7159d022e35f86c3028e0f5c3618cb68113130c9ca40858d6e4f3a041ccc701e632e2023c64f03650116317943280871a848ce40358db20c62007ca0f012e2bd2006c035119200d4023888d008a020c1de940b277e0214023886b00863f6c3dd800f001a02d405880b30cb621443a490cf053247541ba40858086011c43580848107010c023886b006a020c1178085a85e2382041c043008e21ac35886c90c5600d40418d3911dd00d6023886b0086021404486b10d9218cc4e98043008a011c43580890d621b243198e4f045e178401a87d9034648ac47f40898086011c4358e4f045e5ad44a040858086011c4358e4f045e020c7284035808e21ac3ec87bb0086011401a808512be24cc48583551196393c82692f3045d0216023886b0086011404480850d623b0c364808786624b7a042c94d12124eec3e4879b0112021c90a82690f9a1b740218085128a033c0cd837f1a7603cc8c8842511e500d6023886b0086022c873862b008a011c3ec80348117011c435804321ce255c31988ca808f011c13481310116010c06780151f66070a045c7c5008a021c0f8804704d2050409880a90f8a1ebc0218083277625444998fdb25a614e4092812f027607749c840478116011c09887af07520754b3c80e281171f143d78045010e0df409c404782621fe43ae8087010a011c0458015033a248c6d888b481171fe43e2819d025d011e045808710420e4c27a87af06c6011a0a0c08b010e20841c981310ff21f140ce824c8273071c4854131815204c402188fb01be26ea098c1312d6a08ba098c0430d5a38bc36440e38086066c0b440a981c6050409c80a90d4e1e5c0218085011223c40a795e51246194409882f0829f053c02140e3828204e4054804507d2038c1d496788283084c09cc1390f8a4eec3d78141038f516449941418f8a4eec09c812f04ee232a09cc0a910421ebc3cb82bf05d604e4134837106d60494340890d038e021c04581d711f104e617582bf008602a443688210f5e1e5c34e80850112033c2cb94130272099469d892f11f104e61d58083121a069467281410272413c829803885d70afc022804301521a9c436879707d21a74041808501120bac067859707560bbc69d864f0a8223e40d28ce5276623ec828904f2bae03cc4ad42efabca26ea175c79704d20bac3d794590f2e02140448d3b11e50bae0e388fe857f02a41d4969b008a21d43ef82bf04d216943f442bf8f5e21b4410836b28b21a0413280430d3a193c2a0893c84cb021c04581d71359084e3e28045010e07c60f8890a81531fe43cb808b010a022405489890b0e084c47f865305de128c19884cb0cd1084e0458087104226241c987c5049a09a4109424d8086033c4d68015025d084e3d7816883ab2444a2c8936838f021404495d2815321b43fc87c50f2e011402180850112193c0ce813b033624dc0548fd70dde25440e188f705e209cc46841c3808a0fa416a90ab002a0f1a054c0430d3a264c079854113050116054804500860f5c47040a980860114054806b1c9e08bc1428282815302a4022419d811602143279258815321ac05482690f5e) (q (ReplayFast.packedGroup 6 0x3b5cb22817d1a9d0d96095878286671a9419943498d161ba43528d911b3e575c18e43338896066c89143218fe20b1a027c6a50506013a18ecbb9033633ca18cc12b21921a941c086a705063554608899f00ae02ccaae8055077a364207fc0ff04910bbe1418dd51b36358c6bd8cdf1bbe03a425883f700ae0aac02a803f06420cdc1e48dae8587346c43b8d02853b09cc01a425b877a0d5426f836d0f5a1ed43d7849510221f6428283ef0b12052a11fcb3506fd08c6879898a82970ef43dd87d9111a40940a583ed277e502c19080eb0b3e0dba0f6c84f0dca223418e405185225244822823d05ae56c4028874b06660ce432a810d05dd044613b86b3047a0a441aa83bd03da56c4a4880510f16195c32a8111063107b61de83550d66176434f9285208a2234447889304fa09bc2f587af10be1ef442387df0c1a4b4c086925107de105c29781f7070d075634f86e50f6e213c44687bb0d6617649bd940b25a60ef492893bf220e33c408686570caa14b418c41bd8bb20f141ae86b3052218bc12d8b790f761efc3bd88490a5618420d0c3b90e2502ae2c480aa81ef02cc63d806f2091030e07782648167030c011809b0186068407b86c50166140c1c081bd1432293451289ed1c7e0a443188b490076287c19189f6837b04b45ef8acf287632da0d0c0b3027503de0618170813b0d94829408d811a02741b381a11f5502ce04d806f0dfa1bec05991ad065a252404d80c303363a0c03783f30c561bf405991ad065a3c1c8fb86c910d61ebc91685911ff20282059c06f0df61bf410d8e832a8e0eac0de8591034a1f4c06c80b30cd23fc407b81ec816716440598e84837b005403795470186066c03786fb1d060fcc3158e3323ee1b24436869d27e215040ea4015802a3eca061c0c300de57fc2ca80f301361bf437d92cb0b5626c433c823f1526136c1d58e848033177c2ee87770031057e09d815e8187033c0618282837318ac6ff40c381e601bc37e95ff1d061bec2d581bd1292030c815415f943242d45e6413196c62d147588b5281f726f436b87751d6101be3468645016a03ec20e806e81f702d426a86c30d1a1914b2e80fb0aa211da07dc4d50cd203ec26a86690d1a191c03786c71e0a1cca037c68d09aa57b432280f3037212349ee87011d0201bc11883dc81bf17649bd40b5804604c40cd8171016a137c64740b58d7e4f7c3ab80b50262066c14e86a905864fe4365886b0f5e057c1a4921101be47c21a4c0cf286e286206fc269019e1a3432382c50d521b2c43586bf0d0a4d2c1d88349160609c406f43499d624a745ac42c3813653a404d86850f5e2034282812d188e28942c892111ff2267c8f8429d8d521a34365886d0aae026c5ef8c4d0a82191c9f882c51f663ac406642318d1a48aa098c0b50d7e08c45b886bf16fa29fc3618147172a1764098423184621afc65c423184620d5435f86c3028e176405a87570d520a745608ab709be0b0c54d86dd1f4d0b0e35f8ab715820d5405a87570d7e1b0c0a385d90d521bbc218894b122a142450186db2422068a14ec6bf0d86051c327824e847b0bb436f824e84631afc36181470bb202d45478bc517a204c6317894a816b02d40cd9142816b1afc65c80230d7e324c26f8be30d86051c0c486ef262202d436d81a30d7e2f8c01181890dba033490881ad162102d61768ad28117022c3618f971a7a4c4c94f823081631b6ca89408b826208f404d822d04c20b0c14e808b117600041d783a7016a02c2161ce8307a649e4437408b81161bf2098c3f908060ffc37e86690e0204c4806423d8d7e486c81e899d1d060f5493c82319fe219a210bc53906621b1403981730a2e400c0c48113255904e61fb9244825f164c2a38b39116d026e161838d019e026c957900481432e040a0409b8136028495e8139025e14e4493821708c619a2097c09b01424af409c92df07ae48242f2840701e62e0409740a18142101c07980cf046209a41eb9209228604ba050c591075e026c2d680a10f064ae49f6813da0ee1bf2050c09b0b2203cc4e086870c8a0ac482e87828137102c050840d0f0608f406092eb075e0d2404d8d8d0279103605092eb20ee1c02050c48901421f4a205c6fb0d1a033c20391330e02191c1ea934324f5101e1d383d302621bf20b4ce1702d10f4620c839307a22192177c20505dd0fd6044866487e7199c37e90e90df5006e1d48ea1227a006c5384393992e0e4c64f83f30336546c0a343f387e60e4c64f80f319122dec5e7869f0a8240b49388abe87272f3c64883f5187e0ef436c8b7b0d3e0fcc1c9888d111e224c3d7884f0f7a1f7ca2c92d30b0e162c92883ed21420fba1c9c3f307ea30fc36c8b7b0d3e0e4c18e80430dca318c2c58a39080b1a9c9c5431da8164efc25e83bd06aa1f7c3db871b07da0fbca2c902501d607ec18e4393992e2c6c5bd827907260fd461f8abf066a2dec32083f5187e15548ff8bcf2922327a1c9cb7b192e2c6c0a3865107251006329804287fb194c00b43f5a9ce051c1eb8c9687e7193c64b43d18bfe19d20ebc27903ad0b060118a9f175a090461a8c3107a230cc1608b5a87a35ad401143c78fde199a1ddc54d0da10e4e67a8abe871b0a0c06740df95362a6406f8a5a80a30b5cad8852d05d900360068050870f00348c4437d801a1c8a0a9c00d02a5) (ReplayFast.packedGroup 6 0x14636f8ba500a2304a0dcc1d3033906de0db864f17ad06de35983b906ae06da028c27700a106de72d82910e9606dc3c5418983ae17644c081c1079505f6315877c82db001c919416b82e2328c0b580a3033a1b64351816d02fa1eb43db87b90c9e1b9450b875725360d54812854d05224574652417d8c9e05b40be8a1724e22b120bec0a3033a1b643518bd502eb07540f6416d827231120b5cca702cb04e403a813b17ad05666df8a628293525c52b41398272539c0a4815914862f6c6568ae518d9058621891bf03b505660a48139013604ec5088bd7147e31ac1aa9037038e328c31585a30955052609c814902762f5c0c0862b044a44a20a4c13929ce2f6c6568149195a2b2c93887b70d5652ec0f48c1706fd05268d294e7164a2f6ca5d86511596028c95480168273539c5c3813b170504ae00386ec82270f141ae87c70f9a21b43de889324160544643409fa1ce21d43ef91012ab6572a03ac0cf013e01d4059828302263eda03ac13b019e027c134808716c651648168a250d3a3164b6286d900ea2c24b0e8aa8813f04ec0678269010e2d8ca2c87ad17f20a0c04f8c590166044c626409f86ba0f1439784951879021e04380b3019e0e3474181131f6e027c31583f30cce1a34ae7409f810e02cc1c680cf022609a404f96c502b1044e079967905fe0bec26992ca810f027c043813b019e09a42fd8b97223a5b1204fc087013e044c31580cf02563c1c17a86668257033c134813b010e04ac528809f02262cc495581390f3240b4a2c8b968273025c725412b813e18ac04386710227238c315813b198a06e41f986670cca1a341988103097e191c39982c51d8630841ed87010b5632da04fc181010e04ec5cb8b93124a3942043c09f0226021caad93570c5604ec09592f7196d04ae3ed886d1fb61bbc09d86c51e0e4bdc891811d218a095c067411fad6a291a089c09f077a1ac436487c125de21a443a87b90fbe0fb418b84bd077a4c040fd80bb81d6196c3ea8831058e0c040338374813f027c05d80e9866200a205dc09f077a1ac47178716813f04ec04f813b0d621b2443a87df10d21ee44388849077a1f0432a92ef136e291c98083ed044202ec3a48acf052256241ba867f06c24dbc308409f8c622b3a027c0eb008307ec13240078082001c6e940418d0a047c37e868b01d21ba408f839f0226135402084c3000e1e44204804f013e335a08fc041022613642618687043640ac32340e9808203a40038029056103a608992c90082085434284c309b2135468786fd23b1027e26a8041098605942cc80070d161ba48ec85b10f261e4408f8219042a155c204804f1b5234946a18d37013e37446d78d0b02ee0d2204fc6a70eae1a94294809f023a06240cd864f254e3072027c6a506390106089800702c2044c26a8139000e1a1435286a702ca052437f8041023a199c31e846326560d9c095804f1b0a360c6c38d8f086214843788c66809f018c07382af009e35d46b98d71062a03a2027c007054e013c13f8d5b1ab203a46ae412b800e362c6b282af1afa0a9c02740419bb605946e484b9029236bc10380071b120c5409c80e700c6044c3338ddf0c5618f41b1816d0c1601046bd8337054e013c09541498d0a059408984d50272018c003816b0df605246ed8d891b92377c25e80e7062e05d46968531040a0c848d041758dce1a244e585770665052635386a5029105ae0898139000e05ac0b6866709aa001c35286a708c64cac1b38d85055e356c8368d7282db36ec2318ddc82d7001c96f41658226001c0b24149829204720b2c4570ccd058623686668273044c6708139199e058466f8525013e1a9435384d5023a06240118c93046a400a0b0cce10272333c102811308aa118466d8cd90a6212e48d087ed20325704b548ccc8273335467081130dce1a9c0b5816302ba337c2e78ccd013e008c29084ff19b6113466c412b800e2872089c0070cd1042617c8bc0809f001c3748255009d03a610384b9064235e2039c9cb230a060a027cfe10505001e1b28007021218f4152400786ca0c64089804f0dce449c039845b02560a0c0748cd5000236546d28d550556001a074c11306ca03a418c804f0dce449c039812b05060fdc0b5806b05061a9460882c31a9e35641b98d1a80e704ac14186630d0a1a9435381390dfa0bbc1b3811d1a9e0f5c0be404f86320d94373847108e64904095804f06320d9409582830dce11c4920847308be03a431586850d4a0fdc0b3817300e61bf4398805506ce30443f08d4a809f1a9c0278d9b07ae450a089c63d06c901ce18c83f701d20d94315868b02ce11ac238847302e6044c1b380730e622abc7a441139a5a352c6ea8d7b1b5e3724689837301da0c7c256837c80e701cc19886a50d4e1a2499583670312085c0898c1c823b450c65c41098d0e5742074c31908060d9408480e919a904260b0845f08e605b46908d951b3614a40ba40e984720fec20186e70d161ba435380e91aaa468c14193a306063a2c67782df2c720d1c43f81bb1a6903a612383fb08060d9437386e906ce366c233845b08da45cc0b28d931b2a36641a38d21081e12b40748109064e258c08e800086cf1a9435381892656373413b914319310b0e35282831822013c6698d3f02ee05ac161436586321b9c89386850d4a0d9409582831822))))) (q (q (q (ReplayFast.packedGroup 6 0x7b41d688ba8117065404588ba832b00ec0ca82c700a106560ca8a4f0b0a00ec663808b165e2fa436c82a91729065604182c318ad022e04181e918ad020e5ca8cb9011600ec041827f198d022e0418cb902da022c2c98c7a8117020c01d8cc705aa022c527827300a25874a13874104122fa2045c0830756074c65c4083807609cc1f48cc718464c241ab8c9921821ad44a390470662223444987af0f8a2cd486e9597149e09a416282e10a9e2cba01dccb90076293c0418b9501e601440ca8c2318f61b6c7d988bb18223e22041c083117603cc02885930076160c36d8b95011627440958be9076654240928296810700ec527859301e601440b68c23031e022c62b8b9517d20f9c1db81ba807706d401d83cd045500ee01d86ef0106308a0cacb9518f601bc0ca408b97d2022c5978b9513a22b64604828319320d54a7187ad0f721af4728814704c20a4481f8b551aa23d141da86fd0d1a1914b2e8f3f0a5e1814930408b93a2022c9a19112858f32e42c68273224e315a139ccc704e632e20ddc1bb1a1a220463d42c399720fa415bcb9b18ad020e663808300de077c1c181ee85631a8c43d42afa54e308a155c3af02550aa600b8ad884ff2b649be8b2f181205ac01a8a4e84e72b645ca858d04e605b45978c09066a52445f44273972a0fa46118cfd06ae56cc59782730fb21ebc0ef836d149e049409692ff18f509ce611858d2b6a087caab41bb825a3432046c3e103cd00ee1d5803b03ce014201dc03b03762cba01dd61d011a2bdc0a381e317d20e0401d8ad88377160c36d83ab172a194c64c84e717d21af40b5810507ce250c03781bb0bae4dea132c26313e606b426f8ac284c7154c71c40df89ce1ae406f425785ee04aa11ccaa1047200f41c98b5d187a193c1278bae841709e410542399882259461e82570472066c480822a8473310461e823916ba0b040598c430db2439c4fd886a84af310409d8c3c847318b40cd96b5072508960798050800f001c1af4221800e3fe203dc00700f5085e0038422840f001c4d241ef800e3a8a0f6c00725a1079e003934a83bf001c9c541db800e098a0ebc00703bd0756003963483a7001cabd41c7800e4c520ddc0070d31068e1ef819d97660f420accaeb2a12015a07dd0fd05c2565a051c0b319e6028c435886910ea1ebc3e287b90fbe47c4a11804906d203ec5f5917f175103ee1f783ed01d602cc35881ef2a06594c0fb8313055203ec6128f3527ce12f41b7413981d60992051d20b17ed02462a380911f71027e5f580552d89014604f94e70272028c5af80a31762068c36c809f00a21554824915d15461a3c624952318560bb209cc0a3013e539c62340a3814604e45c140a3814604e45a040a38376056402883b1038e17ec117862f0522027c051819d077a0fa40e983df18a60b5496541d38c823e2a0e3c09f027200f45c241598272056457641bb827229da0acc13914ee027c051819d02720144a87859911ce2dda09cc1bb02b204e4051819d00a206d44f781c182264114a4895252b6203ac0fd84bd062e01941b741bb838215fc0dd41c18272028c0ce815902ea193c09c41758db21a8c0ba41bb813e498c028415980a2027c09c80a3037605645de819d150e09dc2189191037106ee09c809f01460674543827700a2537c0dc842d0862534c5de4159aa461a5c2a6859724e608ec0f388e72aa62bca09ccca317ae068c04f805111ce166416b8ac682270d541de87b081e30ee4108409f834603c404f8bd70272304c0898cab2d3e2b1a089c0f1013e06ec09c8bd718260d7462383bd1e0e0b1408983888273001c04f80512bca328a04fc00701e201440cd938b2bca027c580815915d9027e07881bb0382071c5a08b5f03a618cc19a82730272027a0e9ca77038f001c0e080f1037601440cd938b09565ac413c946b0c5608c4b5a8c488383001c07881bb00a2066c2ca95e5174a2fd45a7946128b614e408841bf890a12820ddc0f107ae001c0288ca32af21e0c0784139a1ce21ac3e28e47277903c65c38cad01e204e20dcc64f0db206de8af82b706fd04e609c81a3195a193c5c38f1117b505ae00395e482cb10b4156413980a2552476094c682230ef43d687af1fbe1f6492793be80a3068c0b58165027232b45eb855322ba32ac35d8ac705222e0c1aa86a3147e044402881c1077a1d2c2c9878b037e1a6a09cc16b022201440b2869f02722e1c53b855301462d048ae819d170a1b641de86b70c5e281c4f4869b0b262da209cc16b022201440b281391596154c0518a8722ba06741958ac9246a075209cc05102ca09dc09c81b7028e176431781a30db24d4c7a041b7ad6a05aa09cc69f022201440b58553014645740ce86d902722f64520858b03d904e6051819d0db20144127862f252e1df2088c05102ca05ac09c8b5f1896154c5d8915d188e31241278aa280a312ac0b281b7000e05ac02881bb2466164c2a981b90222457432781c1970628fc5eb8c6b195604b4148874a837704e43278c4680a304e40288bf5188e04e40b5816518962ec42a986e1014606748ae8aa3189206f461c405182ca01440dbc64f195901460b585530dc206e40288b4f16822e0c8ae8111170a06f45ba405182d6154c028915d0c9e32aa028c16b03720144088c64f158d014636f8051036e22b451f81111429) (ReplayFast.packedGroup 6 0x1a541cc864b27262dfa013c0151f6e005402c801505aa3c1c0a3803b0eae0b1c31780270045016636c8260808f51c40cf402984ee034200ac2d5002a00a41d4816d060a011c9d18d2e808f0ea40c54029802a0b542434015802a00a410d92c0805300a41d4816b0b4e0162014c3a907b6017495b8ff4802b00041068029008e0ea4aae816d002a59e42e0806f0df50056000801501fd0176aff967900dd016600083a903da05ac59593a3035d011e014820d0002499a015c64f007500a6334820d000200a40808249008e0ec402c832d0286153c01581cd04b101661068101008e420416a8648808f08340008029020209241d892db008e10940eb80b506120cb439c404780020834014810104920ec452f81e10255000602c82cf050a47ec02c8047076a0b5416280010075011e023822d00b20b3c14280d525720eb40bf8c012581011e1168059059e0a1405c834b05fa0ecc02e8061008d02e606a92b9200a41dc0a7406180c202e2142d2b9267d011e02c828504d20b540a383ad025615fc01d83670bca014402383610c9e17cc92f862f02f5011e34f819f023a0bd4023831286cf016416a836104d200ec14281470bb20eb4095857f06ce04cc327915e86cf00ec14283ad025615fc1348367028e17641cf8431076e18bc7958ae5019d0ede34f85f5107a193c9dc4367833e0da40af8367045e193c2fc43b380b20bf45e44059875a0d2c184830500b21f5a1cfc03b0c9e0b8401d80a3049e0a140a3408384ee0b0a000c001010500ee000803a811b0004046438f80023bf2007c001001d0e360008eaa8133000404c40e38002038a19fc001067d03d600080f4820f000408340ad800202b202fc00100bd0e2e00089f48713000444d41478002051a1bec00118210dd60008afa86df00049744369800228021b3c00113bd04ce000813286cb00049a943638002305a1b0c0011f350d7e0008eac86bb000445d434980020f821a3c00117710cde00095a686670004a47432b800252f2193c001294d0c86000892c863f00044c8431d800214fa18cc00118190c4e0008b7c861f00045fd430380023142180c00113e10bee0008a4a85f300044fc42f780022d9217ac00116ad0bbe0008b4685db00045b842e180022f12163c00115a50b0e0008ae0856f000458942af80022ca2154c00116150a9e0008b36852f00045f1428d8002317213fc001185109ce0008ca084c30004660422f8002320a0f4c001160907560008baa83a70004601419f80022e720cac001145106060008a2082f7000454d415f800229520a2c001163904ee0008ac08263000457a4121800229aa08ec001141d04260008a7e81a3000455540cf80022a3a059c0011475028e0008ab6813f0004518409b800210c401d408787360f8a03acf251f8e156c7df406ba82e014202bc4eb00a1014e16792ca8003014c000807480a7015c0ef8052800300040358087027632dc066969f17bd01d602b813b00ea014c0ef8cba80af01d4035813b00ae2e5c88e809e80af026c000806b010e04ec02b80a318422e4c1ab83c51a021e0c62a40a380ae026c00080870276393cb4f886b22f22d4a02bc00100d6021c09d8b451752015c5f386312b15026e03a800100d6021c09d8b31033e2cb203ac0b301360004029874d2c19000602983ab00024b84059400180ea014c1d5806b02761b140e987830702028c1538000814701d405187830d8a014c1c0828302760eac0e9806b23ee021c06786970d22075475c8e2b1d7e11cc235812b267216449f88194819f0eac1ce83a318a6069496540a380ea1e0c76b80530756074c035813b0d8a028a03ac053075601ac09d86c5045e077c03a834b01470e04000c0a9000101d616a938500561f5a029c0a300a6026c03a82608147014c059838d0b26150c06791fd0fad014e051806b010e04ec0298c97179a18c40c0405382760e3403591f70146034406787d704d2014c08485390a760c3c0bd8bc08213033c134813b1bea0424a1040d181a2028c1c6806b010e04ec35580cf04d22f7c59f8cb681a304ec03a80a3071a057c5da8a1917d603445e0838f17520ea4b3c8bde81a301ac043813b1c9e2f9a051c13b01462d145cb809b00e9028e1c6806b010e04ec5c98b4500ea5a7c0f48b5280d75ad403580a30c42033a051c0d1050501ae06882830276034405986c5023a01ac06781b51e0e0a3431e82c52cbe5914731868f028a04c40518c4c81a30a1406896b504c2048403a426182762f7a068c5e10c8e597c31e8622810f09cc043813b159e0984035826902762a2c06896c484e71e0c0434261827629ea043c13b154e2b3c545951f010d09364868050841315d4028419ba726014209dc13b2a3e066a0ddc42d0a824ea4028419580a21b6c223417f841a408451b408b876a487c6794083849a37040b8403b997200ec04182b68077293c5ca803b18f604b42c4819501160aba01dc195149e022c6118b950d4600ec663817f00a206cc64c417f949e05fc5978cb90106315c15d84cb0a8e2e54351803b198e1b64404417f9972020c62b82bb0b26022c6118b9506ae00ec66389d1075a25e40bf8be91b6a0f140928d0d06da063c3d6838b00a106560418c571972065435588ba832b2e54527808b184600ec63d812d032a014427090c11c19065665c808318ae)) (q (ReplayFast.packedGroup 6 0x2445cd824700220e9c33e838b0d4203cc096809706424f7403f8219014a02dc92080c10102025203fcb9b0d4219f409a8091002204b49ee83210716091c04b801f074e154407981252636020403f84d52482030404a821522f60df44e64095812a0362060d24103b6091c09a802b0b520c4c0cf80c12a5a1022060c13506620964b5a803b06fa27140a34095874e0f3c9138094816f04d433e80911736004400f8247074e038c092821902ae272c0198281053e37a2052c219074e133c26b8fc920d6102419289cb0741007e123855117364554052908526ce479406080c5269e086c0ed40119736154433e812500221c540529085014e4c6c62f8243003e4c7a008cb9b0d4219f409a809107160acc0968551048e02dc04c817905ea025c09282b900224c6a0bcc13505ea00ac079818d02f206c41128213033d05e61238215258100462a881251cf613fc739817908a611940ed8e7523ca28f40c785991cce39a470083c300210ae65cd8091026a19f42a880e3056602dc0168125026a02445cd824723d2154473d84ff1ce6059c04c812d05ea067c1e282571ce216641fb93331c0223340ed8fac816f091c5cd812525ce02dc8f48cfe856702445cd813501c619f41c580f3023a0604138855c81c7038c18040b985da0adc13880a281230494016882f05765804048833a815318ac05c80a90d820eea12ac0f300122bac007420981e643420ccc1dd0411061e7498624817310b40548461087210dc05c84d909aa00ec232802d0996061c6b4828704aa0d7414181990db233ac0af8097054d0666079869f10c606dc3fe81310332047212ac00104a90a1e01d827702ca0df212ac8e30c560e0412a8039050e38d484d8ea1240909561c0802d0066095415993d129f10ace471862b05a2230212ac62b068e0f7c15c82550565061e23282e10702061a170c001020a0ebcad188c281731354163402781a204242c9802d05861b640b6817b03be009c079823e815302a40a384d5017200ea054c4d5085a0b84230830701520bac1848c4f0c5e2a92184c62b02e233ec184862f04ee29240dc4309a9420bf6327817485d702a401684d5197e18bc56a40a98c561184183850b05c2135405482cf805a32ea054c02d189a05c456780a905ae1d2c7a78125059d0b8626a842d0c5600b467d91cf02e22f945ef8a8904ee06e216dc057059f077428a42ad83ca4b54a2d42a186560982142c2ed05c20ff415b4265890247cc0a342598076056c099425789aa08c49ed82f684931b6436d8225033d08c60c5813101e60474016819f00761b641bf879f045b1b34084421b8aae16ea0d8c557036101462bb8050842f15e4028420d8af601420f7c48900a106a60d4805083db122c02841ab835601420d2c1a500a1079e278805083c3164402841dd8b1e01420edc58d00a10586327816083af1a7c49740918b2602420e6c6bb207d067601682ac81ef03dc63e419780ca0e1a0a9c0e702a5062e016816582ca05fe00a90aa82cb05c418982f526fa067c36c80010056077c07982f7109e2234431883d077200ec35a90470b325ad40a3923f021204cc489415b805a05920a7c0f31f5e0b1a0a5c02d045d050e1de87d902960fba079c3272d6a0c9c1b280f306be13ac1569601085a04942c5803b0286051c17c820b0239050e193835f0b16009a097c84306e1045e23880b482071b644f441018b0e42b207ecfc50a523bda05ac46f01fa02d4368868d022d03fe55c8a9104ca2a0207ec46f060d02d623889b9011b11bc23886d1011a02d43468691005a288c0ad40b58d22487a046c47108de40248ae96ab08b2135401683df02ce067422c846508e211bc368808d08561354016848b0b610236238808d0ccd028620c8239005a05c455d8c8f019a325413b8230811b11c4237900902ce01fc07e817308b213541a286d10d224574b55802d07be2ecc1e885b11e660fd47b98196805b546c016405da0320baa016c05d06ba00b405a805d0a06051c315805300760df448188410f6e028202ec05d00a6109401180b500ba06d40468363005a00ec28181470c5627a205ac05d00a604141d58503028e00b4315803b03ce008c02886db13d1017605a805d005a18ac28180530c820d741418147064e00ec1be83810bb2355c7a0405d80ba014c9d840b580a63edc02e4089943227b41488a4c805b017433280531f6e02d41ed80c101a6031c33383f30e021a4404483a5204600b205ac0b52a8e1a3488c40b58cce37fc081908080bb546c02e406186ae0d540ea405d8a06051c01d937d0c9e01841be800100ba02d413b82ef05ea0bdc36e866080c300ec3278503028e014c03087b3107a240c05cc62f058d01860298171007602d49388060816b014c1634061a1ba075202ec0530eae1094193405982e23434066405381e6098c02c806f2bfe014c1f386fd259600041e981da80b3098c8d2805380ba014c02c854300dd0176079805d00de1bec37e81ef12920f641cb82db1c660a8410b814705060df41c08f5880bb03ccb3c805d0df61bf473581ee80bb03cc1f3868d025e191202cc0f307ce014c346806f0c8e19142c988b704ae5712029c0f31f6646b4aff8052804f0d24b3c4015802a009c7db80012aca077402c810522da24a202cc015004e3edc0008c5305aa0ea40a1830b07ca) (q (ReplayFast.packedGroup 6 0x102417180212139003e01d801f000200c400a801100120e3411a800e80d7007c008803b005200c400a800100f605cc004838d001e08d41b7403180622e6c00f4031803e00a426a80311bce30b40bb817300874f6caa784770c7a466a018c01f00020df414184d500220fa47688031048e4f6c8788eb703b615a40768ea903ea08a43b7880b099a371c2418ecd03d63b3a018c01f00020df4008802d06c200ac018908504a900c6015801f002200041be82830a72041c8b0803b0c5618f423381471d961764aba82588053007c0008283005200c40b84029806200a40218271003e011e00082ae8087010c00f80010052355c018875727be00ac42e8aeb205a0e2ca6d8388808700c43ab802b002a497c0664031806200a40168287003e0044764803b00862e6c6f38133185a3d5a021c01f002208d401d403180520bb4015803b003e000415b801128aa1ecc41e80452d6a051a014c109003e000401682c30db200ac163801106fa2e6c038401f806205c401480310086007c3ab802b24be4f7c36e887b21862d643ec8357005a0abc07d8260808700c402180150199010e0188047005a1d5c01580230156057c0598b1100d9007e01880b7005600a40188757005a05fc1b0801f07620d1c108401f8086007c0144043804600c601493df005a00ac018822f05da1b6402182b702fe074c05f80f300dd010e0168031045e1b64176803b0052011c0158279036e03cc00a81d3066e02ba018c02927be00b40158031033e010c17a83b900d501fe016819f05ea0ee4124807f0b325204118406b849200b40cf858700d6166403f4043805a0594098824900760054079811d10c61e6c1164031808e00b401580310f6e027c04d86d90085027e36e8042806300ec01680311bd60b0c014803b006237ac36e8383008e4f7c01583b9015a03cc42782b110fa1b943ec90c3102257540c680c7025a027c05240c78a0e074426e867303b654ac02840ad807637ac36e81b521ba09e402180a586ae1f7c3e695b521fa5754acb80eb03ea0c4419e87a7044d00c601d8047005a00ac04d80a50062005411081e90db200ec13c8587036d029636c80f3008e00ac05581b7030209e40bf80ac813709fc055801502bd00a61608587005a0a3436c93df00561b943db803b01360c3c17b802921b9026e016828d05ee011c0bf82a90db200ac01d801504f203cc0db4047808e026c1604047805a011c00a809b03a608bc1768357077202fc05282b6817f00b411783b90056221c0ef8756815f0d5c052cd010145027e016815f030202941ab80fa808f026c02380a3005a08bc01d93df017d011e07993df005a00ac0bf818b06c2011c11781d300df02bc04f401f805603cc0c592a7005a05fc1b0818b01e600ac00f4047805a05fc1b093df031603cc015804700de007e00f812d07720d241084047805a0d84079802b008e2174816803b06e209dc0bd40c1869e099414540bf856e0b0414e809e817b0a445d140b983c2088205bc17f0199029686e804706e102760ed816c803f007c117409986aa1adc3c540958db60d840ee81c681270b9c43d81591fbe2a04539940b14dd01ae0b2819f0b0e00ac124885d101e218c41e825900d6095c0b582f50b2a00ec015824910c620f443d90c305560bdc7fd866f06624b7c2f8407f805621ec7ef885905dd01ae01d806b05ee00441be816080d708c41dc816b05e9011e0c0812d03a500c60158595060607842ca857f0b2e4f7c03f802d00d602fc00a803106ea033436d83b9070a0a1c02340318afe1b6c37287df0dd600c41f6827f033e0b0c19a8211054d01ae2cb93df00fe00540f081d3058208bc1dc80318afe1bdc018857f0dee19cc035407f805a165415081e080d715fcb538938804b1b6c35186e5281a02c200ac16b002a00ec035807f005a041419f802506660a8414b86db0ca21a7c1aa8939090247cc9768146802b00543ab40918126083203fc16b02e1005600a8583039e01fa040c6510d3e09e4ac2831280d705ac035407f8756069402b89eb0b2e0eac0d2807f013a42c48a8406b802a0aba012c1a5005a07840358093017a031c06480cb004a02045cd8e1280d705ac0f0802d012201ac0f78e9d041902461d582d907461a54323406b83c201fc1d5809d046e18646a6904f00720e8c03590fb180101fe0f381ed0419005601681df002a00ec3278583000201fc0c54015834a0eac00a82d5074102060d281e1042d01fe130830302ea0a5a038c0f315d501be07992a6803f067c096815e8023024409a801101462e6c18f80f3024a091c2a88071012a007c98d808127ba02941d3806f045e1b6403f9349079e0d0c142407f9736024409a80990022091c9ee80a5074e025404f85bf016e01fc20440b787ee19a2037c06f0b5204f200fc135000202945cd824700e2272c09281350122004404f80b9003e07c44e640a5a24e076c5cd8091026a026400882ed013e074c0c7867d017221841e2814a812b01c41238551012204d40088b9b013e0c7c09292e72446459467f81192d320a6c0e54071812204d4008807103a61b745cd80a301e619f41424071973604d40488011013e091c038809900ff0cc400082ed01460adc05c94db22ae37e2008c091173604d407180990cfa0e2c008811d29b640b432986a1224e15040ed4011826a) (ReplayFast.packedGroup 6 0x190400a8437228e000436886910dd60c344c28ce3257607742c9802d190a457400a8511060e3fd48bb93970072055409181a7010e000401683071766028200ac5130a2e4ce44c280150002170c0ee86eb060e023438786630da21a3423d802583d6191200ac0010a2e0044804817308fd00463208000801b278c13b8a248013023c04840018012160c00880090052166c27386b5000200940138015005600c436c800d005a00ec34f86e510f6506c896893901621edc40a83bd0782017c17a838f06e214dc0858046805300940138015005600240188011005a00ec041814506320c4c2c1808124bd009e0088025007600ac013813106fa00a2013c00900761a7c079802b0022010c2cd803109ce02c436c887b102a1ad40068537021e40e4a65802707820ef4372879f008e08b408e404780ca1a7c37287b704f251540db836b009610441ac805d0299010e0188011004a00ec34f802b0db203cc372879f028a03d4981813a804f01ac012c02d02ca05fc03880f300560024008803b0d3e009ca0d80250631009e01d869f000200b40bf80710056004436c803101e6218c41e887b20720024041859b299612048f98147008a0dd2004c02b0012015c00886d9005a00ec34f8001008e05fc03f80f30dca1edc04a960100860494013828706e10256016804702fe01fc079803100221b6401d816505f608fc066407f80121094023c00900ae5834004803100221b6401d869f01e61b943ef804720c6087c07483f0808f03cc004805703ba004436c804700750046016801104c101be2a5851280230024831821f005a01bc018803b0d3e193c079819d00220d8442787d907e20cc48b082c302fa067a008c02d00de057c004817f054e025c00880f30076193c006842d086e4bf491f96b52336067c67b81b680df002401682610a8601bc02b923a80df0054016800904c2067c13f803b0c9e160c92f84050021011e0238170808703cc018803b0d3e135403f402581e600b41b0803100761a7c021815f0c9e0092021c0f3005a0d84018803b047e010c1a4864f042100c6000802d006205fc18782f7012a0654079803b0c9e0a3436c869f00dd02560048ec1012900c6000830300620004154803b001200b414686d90d3e03cc0ca809501a2056c060409580020c0a041c27307720c62023c0092a4e0aba006c00d008e01c62128008808f003400a8047019a08ac004404780e2011c01d827921ba40b4006800903ae015cb06407b8d6a411c2cc859b033501c6006800904560aba023c02d008e05940984047801a0b7c004822b02e100360068001005a05fc1b080f300761a7c0b28047032a0a34187864f00df0d5c0008009047241040d9806d824a01860ee80572949011e006802d02ca05fc1b080f30076011c0af83490302193c0784047801a00b40b280f3008e00b40bf8361007608fc327808324bd011e006802d02ca05fc079803b04fe193c0ba81d4804b1b943e6885d205a097c883400d80d60d74000803b008e003415483bf0782000434f80f30db21b943ef885d205a218c3fe82f9055200240988127005209bc13e802500c20fc410f8223055e185c24f84cb2b490186098827701e601a434f8061260a082425980e080c301a425680c2804b009400440298db203cc00481b7004b056c157400d808e1b64035835d01e600ec34f8009001a02cc431885d10f61e6c8169039023a09e4014836b00c250742cd835b06b2124c01290831a75018613c81b8801b00ec34f80f3008e1b641ae8009001a056c431879b00020b1c3668302801b011c36c806b06ba03cc034803b0d3e01840fc80c1260e12b4076800d202a0c6c14c88030fc9018602386d900d60d74079803b012e01a434f80010dca0304983828b0fbe1d942568415038a07240ff810b00c209ec136828900da0fc4068406d862a03bc52e40618d3e4c1c12e82f322be03bc2ed878c808f01ac1ae800101e600b401d8009051a057c1538011012e01b402381470bb235148af85f71152120436d883f07d6077402b806080db00b4036800880d70d7401680090086057c153801100d601b60ad8260802300b41538011007501ae0168001051a00ec023814704960b0a030c763246e0832023c09723e63c1c24082c510020762021c0430db20d7400080f300761a7c00488630ffa011c11c81950d6a506c04b86f7060616640ad801709024e6a023c6d901e60d7401d869f293604ec36c80f300761a7c004941b03ba015ca93823080871b641ae800101e600ec34f80090552051488386b5043e1bdc15785992145004613c819e800300b400896b5000100c67608008803f152c2768fbd027e1b52008c009000218f400f83a723e6061c008812a803f00c4079937d003e011c1b0817100c24bec1634031a5c60022014c1dd00ae20ea00bc057033100069be803b028e00240168001003e005c317836902120484067814f0291005e00b801f80020d7200bc00900020df4016814700761764971809501e63d02008c1eb03b9003e06990568013002400f8001005a0b1c13082af052e1b6400487570056005c0b84009803e091c018801509aa007c014806b0012379c61681770085002600f8031002a0004141837d0076004400780a306de10c400492fd1d95003e007801f00020a0c008806b00620e9c00a9085014e)))) (q (q (ReplayFast.packedGroup 6 0x2d407587d11e5e039471040ffa70a42ac91582d501c61a5467340fb8b3a0804053885b013a025203ac0bf00ea2af207ac3ef01ea0fb203ac3bd06aa1a8c32a86570d661b6446f804f204a494430380f70b32166c2968acf10be019406481430c12049416d807481ef3ad407a935681e70d5404083bd0caa195c35980f301ee18bc300837711a6013a07bc0810d660ef407985d906aa1a8c32a86570db201a403382910526013c92880fb29224d5c1f6827d040a1f6441c87af10be0db408680f681f7195404086b3077a03cc32b806900ce0a44027925101ea3ad4102835507de1f643d7836d0db21a8c2ec885f021a044c41c827d052603de0cb841326fd03d60fb8138809f1c6c3de88930fb6411c1f7804f07d901a62ec8355077a1acc04c837716f207ec3dd87bf0f7a1ebc42487db24e218441f68069027103ce2ec835528b6070c3d68601287101ce02080150a2a1a3c063404d809a01ca078c15d00e503ae0b38072816b058c039408982e601ca020c16f00e5000e00182b505b9002e2ec808904de09f407580b504f20d5435b86a30db20104033800b00d2594c3dd87bf0ff2217c424833d0e5a18443d187ab0bd617b43fa880b02ea156426681be808303ac0208088816b07ec1aa86b70d461b6425e940b111a223c3d7885f0f7a4b4c928834d0ed61c12044c5d9077a0d5435b86a32a4a4efc5bc8f0924de3ad4137827904fa022203bc5d9077a0d5435b827d04f209bc351807726ae4efc5bc8f0924de3ad4044c88d052a07dc07587af25a60d34b4940778bb20ef4044807707d902261aa86b70d461b643ec87db10be1ef4928852d13cd01de19880110ccd003600689dd05be09a413b826b143222cc35b8355077a0b5c03b8089149a1e2c5d190250caa195c0fd87bb0f7a1f143ed83ed066203ac9c287d12b2e287a03bc277023d01ce035807280eb04b401140438b32166c03a4033802a1452017c07721960a3a010c033005e00844d0898c801b010c0064001816a0002049c0430125022e021808a81df010c0d140ed80860f1a074ccfb000100f601e8000809b010c02640e380865572070c04318a5037e0218bb281b3010c67940d78086572206ad0490001034e2a4800081a3142c00040cf80864e1a065d1ff000103264738000818f40cc00040c58da20002061c043189d03060218a26817f010c55340b780860b02059c04312e902c6021896e815f010c4f140ad80862892055c04307bd029e0218c4c814b010c62a40a380862eda050c0431769027e0218aa48137010c58440978a8a000204ac04317f1024681a8000811b008c517408780462792041c02314250206021823880ff000427a87570b123b9c4f0407583b6173202bc50f00ed00ae016805e803f321401581dd00ae00247c8801e804f035406280d70986009a02ac00103ba015c004801f00aa1a442a4405580020b4c4d082070d824e9413382ff2301014600081dd00ae144c21b915d065e597400b402b808600040ee805700e2144c21b82db0012017c02a828300e601d400f816f21c24124320915d0d221a3403f90892b924e9443c85b913b2099c028802b072a04aa03fc00122ba1904b558e1080eb05cc039d479000101c62a6800080bf017c56a406b8aaa000202fc00115b6193c540805f0b2a0884536905515be01ac7608ab880d72b6c21882ad152101962a9800080bf000402f806b157210c407f405f93e6017c0328ab880bf000429c89f30b162a4402f915d15bd017e561859300be015c16d88b7024a10b4953820b153a05b4536406b80022a442a28ac313e601ac09282db00be40d456f406b8002162c2c985450d464b4ca8487b3205a19dc6ce8d15107a06ec0b785f11b7a02a42ea40658c9e10c4055401f803e2392025c171008f0904000402380460004131804b008e2ae202fc6db0b0a037a023c0010086098c0258bc7008e0b045b9805f17e2415407b8c81047a1e24273809d1629017e0008263178e017c0e690551901017e3dd87af24e203da025c04b167a010c02582c1008e0ef402f869f00ca5ad45b78789037a2ba45a6809d244a406a032c04b14e9017e5b6804b808e012c02f8ab30086000416082d70b36076c2cc8355077a1ad42a985cf043e1e2c148905518f1017e025804700be010c160804b0c9e45640ba405f8086000416082d724e2166c0ed85530221012e000804305822a0c82a8bc1178618bc02f8af900ca193c025406597821b8c2bf871d02da2e8202fc62f0db2062202ec64f0025011e2c5804718c1012e02182c10db205d43be8a82808f010c000802304c60b045b38c6705fa2eea021d4e7000100c608b8000804f420400b4025834a584a00dc2a50546034c0198156802b0004008803100020044368868f004a005428886eb256e261480486c12d5607742c991ff190a1a442cb8307008635a426884d901520614226870f068a01cc00d802703064e8c73f931f176601d200dc00123fe321418381630036068a012c00100220a0c0ee85970b2647fc5c08233190a00ec021802508f602a40c28f691ed63a447b28e191ece148431a402580020044368868d004a0772021c0110cc900ee0008031822e1992015c001060e47fc1ef847b01523da47b58f631eca14842be4029a2ba0002013c001002a26140138d6918ca190433640278002) (q (ReplayFast.packedGroup 6 0x93c5e3401d800600b455c401b8c5e09dc32781df0027000c3ab8012801300b40044007800600b4003801d0096006c13b862f23ae017200ec01b0c5e040a00dc04b000e000c016805f00021acc351806b00361d5c26a807e80372a14016805f15121354021864f1ee1001e0258007005617643178277003608f426f84e309ca0a4413b862f0d760d542ec843309fa50446f986270f5a018c3c287bb108a0af40e6964b06f60d443078ae701ce1d2410182530976332a003c04b0002001c3178277047a183c00e84fd025d001e00085d90096007c218802109be020482280070bd613ec0ba4021835a005c057951f013d007e21886d90d760d542ec8329003e193c279401f8022000427084df006229848228007017204b403b401d841e2114307401780022154aaa401580020a441de940b1746223c33f8778801f000c2bf875700ca173a005c0bf077a2a2a004c003004628ca003c3bd25a61eb43d78fdf0f721f64a0593bf24a20fb41f78001097a0c5c10280ba800700441a08003003a418a001c01f000601c404480328007004433284d1002200740388015003e145406280f10a2600240c280cb190a1a34001800b09b2001c10e864b072204aa003c00300e200540b6801f0a2610dc00880c50d1a1a4428a90c70196001c09b82832d5601e46af8038801701c400a801f218e144c21b8515022a023c01c8011018a00240c2868d048a000a004c01f0022000c0ee80090016066c00b81ab03525974038847b087211f44d08b0e8017002c013801100e24c32005c0110006002c1d4802d001e03b2005c003002200b43c986910015007e008868f001701c4062400781c6035c39983a4800700b400180df0b26555c00180df012e01ca001c007012201c41c9801f003a56940668c8f1796325434f864f2a66000c04290ad031a160c005819a803f02ac003801100e2005427a80c50d1e146428980f1008202a42328fc51dee38dc79c831d01ca07dc40c80570e8a25a2003c0ab000e01c400a801f01e2146c28a846301a1007e0088071002a03143478513089a02a407e8fba800f001c00ec07100e5002e16d8029002202249864007ab4a05c4ad280cd0dba02ac27a958d000e01c400584e7003a007c0c78191032600842cd807b1e6e3f0444687af02820b9402495e72cc500865f280912a6632ec65f85831cbd007e7908f23241e166c29185250f8e40bc5f2401d802a56940c689cb00b21064092851b0a2a1144068400bab4a066c16d818d024a0162003cc850b32007c35a9047111a1ebc03682e4800b09dc82283bd000249c413b82d70f5a044ca4884bd0f7207ec18b80ba800300440018001000a18bc97b8bde8003000c0008005a5ee2a22000c0030caa195c2fd86ef00025974ace80d480030354347806b0bf6000400a851500e603c40448005000e3da47b28f291dbe3864072852905e1001e14180db02550016035801501aa1a3c28a8089000e10dc87780732aae03a42e181371b4e03c4134968902da376402a81e3190a03ba000c0d50d1a01ac2fd802100160014b448665000211ec0b4803f003a438c21d401d80c619942688667003a016c7fa80f903e60374017400b80d62214698800a804301ac1518037085e002e8b48773000211d2003c07101a60054ab540059e86182c7b240038096004400180050c02182c003800b0dc615fc026802109ba013c2168f0d10821edc96981252949013e26e806e809b15fc37185d906aa1a8c35986d90c9a217c27987ad102e10b496981250a0202dc126851b010214e429a400b800e00143058601000617641aa86a30d661b6400586f106e600c442f88170a6e0202005c00706aa1acc00587bb111a0de4040804d0a5a411a026c0070006002c44686b306aa1eec04085d90d461b6432688550f5a4b4c1b58125009a17bc42e404d8db221640a8859b0d06018405b401b85965162005c003000e1acc1aa86d90d46176442f87af25a60494010808109ce0182003c0050522019c00380030bb20d5435186550cae1acc36c83bd009e494407b80f50fb2217c29680f2800b001c00183550d46195432b86d900360ef481280690e9602643dd87bd0c5e1ebc3ed945907da17ac002800a8037000c2ec83550d461acc2fd86d900360204018864d10be20dc3dd884506f6184429487a5016e01c4b558f928063020427384df016e01c416d805101e200c47e6851f1df500c6297851d1dfd008605b84df0101006e001862f25ee027a003c00306aa1a8c36c945b0ca209e43d987ad205a20f43dc864d03ca240c26e842d0c02409442e857f09f201bc05b400380060b7c008866701da574434680d480070d5432a86570bf61bbc03a8291000e0ef416b95890e9602643dd87bd024a087c0fd87af0f8a1f6ca2c83ed04d209ac198833902a6000c01080ab0cd2199c018804d00363882010c323075219a4333830500620b3402680cf1c41000e19888fd057e1f443348753232600c48ad8b0300420a8c7108e1b0736000a003c0b105220d5435186b30bf61bbc36c80b301363e441518007012a036466e82510f761ebc3e2945904ea02d49de920f04d60b1416481fd0c8e1e3c2eb834d10bd001e855922b07520b5407f80e10d261a543468e7f000d02d604d83550dde5164134826b01fe02ac04a93bd01b2026c78480fb1dc6) (ReplayFast.packedGroup 4 0x24003888d28161bd46748bcd28164eb404e8bde80170024003804b002600ac54588df017e000416f940b208a22343d7961125a627b402481290172006427080168013000c003804b0012002c043802b005a1b6400089ed0b1204b49b480928017000c00480070096023400589f7025a23f404d802d16622c6412d8afc8017001c004802d00961a8c138800f0022002c5f54011866a09c401694db29221ecc528879b1bf1003e00180110012012c003808d014202b404084df035a029c216803b2a9d002e01a8a1880130024003802d2a3e32ea004c00700961a8c35980010012003c05f8a671516002ca70904505d20402007c01d0096006c00086b3000e1a8cb448afd27fa0cd45d4807d07560ed4007836b06a60e7401282c51fd5003e00083350d661b643d687af205a3f7c3ec86f307e2166410f800f1a3d007600380a10037002400086d9000e012c1aa8291127e026ca6d87b7080100260018001009602dc0098009002b0d541de80bc8027000c0038ab28013001c0018bc0800f000c00380b70012006c31780150106193c004800100961acc00d82770c5e011400988371fbe1bcc2cc80c88037000c00380b70012012c043864f0036519c05c858302ea2a0a00dc003016e00048228a828013000c0258007003a002400d802d186e))) (q (ReplayFast.packedGroup 3 0x137c0d688c70181001e000803d014900060048001000e547c05340098006003400582910d76012c00080b70012001c056812d04a200b406a869101150036000800701410006007800b0012001c02580110026000450c800d0381000600086b30762032411d85950b321bcc16b888d0f5e1f140d0816d1751004e0088053001e002400381df14a10046025800b000e0044000801517bd004600382ce801f000c0da8023009604b40058009000e00b40078beb0d760a44b0882510f5a036481c8cbb00ca027408d80c6801f000c0da8023009604b40048007001e1ebcb08837121be09a40da8ba9035e2f7a007c0010d66) (q (ReplayFast.packedGroup 1 0x4568804b0006001c0008004800f00040168047197d001665b800517c1000e0038003007a00040614003800602dc000804b2d6a135421880810146) (ReplayFast.packedGroup 0 0x3d008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36211 : (runProg 6 (evenMask 217) (s36211,get4 s36211 0) p36211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h48 h64 h76 h84 h90 h91 h100 h102 h107 h114 h117 h119 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z720 7),(R Z4939 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1646,(R Z5545 u114 114),Z1646,Z1646⟩,⟨Z2620,Z6761,Z2620,Z2620⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3876,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5087 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R Z6936 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4232 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,Z5227,Z1114,Z1114⟩,⟨Z2154,Z6110,Z2154,Z2154⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7290,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4556 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5390 u48 48) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2354 62),(R Z6494 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3505,(R Z7594 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z761,Z4977,Z761,Z761⟩,⟨(R u65 Z1698 65),(R Z5572 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u119 119),Z6809,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4063 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z966 u84 84),(R (R Z5118 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1947 38),(R Z5816 u107 107),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4290 u90 90) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R Z5285 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z6194 u28 28),Z2194,Z2194⟩,⟨Z3352,Z7366,Z3352,Z3352⟩⟩,⟨⟨Z631,(R Z4614 u107 107),Z631,Z631⟩,⟨(R Z1497 u125 125),(R Z5421 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2423 u48 48),(R Z6562 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3545,(R Z7739 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z800,Z5031,Z800,Z800⟩,⟨(R Z1788 u36 36),(R Z5623 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 (R u100 Z2709 100) 120),Z6879,(R u120 (R u100 Z2709 100) 120),(R u120 (R u100 Z2709 100) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4124 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z995 u28 28),(R (R Z5163 u84 84) u107 107),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2010 71),(R Z5852 u48 48),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),Z7077,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,(R (R Z4343 u48 48) u91 91),Z484,Z484⟩,⟨(R Z1207 u56 56),(R (R Z5319 u90 90) u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6310 u28 28),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3413,Z7497,Z3413,Z3413⟩⟩,⟨⟨Z667,(R Z4666 u48 48),Z667,Z667⟩,⟨Z1563,(R (R Z5467 u91 91) u114 114),Z1563,Z1563⟩,⟨Z2484,Z6622,Z2484,Z2484⟩,⟨Z3579,Z7788,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R (R Z5064 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1855 100),(R (R Z5755 u107 107) u114 114),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2851 u53 53),Z6898,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4167 u84 84) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R Z5192 u84 84),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6018,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3188 62),(R Z7217 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z577 76),Z4431,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1251 57),(R (R Z5345 u48 48) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2319,Z6382,Z2319,Z2319⟩,⟨Z3455,(R (R Z7530 u28 28) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z693,(R (R Z4906 u84 84) u91 91),Z693,Z693⟩,⟨(R Z1602 u91 91),(R (R Z5489 u48 48) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6702,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),(R (R Z4945 u48 48) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1656 u128 128),(R (R Z5553 u107 107) u114 114),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2629,Z6768,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5095 u48 48) u84 84) u91 91),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u117 Z1911 117),(R Z5791 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2952 121),Z6941,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4255 u90 90) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u118 118),(R Z5241 u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2162,(R Z6130 u28 28),Z2162,Z2162⟩,⟨Z3321,Z7298,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z597 76),(R Z4567 u114 114),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1469 u30 30),(R Z5396 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2367 62),Z6518,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3515,Z7602,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z783 u12 12) u48 48),Z4989,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u65 Z1704 65),Z5586,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u119 119),(R Z6817 u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4086 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z971,(R Z5122 u84 84),Z971,Z971⟩,⟨Z1977,(R Z5822 u48 48),Z1977,Z1977⟩,⟨Z3018,Z7054,Z3018,Z3018⟩⟩,⟨⟨Z450,(R Z4306 u90 90),Z450,Z450⟩,⟨(R u71 Z1163 71),(R Z5296 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨Z3359,Z7409,Z3359,Z3359⟩⟩,⟨⟨Z641,(R Z4623 u48 48),Z641,Z641⟩,⟨(R u126 Z1535 126),(R (R Z5425 u91 91) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2435,Z6574,Z2435,Z2435⟩,⟨Z3550,(R Z7750 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z808,(R Z5037 u48 48),Z808,Z808⟩,⟨(R u100 Z1797 100),Z5627,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z6886,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4131 u84 84) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1046 u53 53),(R Z5167 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2021 71),Z5868,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7085 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z509,(R Z4362 u91 91),Z509,Z509⟩,⟨Z1222,(R (R Z5326 u90 90) u91 91),Z1222,Z1222⟩,⟨(R u100 Z2282 100),Z6330,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3425,Z7503,Z3425,Z3425⟩⟩,⟨⟨(R Z678 u30 30),(R Z4671 u48 48),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1572,(R (R Z5473 u91 91) u107 107),Z1572,Z1572⟩,⟨Z2495,Z6638,Z2495,Z2495⟩,⟨Z3594,(R Z7796 u119 119),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R Z5068 u84 84),Z864,Z864⟩,⟨(R u100 Z1859 100),(R Z5761 u48 48),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),Z6917,(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4172 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1089,(R Z5198 u90 90),Z1089,Z1089⟩,⟨(R u57 Z2097 57),Z6046,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),(R Z7250 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4442 u48 48),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1296,(R Z5374 u90 90),Z1296,Z1296⟩,⟨Z2325,(R Z6398 u119 119),Z2325,Z2325⟩,⟨Z3470,Z7562,Z3470,Z3470⟩⟩,⟨⟨Z700,(R Z4913 u84 84),Z700,Z700⟩,⟨Z1606,(R (R Z5497 u91 91) u114 114),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6715,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),(R Z4951 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5559 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,Z6793,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z926,(R (R Z5101 u84 84) u91 91),Z926,Z926⟩,⟨(R u38 Z1928 38),(R (R Z5797 u48 48) u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2957 121),Z6957,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4275 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1132 7),Z5272,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,Z6150,Z2180,Z2180⟩,⟨Z3325,Z7303,Z3325,Z3325⟩⟩,⟨⟨Z615,Z4584,Z615,Z615⟩,⟨Z1475,(R (R Z5402 u48 48) u90 90),Z1475,Z1475⟩,⟨(R u126 Z2384 126),(R Z6534 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3522,Z7627,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z790 76),Z5019,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u38 Z1729 38),(R Z5611 u114 114),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2675,(R Z6839 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z308 7),(R Z4095 u48 48),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z977,(R (R Z5150 u48 48) u84 84),Z977,Z977⟩,⟨(R u7 Z1987 7),Z5830,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z7060,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4311 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1182,(R Z5302 u114 114),Z1182,Z1182⟩,⟨Z2207,(R Z6230 u119 119),Z2207,Z2207⟩,⟨Z3376,Z7418,Z3376,Z3376⟩⟩,⟨⟨Z649,Z4631,Z649,Z649⟩,⟨(R u126 Z1546 126),(R Z5435 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2448 u107 107),Z6590,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3566,(R Z7759 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z5046 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1847 100),(R Z5636 u48 48),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u62 Z2790 62),Z6890,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4151 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1054,(R (R Z5173 u48 48) u84 84),Z1054,Z1054⟩,⟨(R u120 (R u100 Z2062 100) 120),Z5970,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R Z3118 u128 128),Z7090,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z518 u12 12),Z4383,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1229 u84 84),(R (R Z5333 u48 48) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6351,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3441,Z7518,Z3441,Z3441⟩⟩,⟨⟨Z684,(R Z4688 u114 114),Z684,Z684⟩,⟨Z1582,(R (R Z5479 u91 91) u107 107),Z1582,Z1582⟩,⟨(R Z2504 u128 128),Z6666,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3610,Z7843,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z875,(R (R Z5074 u84 84) u90 90),Z875,Z875⟩,⟨(R u100 Z1863 100),(R (R Z5768 u48 48) u114 114),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2939 57),Z6923,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4191 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1101 u30 30),(R (R Z5202 u90 90) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),Z6066,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z7258,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z585 76),(R Z4446 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5380 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z6414,Z2336,Z2336⟩,⟨Z3477,Z7584,Z3477,Z3477⟩⟩,⟨⟨Z704,(R Z4919 u84 84),Z704,Z704⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5511,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2581,Z6729,Z2581,Z2581⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),(R (R Z4960 u91 91) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R (R Z5566 u48 48) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2648,Z6804,Z2648,Z2648⟩⟩,⟨⟨Z268,Z4055,Z268,Z268⟩,⟨Z940,(R (R Z5109 u84 84) u114 114),Z940,Z940⟩,⟨(R u38 Z1939 38),(R (R Z5805 u107 107) u114 114),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6976,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4285 u48 48) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R (R Z5279 u107 107) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R Z6166 u119 119),Z2187,Z2187⟩,⟨Z3337,(R Z7322 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z623,(R (R Z4596 u48 48) u107 107),Z623,Z623⟩,⟨Z1485,(R Z5410 u90 90),Z1485,Z1485⟩,⟨Z2401,(R Z6550 u28 28),Z2401,Z2401⟩,⟨Z3530,Z7715,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z796 76),(R Z5024 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1753 100),(R Z5617 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2692 u36 36) u56 56),Z6866,(R (R Z2692 u36 36) u56 56),(R (R Z2692 u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4115,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z986,(R Z5156 u84 84),Z986,Z986⟩,⟨(R u7 Z1995 7),(R (R Z5841 u48 48) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z7069,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R (R Z4334 u91 91) u107 107),Z473,Z473⟩,⟨Z1199,(R (R Z5313 u90 90) u91 91),Z1199,Z1199⟩,⟨Z2242,Z6262,Z2242,Z2242⟩,⟨Z3386,Z7459,Z3386,Z3386⟩⟩,⟨⟨Z654,(R (R Z4650 u48 48) u114 114),Z654,Z654⟩,⟨Z1557,(R Z5441 u91 91),Z1557,Z1557⟩,⟨(R Z2452 u107 107),Z6610,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3572,Z7779,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R (R Z5058 u84 84) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1851 100),(R Z5642 u114 114),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6894,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4161 u48 48) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u117 Z1064 117),(R (R Z5181 u84 84) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z5998,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7126,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4400 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1244 57),(R Z5339 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2296,Z6366,Z2296,Z2296⟩,⟨Z3449,(R Z7524 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z689,Z4707,Z689,Z689⟩,⟨Z1594,(R Z5483 u91 91),Z1594,Z1594⟩,⟨(R u57 Z2509 57),(R Z6686 u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3868,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z882,(R (R (R Z5081 u48 48) u84 84) u90 90),Z882,Z882⟩,⟨(R u100 Z1867 100),(R Z5774 u114 114),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2943 57),Z6927,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4223,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R Z5212 u91 91),Z1105,Z1105⟩,⟨Z2141,Z6082,Z2141,Z2141⟩,⟨Z3256,Z7275,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z589 76),Z4451,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z5384 u90 90) u107 107) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u125 125),Z6430,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),Z4935,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R Z5515 u114 114),Z1638,Z1638⟩,⟨Z2586,Z6735,Z2586,Z2586⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),(R Z4942 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5549,Z1649,Z1649⟩,⟨Z2623,Z6764,Z2623,Z2623⟩⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5092 u84 84) u91 91),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1873 38),Z5788,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z2948 57),Z6937,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4235,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1116,(R Z5229 u114 114),Z1116,Z1116⟩,⟨Z2157,Z6114,Z2157,Z2157⟩,⟨Z3317,Z7293,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z594 76),Z4559,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1447,(R (R Z5391 u90 90) u114 114),Z1447,Z1447⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6498,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3506,(R Z7595 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,Z4978,Z772,Z772⟩,⟨(R u65 Z1700 65),(R Z5575 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u119 119),Z6811,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R Z296 u102 102),Z4067,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5119 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u38 Z1948 38),(R (R Z5817 u48 48) u114 114),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4291 u90 90) u114 114),Z436,Z436⟩,⟨(R u7 Z1149 7),(R Z5286 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2195,(R Z6195 u28 28),Z2195,Z2195⟩,⟨Z3353,Z7367,Z3353,Z3353⟩⟩,⟨⟨Z632,(R Z4615 u107 107),Z632,Z632⟩,⟨(R Z1498 u125 125),(R (R Z5422 u91 91) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2425 u48 48),(R Z6563 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3546,(R Z7742 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z801 76),Z5034,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1789 u36 36),(R Z5624 u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u117 Z2764 117),(R Z6883 u119 119),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4125 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z996 u28 28),(R (R Z5164 u84 84) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2012 71),(R Z5855 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3055 121),Z7078,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4346 u91 91) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1210,(R (R (R Z5320 u48 48) u90 90) u91 91),Z1210,Z1210⟩,⟨(R u100 Z2279 100),Z6314,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3415,Z7499,Z3415,Z3415⟩⟩,⟨⟨(R Z673 u30 30),(R Z4667 u48 48),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1564,(R Z5468 u91 91),Z1564,Z1564⟩,⟨Z2485,(R Z6626 u119 119),Z2485,Z2485⟩,⟨Z3589,Z7791,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R Z5065 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1856 100),(R Z5756 u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u120 Z2923 120),Z6899,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4168 u84 84) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,(R (R Z5193 u90 90) u91 91),Z1079,Z1079⟩,⟨(R u57 Z2091 57),Z6022,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3191 62),Z7218,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4434 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1254 57),(R (R Z5346 u90 90) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2320,Z6386,Z2320,Z2320⟩,⟨Z3456,Z7537,Z3456,Z3456⟩⟩,⟨⟨Z695,(R Z4908 u84 84),Z695,Z695⟩,⟨Z1603,(R (R Z5492 u48 48) u91 91),Z1603,Z1603⟩,⟨(R u121 Z2547 121),(R Z6706 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z736 71),(R (R Z4946 u90 90) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1658 u128 128),(R Z5554 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2632,Z6780,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5096 u84 84) u91 91) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1914 117),(R Z5794 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2953 121),Z6942,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4259 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u118 118),Z5245,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2164,Z6134,Z2164,Z2164⟩,⟨Z3322,Z7299,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z598 76),Z4571,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1470 u30 30),(R (R (R Z5397 u48 48) u90 90) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6522,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3517,Z7603,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z785 76),Z4990,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1706,(R Z5608 u107 107),Z1706,Z1706⟩,⟨Z2666,(R Z6829 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),(R Z4087 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z973,(R Z5125 u84 84),Z973,Z973⟩,⟨(R u7 Z1981 7),(R Z5823 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z7055,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z458,(R Z4307 u90 90),Z458,Z458⟩,⟨(R u71 Z1167 71),(R Z5297 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z6214,Z2200,Z2200⟩,⟨Z3372,Z7412,Z3372,Z3372⟩⟩,⟨⟨Z644,(R Z4624 u48 48),Z644,Z644⟩,⟨(R u126 Z1536 126),(R Z5429 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2437,Z6578,Z2437,Z2437⟩,⟨Z3551,(R Z7751 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,(R Z5040 u48 48),Z811,Z811⟩,⟨(R Z1817 u107 107),Z5630,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6887,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4135 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1049 u53 53),(R Z5170 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2030,(R Z5915 u28 28),Z2030,Z2030⟩,⟨(R (R Z3094 u28 28) u64 64),Z7087,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z512,(R Z4366 u91 91),Z512,Z512⟩,⟨(R u120 Z1223 120),(R Z5327 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6334,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3427,Z7510,Z3427,Z3427⟩⟩,⟨⟨Z679,(R Z4675 u114 114),Z679,Z679⟩,⟨Z1574,(R (R (R Z5474 u48 48) u91 91) u107 107),Z1574,Z1574⟩,⟨Z2498,Z6642,Z2498,Z2498⟩,⟨Z3595,Z7824,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z866,(R Z5071 u84 84),Z866,Z866⟩,⟨(R u100 Z1860 100),(R Z5762 u114 114),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u120 (R Z2929 u119 119) 120) u128 128),Z6918,(R (R u120 (R Z2929 u119 119) 120) u128 128),(R (R u120 (R Z2929 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4183 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1097 u30 30),(R (R Z5199 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2115 121),Z6047,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),(R Z7252 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4443 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5375 u48 48) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2330,(R Z6409 u28 28),Z2330,Z2330⟩,⟨Z3471,Z7564,Z3471,Z3471⟩⟩,⟨⟨Z701,(R (R Z4914 u48 48) u84 84),Z701,Z701⟩,⟨Z1614,(R (R Z5498 u91 91) u114 114),Z1614,Z1614⟩,⟨Z2573,Z6716,Z2573,Z2573⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R Z4956 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),(R Z5560 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2642,Z6795,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z932,(R Z5105 u84 84),Z932,Z932⟩,⟨(R u38 Z1931 38),(R (R Z5800 u48 48) u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2961 121),Z6960,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4278 u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,Z6154,Z2183,Z2183⟩,⟨Z3326,Z7307,Z3326,Z3326⟩⟩,⟨⟨Z618,Z4587,Z618,Z618⟩,⟨Z1476,(R (R Z5403 u90 90) u114 114),Z1476,Z1476⟩,⟨(R u126 Z2386 126),(R Z6538 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,Z7628,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z791 76),Z5020,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1732,Z5612,Z1732,Z1732⟩,⟨Z2681,(R Z6841 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z309 7),(R Z4097 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z980,(R (R Z5151 u84 84) u114 114),Z980,Z980⟩,⟨(R u7 Z1990 7),Z5831,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z7063,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4315 u91 91),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1187,Z5305,Z1187,Z1187⟩,⟨Z2209,Z6238,Z2209,Z2209⟩,⟨Z3382,Z7421,Z3382,Z3382⟩⟩,⟨⟨Z651,Z4643,Z651,Z651⟩,⟨(R Z1547 u90 90),(R (R Z5436 u48 48) u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2449 u107 107),Z6594,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3568,(R Z7763 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3822,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z833,Z5049,Z833,Z833⟩,⟨(R u100 Z1848 100),(R Z5637 u48 48),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6891 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4153 u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u117 Z1056 117),(R (R Z5176 u48 48) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u120 Z2064 120),Z5974,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3119 u128 128),Z7096,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z519,Z4391,Z519,Z519⟩,⟨Z1235,(R (R Z5334 u90 90) u114 114),Z1235,Z1235⟩,⟨(R u76 Z2287 76),Z6354,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3443,Z7520,Z3443,Z3443⟩⟩,⟨⟨Z685,(R Z4691 u114 114),Z685,Z685⟩,⟨Z1583,(R (R Z5480 u91 91) u107 107),Z1583,Z1583⟩,⟨(R Z2505 u128 128),(R Z6670 u119 119),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3611,Z7849,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨Z877,(R (R Z5075 u84 84) u90 90),Z877,Z877⟩,⟨(R u100 Z1864 100),(R Z5769 u48 48),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2940 57),Z6924,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4195 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1102 u30 30),(R Z5203 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),Z6070,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),Z7261,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4447 u114 114),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1358,(R Z5381 u90 90),Z1358,Z1358⟩,⟨Z2339,Z6418,Z2339,Z2339⟩,⟨Z3489,Z7586,Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z4920 u84 84),Z705,Z705⟩,⟨Z1634,(R Z5512 u107 107),Z1634,Z1634⟩,⟨Z2582,Z6732,Z2582,Z2582⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R Z4964 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5567 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6806,Z2649,Z2649⟩⟩,⟨⟨Z287,(R Z4058 u90 90),Z287,Z287⟩,⟨Z942,(R Z5113 u84 84),Z942,Z942⟩,⟨(R u38 Z1940 38),(R (R Z5806 u107 107) u114 114),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2965,Z6980,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4286 u48 48) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R Z5280 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,Z6178,Z2188,Z2188⟩,⟨Z3339,Z7336,Z3339,Z3339⟩⟩,⟨⟨Z625,(R (R Z4599 u107 107) u114 114),Z625,Z625⟩,⟨Z1487,(R Z5411 u90 90),Z1487,Z1487⟩,⟨Z2413,(R Z6554 u28 28),Z2413,Z2413⟩,⟨Z3531,Z7727,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z797 76),(R Z5027 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5618 u48 48) u107 107),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u120 Z2697 120),Z6867,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4116,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z989,(R (R (R Z5158 u48 48) u84 84) u107 107),Z989,Z989⟩,⟨(R u7 Z1996 7),(R (R Z5842 u48 48) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z7072 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4338 u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1203,(R (R Z5314 u90 90) u91 91),Z1203,Z1203⟩,⟨Z2245,Z6274,Z2245,Z2245⟩,⟨Z3388,Z7490,Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z4651 u48 48) u114 114),Z657,Z657⟩,⟨Z1559,(R (R Z5464 u91 91) u107 107),Z1559,Z1559⟩,⟨(R Z2453 u107 107),Z6614,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3574,Z7780,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R Z5059 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1852 100),Z5645,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6895,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z334,(R (R Z4162 u48 48) u84 84),Z334,Z334⟩,⟨(R u117 Z1067 117),(R (R Z5182 u84 84) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2076 120),Z6002,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7158,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4403,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1245 57),(R Z5342 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z6370,Z2310,Z2310⟩,⟨Z3451,(R Z7526 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z690,Z4731,Z690,Z690⟩,⟨Z1595,(R Z5486 u91 91),Z1595,Z1595⟩,⟨(R u57 Z2516 57),Z6690,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3873,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z883,(R (R (R Z5082 u84 84) u90 90) u114 114),Z883,Z883⟩,⟨(R u100 Z1868 100),(R Z5777 u114 114),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2944 57),Z6928,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4227 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1107,(R (R Z5215 u48 48) u91 91),Z1107,Z1107⟩,⟨Z2143,Z6086,Z2143,Z2143⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7276,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z590 76),Z4463,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1365 u28 28),(R (R Z5385 u90 90) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),Z6434,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3500,(R Z7591 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),Z4936,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,Z5519,Z1640,Z1640⟩,⟨Z2613,Z6737,Z2613,Z2613⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R (R Z4943 u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1654 u128 128),Z5550,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2625,Z6765,Z2625,Z2625⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5093 u84 84) u91 91) u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1897 u53 53),(R (R Z5789 u48 48) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2949 121),Z6938,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z386,Z4247,Z386,Z386⟩,⟨(R Z1124 u118 118),Z5233,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2159,Z6118,Z2159,Z2159⟩,⟨Z3318,Z7294,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z595 76),(R Z4562 u48 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1459,(R Z5392 u90 90),Z1459,Z1459⟩,⟨(R u62 Z2358 62),Z6502,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3509,(R (R Z7596 u28 28) u119 119),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z779 u12 12),(R Z4985 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5576 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u119 119),Z6814,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R Z297 u102 102),Z4071,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5120 u48 48) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u38 Z1949 38),(R Z5818 u48 48),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7020,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4292 u90 90) u114 114),Z440,Z440⟩,⟨(R u71 Z1158 71),Z5290,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z6198,Z2196,Z2196⟩,⟨Z3355,Z7368,Z3355,Z3355⟩⟩,⟨⟨Z635,(R Z4618 u107 107),Z635,Z635⟩,⟨(R Z1499 u125 125),(R Z5423 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2429,(R (R Z6566 u28 28) u119 119),Z2429,Z2429⟩,⟨Z3547,(R Z7743 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u76 Z802 76),Z5035,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1790 u36 36),(R Z5625 u48 48),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z6884,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4127 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,(R (R Z5165 u48 48) u84 84),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z5856 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z7082,Z3071,Z3071⟩⟩,⟨⟨Z493,(R (R Z4347 u91 91) u114 114),Z493,Z493⟩,⟨(R u120 Z1212 120),(R (R (R Z5321 u90 90) u91 91) u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2280,Z6318,Z2280,Z2280⟩,⟨Z3422,(R Z7500 u119 119),Z3422,Z3422⟩⟩,⟨⟨(R Z676 u30 30),(R Z4668 u48 48),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1566,(R Z5471 u91 91),Z1566,Z1566⟩,⟨Z2487,Z6630,Z2487,Z2487⟩,⟨Z3591,Z7792,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5066 u48 48) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1857 100),(R Z5759 u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R Z6900 u119 119),(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4170 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R Z5194 u90 90),Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z6030,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7224,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4436 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1279 121),(R Z5350 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,Z6390,Z2321,Z2321⟩,⟨Z3458,Z7550,Z3458,Z3458⟩⟩,⟨⟨Z696,(R Z4911 u84 84),Z696,Z696⟩,⟨(R Z1604 u91 91),(R (R Z5493 u48 48) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2548 121),(R Z6710 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),(R Z4947 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5557 u107 107),Z1659,Z1659⟩,⟨Z2634,Z6782,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z919,(R (R Z5097 u84 84) u91 91),Z919,Z919⟩,⟨(R Z1919 u102 102),(R Z5795 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2955 121),Z6946,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4262 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1128 u118 118),(R Z5270 u48 48),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2171,Z6138,Z2171,Z2171⟩,⟨Z3323,Z7300,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨(R Z1471 u30 30),(R (R Z5398 u48 48) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2377 126),Z6526,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,(R Z7604 u119 119),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z787,(R Z5014 u48 48),Z787,Z787⟩,⟨Z1712,Z5609,Z1712,Z1712⟩,⟨Z2668,Z6835,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),Z4089,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z974,(R (R Z5148 u84 84) u107 107),Z974,Z974⟩,⟨(R u7 Z1984 7),(R Z5826 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z7058 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R Z4308 u90 90),Z459,Z459⟩,⟨(R u71 Z1169 71),(R Z5298 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,Z6218,Z2202,Z2202⟩,⟨Z3373,(R Z7413 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z646,(R Z4627 u114 114),Z646,Z646⟩,⟨(R u126 Z1541 126),(R Z5433 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2441,Z6582,Z2441,Z2441⟩,⟨Z3563,(R (R Z7753 u28 28) u119 119),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R Z5042 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1845 100),(R (R Z5632 u48 48) u114 114),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6888,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4138 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1051,(R Z5171 u84 84),Z1051,Z1051⟩,⟨(R (R (R Z2055 u36 36) u48 48) u56 56),Z5958,(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R (R Z2055 u36 36) u48 48) u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7088,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4367 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u120 Z1224 120),(R Z5330 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2284 76),Z6342,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3428,(R Z7512 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z680,(R Z4676 u114 114),Z680,Z680⟩,⟨Z1579,(R (R (R Z5475 u91 91) u107 107) u114 114),Z1579,Z1579⟩,⟨(R Z2501 u128 128),(R Z6650 u119 119),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3596,Z7828,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z871,(R Z5072 u84 84),Z871,Z871⟩,⟨(R u100 Z1861 100),Z5766,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z6919,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4184 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1098 u30 30),(R Z5200 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),Z6054,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7253 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4444 u48 48),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5376 u90 90) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,(R Z6410 u28 28),Z2332,Z2332⟩,⟨Z3472,(R Z7568 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z702,(R (R Z4915 u84 84) u114 114),Z702,Z702⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5501 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6718,Z2576,Z2576⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R Z4958 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5561,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,(R Z6796 u28 28),Z2643,Z2643⟩⟩,⟨⟨Z247,Z3955,Z247,Z247⟩,⟨Z935,(R (R Z5106 u84 84) u107 107),Z935,Z935⟩,⟨(R u38 Z1936 38),(R (R Z5801 u48 48) u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4282 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),Z5276,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,Z6155,Z2185,Z2185⟩,⟨Z3328,Z7309,Z3328,Z3328⟩⟩,⟨⟨Z620,(R (R Z4594 u48 48) u107 107),Z620,Z620⟩,⟨Z1481,(R (R Z5406 u90 90) u114 114),Z1481,Z1481⟩,⟨(R u126 Z2390 126),(R Z6542 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3527,Z7641,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z794,(R (R Z5022 u48 48) u107 107),Z794,Z794⟩,⟨(R Z1736 u36 36),Z5615,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2689 u36 36) u56 56),(R Z6846 u28 28),(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4099 u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z982,(R Z5152 u84 84),Z982,Z982⟩,⟨(R u7 Z1992 7),Z5837,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z7064,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4319 u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1193,Z5306,Z1193,Z1193⟩,⟨Z2210,(R Z6254 u28 28),Z2210,Z2210⟩,⟨Z3384,Z7442,Z3384,Z3384⟩⟩,⟨⟨Z652,Z4647,Z652,Z652⟩,⟨Z1553,(R (R Z5437 u91 91) u114 114),Z1553,Z1553⟩,⟨(R Z2450 u107 107),Z6602,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3569,(R Z7764 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),Z5056,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1849 100),(R Z5638 u114 114),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2842,Z6892,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4154 u84 84) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u117 Z1058 117),(R (R Z5177 u48 48) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z5990 u28 28),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R Z3120 u128 128),(R Z7097 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z520 76),Z4392,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u57 Z1239 57),(R Z5335 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6362 u28 28),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3445,(R Z7522 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z686,Z4703,Z686,Z686⟩,⟨Z1588,(R (R Z5481 u48 48) u91 91),Z1588,Z1588⟩,⟨(R Z2506 u128 128),Z6674,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3864,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z878,(R (R Z5078 u84 84) u90 90),Z878,Z878⟩,⟨(R u100 Z1865 100),(R Z5772 u48 48),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2941 57),Z6925,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4203,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,(R Z5206 u90 90),Z1103,Z1103⟩,⟨Z2136,Z6074,Z2136,Z2136⟩,⟨(R Z3233 u64 64),Z7262,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4448 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1362 u28 28),(R (R Z5382 u90 90) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2342 u125 125),Z6422,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3491,(R Z7588 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),(R Z4921 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1635,Z5513,Z1635,Z1635⟩,⟨Z2584,Z6733,Z2584,Z2584⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z754,(R Z4965 u91 91),Z754,Z754⟩,⟨(R u65 Z1692 65),(R Z5570 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z6807,Z2655,Z2655⟩⟩,⟨⟨Z290,(R Z4059 u90 90),Z290,Z290⟩,⟨Z943,(R Z5114 u84 84),Z943,Z943⟩,⟨(R u38 Z1943 38),(R Z5809 u107 107),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6990,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4287 u48 48) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R Z5283 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2191,Z6182,Z2191,Z2191⟩,⟨Z3341,Z7337,Z3341,Z3341⟩⟩,⟨⟨Z628,(R Z4602 u107 107),Z628,Z628⟩,⟨(R Z1495 u125 125),(R Z5417 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2417,(R Z6555 u28 28),Z2417,Z2417⟩,⟨Z3533,(R Z7734 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z798,(R Z5029 u48 48),Z798,Z798⟩,⟨Z1765,(R (R Z5619 u107 107) u114 114),Z1765,Z1765⟩,⟨(R u120 (R u100 Z2698 100) 120),(R Z6868 u119 119),(R u120 (R u100 Z2698 100) 120),(R u120 (R u100 Z2698 100) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4119,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z992 u28 28),(R (R (R Z5159 u84 84) u107 107) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1997 7),(R Z5845 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z7073,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4339 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1205 u56 56),(R (R Z5317 u90 90) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6286,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3390,(R Z7491 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z663,(R Z4654 u48 48),Z663,Z663⟩,⟨Z1560,(R Z5465 u91 91),Z1560,Z1560⟩,⟨Z2481,Z6615,Z2481,Z2481⟩,⟨Z3575,(R Z7781 u119 119),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R Z5060 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1853 100),Z5652,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6896,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4163 u48 48) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1070,(R Z5185 u84 84),Z1070,Z1070⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7205 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4415,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1248 57),(R (R Z5343 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2316,Z6374,Z2316,Z2316⟩,⟨Z3452,(R Z7528 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z691,(R Z4904 u84 84),Z691,Z691⟩,⟨(R Z1600 u91 91),(R Z5487 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2521 57),Z6694,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3874,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z884,(R (R Z5083 u84 84) u90 90),Z884,Z884⟩,⟨(R u100 Z1869 100),(R Z5778 u114 114),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2945 57),Z6932,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4229 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1108,(R (R Z5216 u91 91) u114 114),Z1108,Z1108⟩,⟨Z2145,Z6094,Z2145,Z2145⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7287,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4554 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1366 u28 28),(R (R Z5388 u90 90) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2347 u125 125),Z6438,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,(R Z7592 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4937 u90 90) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1643,Z5543,Z1643,Z1643⟩,⟨Z2616,Z6746,Z2616,Z2616⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R Z4944 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1655 u128 128),(R (R Z5552 u48 48) u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2626,Z6766,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5094 u84 84) u91 91),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1909 117),(R (R Z5790 u107 107) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2951 121),Z6939,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,(R (R Z4254 u90 90) u91 91),Z387,Z387⟩,⟨(R Z1125 u118 118),(R Z5240 u48 48),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2161,Z6122,Z2161,Z2161⟩,⟨Z3319,(R Z7297 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z596 76),(R Z4564 u48 48),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1461,(R Z5395 u90 90),Z1461,Z1461⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6506,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3512,Z7598,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z780 u12 12) u48 48),Z4986,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1703 65),Z5579,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u119 119),Z6816,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R Z298 u102 102),Z4083,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z969 u91 91),(R (R Z5121 u84 84) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u38 Z1950 38),(R Z5821 u48 48),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7036 u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z446,(R Z4295 u90 90),Z446,Z446⟩,⟨(R u71 Z1161 71),(R (R Z5292 u48 48) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2197,Z6202,Z2197,Z2197⟩,⟨Z3357,(R Z7401 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z637,(R Z4619 u107 107),Z637,Z637⟩,⟨(R u126 Z1530 126),(R (R Z5424 u48 48) u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2430,Z6570,Z2430,Z2430⟩,⟨Z3548,(R Z7749 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z803 76),(R (R Z5036 u48 48) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1791,(R Z5626 u114 114),Z1791,Z1791⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z6885,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4130 u84 84) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1044,(R (R Z5166 u84 84) u114 114),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z5862 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3092 u64 64),Z7084,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z506,(R Z4351 u91 91),Z506,Z506⟩,⟨(R u120 Z1217 120),(R (R Z5325 u90 90) u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2281 76),Z6322,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3424,Z7501,Z3424,Z3424⟩⟩,⟨⟨(R Z677 u30 30),(R Z4670 u48 48),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1569,(R Z5472 u91 91),Z1569,Z1569⟩,⟨Z2489,Z6634,Z2489,Z2489⟩,⟨Z3593,Z7794,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R (R Z5067 u84 84) u114 114),Z859,Z859⟩,⟨(R u100 Z1858 100),(R Z5760 u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),Z6901,(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4171 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,(R Z5195 u90 90),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R Z7248 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4439,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1280 121),(R (R Z5373 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,Z6394,Z2323,Z2323⟩,⟨Z3469,Z7555,Z3469,Z3469⟩⟩,⟨⟨Z699,(R (R Z4912 u84 84) u107 107),Z699,Z699⟩,⟨(R Z1605 u91 91),(R (R Z5494 u91 91) u114 114),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6713,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R Z4950 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z5558 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6791,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z924,(R (R Z5100 u84 84) u91 91),Z924,Z924⟩,⟨(R u38 Z1925 38),(R (R (R Z5796 u48 48) u107 107) u114 114),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2956 121),(R Z6949 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4263 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,(R Z5271 u114 114),Z1129,Z1129⟩,⟨Z2177,Z6146,Z2177,Z2177⟩,⟨Z3324,Z7302,Z3324,Z3324⟩⟩,⟨⟨Z609,Z4583,Z609,Z609⟩,⟨(R Z1472 u30 30),(R (R Z5401 u48 48) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2380 126),(R Z6530 u119 119),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,Z7615,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z788,(R Z5015 u114 114),Z788,Z788⟩,⟨(R u38 Z1718 38),(R Z5610 u48 48),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2670,Z6837,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z306 7),Z4091,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z976,(R Z5149 u84 84),Z976,Z976⟩,⟨(R u7 Z1986 7),(R Z5827 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z7059,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4310 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1172 71),(R Z5301 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,Z6226,Z2204,Z2204⟩,⟨Z3375,Z7414,Z3375,Z3375⟩⟩,⟨⟨Z647,(R Z4628 u114 114),Z647,Z647⟩,⟨(R u126 Z1542 126),(R (R Z5434 u91 91) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2443,Z6586,Z2443,Z2443⟩,⟨Z3564,(R Z7754 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),(R Z5045 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1846 100),(R Z5633 u48 48),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6889,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4139 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u117 Z1053 117),(R (R (R Z5172 u48 48) u84 84) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z2061 100),Z5962,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3117,Z7089,Z3117,Z3117⟩⟩,⟨⟨(R Z515 u12 12),Z4371,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u120 Z1228 120),(R Z5332 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u100 Z2285 100),Z6350,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3430,Z7513,Z3430,Z3430⟩⟩,⟨⟨Z683,(R Z4687 u114 114),Z683,Z683⟩,⟨Z1581,(R (R Z5476 u91 91) u107 107),Z1581,Z1581⟩,⟨(R Z2503 u128 128),Z6654,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3609,Z7830,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,(R (R (R Z5073 u84 84) u90 90) u91 91),Z873,Z873⟩,⟨(R u100 Z1862 100),Z5767,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2938 57),(R Z6922 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4187 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1100 u30 30),(R (R Z5201 u48 48) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2119 121),(R Z6062 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,(R Z7254 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z584 76),(R Z4445 u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1312 u28 28),(R Z5377 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,(R Z6411 u28 28),Z2334,Z2334⟩,⟨Z3475,(R Z7578 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z703,(R Z4916 u84 84),Z703,Z703⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5508 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2579,Z6720,Z2579,Z2579⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),(R (R Z4959 u48 48) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),Z5564,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2647,Z6802,Z2647,Z2647⟩⟩,⟨⟨(R u38 Z267 38),(R Z4051 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z938,(R (R Z5108 u48 48) u84 84),Z938,Z938⟩,⟨(R u38 Z1937 38),(R (R Z5802 u107 107) u114 114),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2963 121),Z6969,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4283 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R (R Z5278 u48 48) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,Z6158,Z2186,Z2186⟩,⟨Z3333,Z7320,Z3333,Z3333⟩⟩,⟨⟨Z621,(R (R Z4595 u48 48) u107 107),Z621,Z621⟩,⟨Z1484,(R (R Z5407 u90 90) u114 114),Z1484,Z1484⟩,⟨(R u126 Z2393 126),(R Z6546 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,(R Z7695 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z795 76),(R (R Z5023 u107 107) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1740 100),Z5616,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2691 u36 36) u56 56),Z6854,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4103,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z983,(R Z5155 u84 84),Z983,Z983⟩,⟨(R u7 Z1993 7),(R (R Z5838 u48 48) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z7068,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4331 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1196,Z5312,Z1196,Z1196⟩,⟨Z2215,Z6258,Z2215,Z2215⟩,⟨Z3385,Z7458,Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4649 u48 48) u114 114),Z653,Z653⟩,⟨Z1554,(R Z5438 u91 91),Z1554,Z1554⟩,⟨Z2451,Z6606,Z2451,Z2451⟩,⟨Z3570,Z7778,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R (R Z5057 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1850 100),(R Z5641 u114 114),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2843,Z6893,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z332 71),(R Z4159 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1060,(R (R Z5178 u84 84) u114 114),Z1060,Z1060⟩,⟨(R u100 Z2074 100),Z5994,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3123 u128 128),Z7105,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4399 u114 114),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u57 Z1242 57),(R Z5338 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z6363 u28 28),Z2295,Z2295⟩,⟨Z3446,(R Z7523 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z687,Z4704,Z687,Z687⟩,⟨Z1589,(R (R Z5482 u91 91) u114 114),Z1589,Z1589⟩,⟨Z2507,Z6678,Z2507,Z2507⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3866,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z879,(R (R Z5080 u84 84) u90 90),Z879,Z879⟩,⟨(R u100 Z1866 100),(R Z5773 u48 48),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2942 57),Z6926,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4215,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1104,(R Z5207 u90 90),Z1104,Z1104⟩,⟨Z2140,Z6075,Z2140,Z2140⟩,⟨(R Z3234 u64 64),Z7263,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4450,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1363 u28 28),(R (R (R Z5383 u48 48) u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u125 125),Z6426,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3495,(R Z7589 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z710 7),(R Z4931 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R Z5514 u48 48),Z1637,Z1637⟩,⟨Z2585,Z6734,Z2585,Z2585⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,(R Z4973 u114 114),Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5571 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,(R Z6808 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z294,(R Z4062 u91 91),Z294,Z294⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5117 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u38 Z1945 38),(R Z5810 u107 107),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6993 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4288 u48 48) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z5284 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2193,Z6190,Z2193,Z2193⟩,⟨Z3351,(R Z7342 u119 119),Z3351,Z3351⟩⟩,⟨⟨Z629,(R Z4603 u107 107),Z629,Z629⟩,⟨(R Z1496 u125 125),(R Z5418 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2418,(R Z6558 u28 28),Z2418,Z2418⟩,⟨Z3534,(R Z7737 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z799,(R Z5030 u114 114),Z799,Z799⟩,⟨(R Z1787 u36 36),(R Z5620 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2700 100),Z6878,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4123 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z994 u28 28),(R (R Z5160 u84 84) u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2007 71),(R Z5846 u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3045 121),Z7074,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4342 u48 48) u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1206 u56 56),(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6294,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3412,Z7494,Z3412,Z3412⟩⟩,⟨⟨Z665,(R Z4655 u48 48),Z665,Z665⟩,⟨Z1562,(R (R Z5466 u48 48) u91 91),Z1562,Z1562⟩,⟨Z2482,Z6618,Z2482,Z2482⟩,⟨Z3577,Z7785,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),(R Z5063 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1854 100),(R (R Z5754 u48 48) u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2850 u56 56),Z6897,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4165 u84 84) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R Z5186 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6014,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3181 62),Z7213,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4419,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1250 57),(R Z5344 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2318,Z6378,Z2318,Z2318⟩,⟨Z3454,(R Z7529 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z692,(R (R Z4905 u84 84) u90 90),Z692,Z692⟩,⟨(R Z1601 u91 91),(R (R (R Z5488 u48 48) u91 91) u114 114),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u57 Z2522 57),(R Z6698 u119 119),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3875,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z887,(R (R Z5086 u84 84) u90 90),Z887,Z887⟩,⟨(R u100 Z1870 100),Z5781,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2946 57),Z6933,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4231 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1113,(R Z5221 u91 91),Z1113,Z1113⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨(R (R Z3260 u125 125) u128 128),Z7288,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4555 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1439 76),(R (R Z5389 u90 90) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2348,(R Z6446 u119 119),Z2348,Z2348⟩,⟨Z3503,(R Z7593 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z4938 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1644,(R Z5544 u48 48),Z1644,Z1644⟩,⟨Z2619,(R Z6754 u28 28),Z2619,Z2619⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36211 ok36211)
