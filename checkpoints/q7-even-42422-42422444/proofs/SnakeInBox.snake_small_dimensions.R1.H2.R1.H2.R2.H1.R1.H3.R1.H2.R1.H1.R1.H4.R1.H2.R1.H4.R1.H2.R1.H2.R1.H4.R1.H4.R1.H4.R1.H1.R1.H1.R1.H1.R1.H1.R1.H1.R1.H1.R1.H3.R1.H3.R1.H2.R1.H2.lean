import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s17966 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 101165136642070) (lf 548899) (lf 548899)) (lf 1466515) (lf 1099005867797004452) (lf 94568469331996)) (node (node (lf 954848892909928580) (lf 972878685722574886) (lf 954848892909928580) (lf 954848892909928580)) (lf 17114325179) (lf 13503584176538181550126) (lf 125358016593996)) (node (lf 10671579287) (lf 981897982156300482) (lf 2105581) (lf 1103473178237517846)) (node (lf 102815948431523) (lf 5973270551) (lf 3309887) (lf 1103509466953613406))) (node (node (node (lf 147339658756109) (lf 7305649331493499338784) (lf 147339658756109) (lf 147339658756109)) (lf 12819259543) (lf 135805324288199) (lf 126454307012636)) (node (node (lf 729121) (lf 122058139484228) (lf 729121) (lf 729121)) (lf 106115557171377) (lf 679987) (lf 125358553464916)) (node (lf 1335331) (lf 5436465223) (lf 140203773386943) (lf 134702523777060)) (node (lf 95119232770189) (lf 122610245066955) (lf 3244363) (lf 8191020978444014092300))) (node (node (node (lf 1695889) (lf 999900283084193824) (lf 1695889) (lf 1695889)) (lf 11585104751532957909018) (lf 7047274597) (lf 126455380754476)) (node (lf 981886983818403986) (lf 14161633475) (lf 2023543) (lf 2080894)) (node (lf 368677) (lf 14966972615) (lf 3244301) (lf 1103500667102363686)) (node (lf 4228259887) (lf 8523604059) (lf 3391845) (lf 828750302298767380))) (node (node (node (lf 12013707411) (lf 999900283352629284) (lf 12013707411) (lf 12013707411)) (lf 1564735) (lf 130857723248810) (lf 9150611983537613340730)) (node (lf 846764701413179532) (lf 14497218758) (lf 206716307046488) (lf 1103464382010146836)) (node (lf 15503581351) (lf 14698586323) (lf 3457321) (lf 134705745166440)) (node (lf 16040452263) (lf 1876195) (lf 3539321) (lf 8191327227616722354196)))) (node (node (node (node (lf 1597573) (lf 1044936278686892054) (lf 1597573) (lf 1597573)) (lf 20669939732) (lf 61029942616135) (lf 8412580074508629049372)) (node (node (lf 1237015) (lf 8560289140584953397286) (lf 1237015) (lf 1237015)) (lf 9371810785588751483038) (lf 16040911023) (lf 125358016593996)) (node (lf 14966579351) (lf 42336231399437) (lf 1941693) (lf 1103490770423824406)) (node (lf 12550758563) (lf 8120901717) (lf 3440961) (lf 5903624713299868942348))) (node (node (node (lf 95118293049477) (lf 8191093047033168429088) (lf 95118293049477) (lf 95118293049477)) (lf 16577257623) (lf 135805726941383) (lf 9371972895929856196636)) (node (node (lf 10404369013426501156891) (lf 1044943977549987910) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 141300197695649) (lf 2007251) (lf 139652204838996)) (node (lf 11208532131) (lf 6375989323) (lf 17249067257) (lf 1103500666968145956)) (node (lf 130304007577741) (lf 122060489244874) (lf 3244369) (lf 828750301761896460))) (node (node (node (lf 113261375897744) (lf 6494001601647080685604) (lf 113261375897744) (lf 113261375897744)) (lf 855787295844221098) (lf 15638257893) (lf 105565599039546)) (node (lf 18143888236557) (lf 1459221259950268482) (lf 1040503) (lf 139653278580836)) (node (lf 125905692565667) (lf 1712209) (lf 3211535) (lf 134702523875376)) (node (lf 7449468971) (lf 140202699612319) (lf 3244399) (lf 6125057704176870785044))) (node (node (node (lf 14161207443) (lf 8560226089090658467876) (lf 14161207443) (lf 14161207443)) (lf 11732696719070832476190) (lf 1941613) (lf 139650460008506)) (node (lf 4228128799) (lf 1663051) (lf 136904835801273) (lf 1103473178103300116)) (node (lf 401447) (lf 14698569875) (lf 3457325) (lf 1103509464806129726)) (node (lf 4362477613) (lf 15504007363) (lf 3416479) (lf 7010456384819777716246)))) (node (node (node (node (lf 106663500726404) (lf 6051252716781923729434) (lf 106663500726404) (lf 106663500726404)) (lf 12416606359) (lf 61029808136231) (lf 8412670146501176623132)) (node (node (lf 2214780949) (lf 972878686393663536) (lf 2214780949) (lf 2214780949)) (lf 175926223028256) (lf 140203773452463) (lf 139651667968076)) (node (lf 1297071879269629980) (lf 130306155323533) (lf 14093884496544902529118) (lf 1103472079396962336)) (node (lf 24741897609229) (lf 16711885013) (lf 3227973) (lf 6493920523659648335884))) (node (node (node (lf 774704907479523460) (lf 8560036935707285307424) (lf 774704907479523460) (lf 774704907479523460)) (lf 1107986675349635222) (lf 9076870068535266394310) (lf 112161729380396)) (node (node (lf 102814874558611) (lf 1071967774337515594) (lf 102814874558611) (lf 102814874558611)) (lf 9445602264933595480224) (lf 2023603) (lf 136354072559706)) (node (lf 11476983971) (lf 7449862223) (lf 3162371) (lf 1103512761596231716)) (node (lf 8707709976289488486564) (lf 6241869909) (lf 3490133) (lf 5903633724897170210836))) (node (node (node (lf 11879587985) (lf 8560036937906308562980) (lf 11879587985) (lf 11879587985)) (lf 855786745484361882) (lf 16040960203) (lf 119859250413626)) (node (lf 103914386186381) (lf 15503777987) (lf 2040055) (lf 1103464381473275916)) (node (lf 1026915284114751620) (lf 14027448525) (lf 3326223) (lf 1103496269726875696)) (node (lf 11879702699) (lf 1144036915530023070) (lf 3482023) (lf 828753600833699860))) (node (node (node (lf 1220629) (lf 828759099599880230) (lf 1220629) (lf 1220629)) (lf 140200686117051) (lf 1941733) (lf 1572928)) (node (lf 6375596059) (lf 1486237360290619458) (lf 9187586568371679461560) (lf 1103492969312894996)) (node (lf 860197) (lf 119311307530389) (lf 3424565) (lf 134706147213380)) (node (lf 105564995961004) (lf 1876069) (lf 3539325) (lf 7010483406417541988374)))) (node (node (node (node (lf 90169886736517) (lf 6125057710773940551712) (lf 90169886736517) (lf 90169886736517)) (lf 12416508055) (lf 128108608643239) (lf 119857237147676)) (node (node (lf 729111) (lf 891817192172601406) (lf 729111) (lf 729111)) (lf 106115691389089) (lf 974931) (lf 125358553464916)) (node (lf 105563922088092) (lf 129756131049612) (lf 141304358887647) (lf 1103500666699710496)) (node (lf 11068532859376786243596) (lf 52232909840411) (lf 3293511) (lf 7305577262904345001996))) (node (node (node (lf 647215) (lf 891813892027105312) (lf 647215) (lf 647215)) (lf 16644571321) (lf 9076870068535266164902) (lf 136350985551916)) (node (node (lf 120409073868947) (lf 1044953873154637912) (lf 120409073868947) (lf 120409073868947)) (lf 5033746499) (lf 1108019663920054450) (lf 136354743648356)) (node (lf 15235113123) (lf 16040730831) (lf 3350935) (lf 1103486373450989606)) (node (lf 8707709976289488437388) (lf 6241820701) (lf 3391835) (lf 8559964871516177481748))) (node (node (node (lf 1204243) (lf 8560081973902582349860) (lf 1204243) (lf 1204243)) (lf 12953559213) (lf 16040878251) (lf 126456320278586)) (node (lf 720662262378037388) (lf 15638077639) (lf 2039929) (lf 1103486371706159116)) (node (lf 6912532515) (lf 696403) (lf 3178785) (lf 16443179076)) (node (lf 11745452199) (lf 6913040483) (lf 3375481) (lf 1044936278552674324))) (node (node (node (lf 5704491029) (lf 101166210383910) (lf 5704491029) (lf 5704491029)) (lf 140200686117039) (lf 15906676909) (lf 139650862661696)) (node (lf 10805829787) (lf 13758980291) (lf 1007675) (lf 1103509461987557396)) (node (lf 10994520702001000833058) (lf 134154915848340) (lf 3359035) (lf 1103509466014089296)) (node (lf 1466419) (lf 13134568226422340206628) (lf 3539327) (lf 7969732112650693017622))))) (node (node (node (node (node (lf 141841429446674) (lf 891813891356016662) (lf 141841429446674) (lf 141841429446674)) (lf 12550824099) (lf 1099008066820260004) (lf 102265050841116)) (node (node (lf 116558702747794) (lf 999900283486847014) (lf 116558702747794) (lf 116558702747794)) (lf 140200551866527) (lf 13503584176538181550126) (lf 126457528238156)) (node (lf 12819095707) (lf 1679437) (lf 2105533) (lf 1103478675795738646)) (node (lf 11611234467) (lf 6375923735) (lf 3350935) (lf 1103512766159634536))) (node (node (node (lf 86321394720901) (lf 7453223284083444187168) (lf 86321394720901) (lf 86321394720901)) (lf 12013854871) (lf 128108608413863) (lf 1277980)) (node (node (lf 1269787) (lf 127555697705028) (lf 1269787) (lf 1269787)) (lf 106115557105825) (lf 13651140118577370775602) (lf 9150611997831264501844)) (node (lf 2617548835) (lf 6376005711) (lf 1153061708850118878) (lf 1103486373316771876)) (node (lf 103915728511141) (lf 122610245066907) (lf 3342667) (lf 8559955859918876213260))) (node (node (node (lf 1433759) (lf 1044936279357980704) (lf 1433759) (lf 1433759)) (lf 11585104749883086422042) (lf 8121032807) (lf 136350985551916)) (node (lf 981886983952621714) (lf 15235375299) (lf 8523817079) (lf 139654620758136)) (node (lf 6778363941) (lf 16040714439) (lf 3293453) (lf 1103503965637296166)) (node (lf 7449485359) (lf 8523604047) (lf 3457381) (lf 7010483405318030360596))) (node (node (node (lf 14161191059) (lf 1044936279626416164) (lf 14161191059) (lf 14161191059)) (lf 69823350956091) (lf 130857723052202) (lf 9371972912422530613306)) (node (lf 1302559) (lf 15570960582) (lf 141303956300009) (lf 1103466581033435156)) (node (lf 126455515504802) (lf 14295916739) (lf 3195179) (lf 134702925643838)) (node (lf 16040583343) (lf 15369789635) (lf 3187075) (lf 8560262109091584475156)))) (node (node (node (node (lf 1335443) (lf 1071957876451164182) (lf 1335443) (lf 1335443)) (lf 169328146415636) (lf 61029942616103) (lf 105563585773596)) (node (node (lf 253975) (lf 891813893100847152) (lf 253975) (lf 253975)) (lf 1581121) (lf 17114718415) (lf 9150611993433217990732)) (node (lf 14966841503) (lf 44535388872717) (lf 140753864851644) (lf 1103496267982045206)) (node (lf 837765199746654370) (lf 729173) (lf 3522881) (lf 6051198665889813790732))) (node (node (node (lf 112710479093893) (lf 8560027928508030550048) (lf 112710479093893) (lf 112710479093893)) (lf 855785096216887446) (lf 135805726941351) (lf 136349911810076)) (node (node (lf 10404369013426501148690) (lf 1071965575314260038) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 141300197630113) (lf 2007219) (lf 125358956118106)) (node (lf 11476967587) (lf 7449731147) (lf 17249067201) (lf 1103503965503078436)) (node (lf 103915460010125) (lf 122060489244826) (lf 3342673) (lf 828753600296828940))) (node (node (node (lf 10805715085) (lf 828753601907441700) (lf 10805715085) (lf 10805715085)) (lf 855787295844221082) (lf 16712016103) (lf 8412580091001303466042)) (node (lf 18143888187405) (lf 6912794691) (lf 974951) (lf 136354877866086)) (node (lf 125905692565637) (lf 184723389923404) (lf 3244303) (lf 1103486374122078256)) (node (lf 4228243495) (lf 139652943790286) (lf 3285391) (lf 6493992585651732906004))) (node (node (node (lf 12013756563) (lf 8191327236412815376420) (lf 12013756563) (lf 12013756563)) (lf 12953575611) (lf 7315693645) (lf 116561118134336)) (node (lf 6375612447) (lf 12175256455500821782594) (lf 9445854497302812360920) (lf 1103478675661520916)) (node (lf 7046832167) (lf 981901281160872082) (lf 3309873) (lf 134703462531140)) (node (lf 1369129474381430828) (lf 15504007331) (lf 3441021) (lf 6051252714582900473878)))) (node (node (node (node (lf 10000375941) (lf 7010483408616565243930) (lf 10000375941) (lf 10000375941)) (lf 12819308711) (lf 108203214782563847118798886) (lf 116558702215196)) (node (node (lf 188437) (lf 999900284157935664) (lf 188437) (lf 188437)) (lf 175926222913568) (lf 1144045712428351662) (lf 119860995244116)) (node (lf 106113677910173) (lf 129756332400842) (lf 14093884496544902529086) (lf 1103473178908606496)) (node (lf 26941055082509) (lf 16644776148) (lf 3342661) (lf 828743704692031500))) (node (node (node (lf 918820095555379332) (lf 828759099197227040) (lf 918820095555379332) (lf 918820095555379332)) (lf 1107989974287171734) (lf 9076870068535266394278) (lf 9150503889449974857772)) (node (node (lf 120407060603027) (lf 972891881070067792) (lf 120407060603027) (lf 120407060603027)) (lf 1597507) (lf 1859795) (lf 9372063002007264231514)) (node (lf 12013854883) (lf 14027448523) (lf 3187075) (lf 1103475378334548006)) (node (lf 8707655931444491223180) (lf 6241869901) (lf 3539285) (lf 6493929535256949604372))) (node (node (node (lf 14027071633) (lf 828759099465662500) (lf 14027071633) (lf 14027071633)) (lf 12953559227) (lf 16040960171) (lf 119859250413626)) (node (lf 88521223348365) (lf 15503843527) (lf 17114783975) (lf 1103473177566429196)) (node (lf 125355399856260) (lf 14027432081) (lf 3195163) (lf 1103500667773452336)) (node (lf 11879702695) (lf 139652943691934) (lf 3424627) (lf 828759098391920660))) (node (node (node (lf 237589) (lf 7969786164642314584102) (lf 237589) (lf 237589)) (lf 12953575599) (lf 1941709) (lf 125357211287616)) (node (lf 4228112407) (lf 120410416455883) (lf 9445854496202495295672) (lf 1103496267847827476)) (node (lf 860209) (lf 134154915848402) (lf 3473717) (lf 1103496271203270726)) (node (lf 97318457409680) (lf 59930430971941) (lf 3359103) (lf 7969714098252183502870)))) (node (node (node (node (lf 1155085) (lf 6272631663363885400096) (lf 1155085) (lf 1155085)) (lf 16577405095) (lf 135805726957799) (lf 119857237147676)) (node (node (lf 270357) (lf 972881985465417790) (lf 270357) (lf 270357)) (lf 141300197744825) (lf 974899) (lf 126458065109076)) (node (lf 864779649745649808) (lf 129756332400780) (lf 141304358887615) (lf 1103509462792863776)) (node (lf 97318390292645) (lf 104576584825608357357961290) (lf 3342663) (lf 7453151215494289850380))) (node (node (node (lf 148439304618014) (lf 909828290536620064) (lf 148439304618014) (lf 148439304618014)) (lf 1531963) (lf 9076870067985174806694) (lf 125355869110316)) (node (node (lf 837756402579759250) (lf 1071975470918910040) (lf 837756402579759250) (lf 837756402579759250)) (lf 13624729795) (lf 2040053) (lf 139653278580836)) (node (lf 8338730055520019054755) (lf 13893198023) (lf 3449251) (lf 134701315031078)) (node (lf 1433647) (lf 6241755165) (lf 3440987) (lf 5903651739295679725588))) (node (node (node (lf 1812127763) (lf 891813892295540772) (lf 1812127763) (lf 1812127763)) (lf 12953559197) (lf 16040681643) (lf 1523770)) (node (lf 846764701413228692) (lf 15638143175) (lf 1693419988264484952) (lf 1103490769752735756)) (node (lf 1324114368627269666) (lf 6107603027) (lf 3211559) (lf 134703463465030)) (node (lf 12819226795) (lf 6913024067) (lf 3408249) (lf 7969849205141493235732))) (node (node (node (lf 117108525670547) (lf 891813892429758502) (lf 117108525670547) (lf 117108525670547)) (lf 140200686117023) (lf 15906480301) (lf 116561923440716)) (node (lf 10805829783) (lf 14698520779) (lf 893021) (lf 1103512760522489876)) (node (lf 1342097980676988962) (lf 5973368903) (lf 3391803) (lf 1103512764549021776)) (node (lf 483379) (lf 128108474425509) (lf 7822194192156302082076) (lf 8191093041535610290198))))) (node (node (node (node (node (lf 1204357) (lf 936849887629803542) (lf 1204357) (lf 1204357)) (lf 12550824083) (lf 1099008067021611172) (lf 8412553052910864777244)) (node (node (lf 116558232961156) (lf 1044936279760633894) (lf 116558232961156) (lf 116558232961156)) (lf 17114325167) (lf 17114718439) (lf 1671244)) (node (lf 14966579355) (lf 44535388921925) (lf 2007277) (lf 134702523662358)) (node (lf 12550774955) (lf 12618104422856315781142) (lf 3375425) (lf 5534689831825006821388))) (node (node (node (lf 95118293082253) (lf 7674584212968361459744) (lf 95118293082253) (lf 95118293082253)) (lf 12819161239) (lf 131407143526567) (lf 136349911810076)) (node (node (lf 50031738724379) (lf 972886383511928902) (lf 50031738724379) (lf 50031738724379)) (lf 106115288670369) (lf 2023669) (lf 9371972926716181774420)) (node (lf 2885984291) (lf 7449747535) (lf 1153061708850118846) (lf 134701180813348)) (node (lf 97318390243469) (lf 122610245001371) (lf 3178833) (lf 8781316788803793485836))) (node (node (node (lf 1695903) (lf 8560262115688654241824) (lf 1695903) (lf 1695903)) (lf 105015911211163) (lf 8121032805) (lf 139649520484396)) (node (lf 1286173) (lf 1017928978064261315) (lf 8121147495) (lf 126459138850916)) (node (lf 827429) (lf 16040845519) (lf 3326221) (lf 1103509463195516966)) (node (lf 3154468903) (lf 8523603999) (lf 3539301) (lf 7969714097152671875092))) (node (node (node (lf 10403111059) (lf 1044925280483311652) (lf 10403111059) (lf 10403111059)) (lf 11732417495893935505438) (lf 129757540335786) (lf 126456320278586)) (node (lf 2214846491) (lf 15571026118) (lf 141303956185273) (lf 1103469879568367636)) (node (lf 3288653861) (lf 14295916691) (lf 3260715) (lf 1103490773108179006)) (node (lf 1450033) (lf 15369789603) (lf 3219847) (lf 8560289130689348747284)))) (node (node (node (node (lf 1597587) (lf 8560262110191096102934) (lf 1597587) (lf 1597587)) (lf 20669825044) (lf 57731273252903) (lf 112160655638556)) (node (node (lf 10671546515) (lf 909828291610361904) (lf 10671546515) (lf 10671546515)) (lf 35738356162593) (lf 17114718383) (lf 126457528238156)) (node (lf 1318945) (lf 130306155323595) (lf 2089087) (lf 1103500666028621846)) (node (lf 1417261) (lf 991321) (lf 3547567) (lf 6124985642184786214924))) (node (node (node (lf 112711552835717) (lf 6494001599448057430048) (lf 112711552835717) (lf 112711552835717)) (lf 1107989974287270054) (lf 131407143297191) (lf 102266124582956)) (node (node (lf 102815008792731) (lf 972888582535184458) (lf 102815008792731) (lf 102815008792731)) (lf 9445602264933595545776) (lf 2023651) (lf 126458467762266)) (node (lf 12013838499) (lf 6375989319) (lf 17249018049) (lf 1103509463061299236)) (node (lf 130303739076749) (lf 122060489179290) (lf 3391829) (lf 999900281742016524))) (node (node (node (lf 11879456909) (lf 7969741127546529169444) (lf 11879456909) (lf 11879456909)) (lf 855787295844155546) (lf 16712016101) (lf 112162668904506)) (node (lf 88521223397525) (lf 1468229558850871362) (lf 17114800375) (lf 139653412798566)) (node (lf 94569074278532) (lf 184723389923404) (lf 3260687) (lf 134701986119728)) (node (lf 7449468967) (lf 122610177917086) (lf 3309935) (lf 828752501322055700))) (node (node (node (lf 14161240211) (lf 8560289139485441769508) (lf 14161240211) (lf 14161240211)) (lf 106115691405487) (lf 7315693613) (lf 116561118134336)) (node (lf 2080595991) (lf 1486230763086635074) (lf 9445854497302812360888) (lf 134702523645972)) (node (lf 860199) (lf 1744981) (lf 3375413) (lf 134704133701700)) (node (lf 106114751783085) (lf 1859779) (lf 3473789) (lf 6493974572352735019030)))) (node (node (node (node (lf 11074117765) (lf 828753601236353050) (lf 11074117765) (lf 11074117765)) (lf 12819308695) (lf 131407277777123) (lf 9150539909450900865052)) (node (node (lf 270359) (lf 1044936280431722544) (lf 270359) (lf 270359)) (lf 106115691421881) (lf 1007735) (lf 119860995244116)) (node (lf 106113677893777) (lf 114362968260748) (lf 14093884496544902398014) (lf 134702523744288)) (node (lf 11068532859376786292772) (lf 1794139) (lf 3211591) (lf 7010429357724455305228))) (node (node (node (lf 918828891648401540) (lf 8560081971703559094304) (lf 918828891648401540) (lf 918828891648401540)) (lf 1107989973884518550) (lf 8781695141208057757862) (lf 125355869110316)) (node (node (lf 120409073885339) (lf 1044949475108126800) (lf 120409073885339) (lf 120409073885339)) (lf 4765294659) (lf 1859763) (lf 126459138850916)) (node (lf 15235080355) (lf 14027448519) (lf 3195139) (lf 1103478676869480486)) (node (lf 8707709976289488486540) (lf 6241869853) (lf 3359063) (lf 828744804740546580))) (node (node (node (lf 14027202705) (lf 7969786163542802956324) (lf 14027202705) (lf 14027202705)) (lf 12685107373) (lf 15906463915) (lf 9150566947541339553850)) (node (lf 103914654638221) (lf 126457663250626) (lf 2089207) (lf 1103478675124649996)) (node (lf 1026915284114751620) (lf 114912791199888) (lf 3277083) (lf 1103509463866605616)) (node (lf 12819243183) (lf 1144036915530023070) (lf 3539315) (lf 7969786154746709934100))) (node (node (node (lf 5704491029) (lf 8560081975002093977638) (lf 5704491029) (lf 5704491029)) (lf 12953575583) (lf 1941677) (lf 126456722931776)) (node (lf 6375596055) (lf 13893214411) (lf 1040507) (lf 1103500665894404116)) (node (lf 1333122667527847972) (lf 1098997070630109332) (lf 3506485) (lf 1103509465343000646)) (node (lf 105564995960976) (lf 57731139018789) (lf 3383707) (lf 8560009908611962896406)))) (node (node (node (node (lf 147337511141389) (lf 6493992592248802672672) (lf 147337511141389) (lf 147337511141389)) (lf 16577405079) (lf 131407277777095) (lf 9150566931048665137180)) (node (node (lf 5972959253) (lf 999903583229689918) (lf 5972959253) (lf 5972959253)) (lf 106115691323553) (lf 1007667) (lf 1736788)) (node (lf 105563922088080) (lf 1695823) (lf 140204310388959) (lf 1103473179177041956)) (node (lf 97318390292621) (lf 104576584825608357357895706) (lf 3162443) (lf 7674512144379207122956))) (node (node (node (lf 1302673) (lf 936849888300892192) (lf 1302673) (lf 1302673)) (lf 34638576050203) (lf 1908841) (lf 9150611975841031946284)) (node (node (lf 981871590655615122) (lf 1044957171689521246) (lf 981871590655615122) (lf 981871590655615122)) (lf 14161600707) (lf 2007269) (lf 1884262)) (node (lf 1351717) (lf 14966972619) (lf 3178765) (lf 1103490771497566246)) (node (lf 3288719403) (lf 1826911) (lf 3318163) (lf 6272613642368306118676))) (node (node (node (lf 10134659219) (lf 936849888569327652) (lf 10134659219) (lf 10134659219)) (lf 12684992669) (lf 15235375275) (lf 136351925076026)) (node (lf 846764701413228684) (lf 15638143185) (lf 206716307161192) (lf 1103509461450686476)) (node (lf 11745419427) (lf 745555) (lf 3227943) (lf 134704134553680)) (node (lf 16040452267) (lf 6913024035) (lf 3424633) (lf 7969885233938512265236))) (node (node (node (lf 117108525670533) (lf 909828290939273254) (lf 117108525670533) (lf 117108525670533)) (lf 12819325103) (lf 1957999) (lf 119860458373196)) (node (lf 12819112095) (lf 14698537163) (lf 208915397443676) (lf 1103469879702585366)) (node (lf 1342104577880973346) (lf 6376071239) (lf 3211583) (lf 1103509466550960216)) (node (lf 1532083) (lf 130307766132901) (lf 94568469331996) (lf 828753600967917590))))) (node (node (node (node (node (lf 1335429) (lf 999900282413105174) (lf 1335429) (lf 1335429)) (lf 20669939748) (lf 1892455) (lf 102265050841116)) (node (node (lf 116558702747780) (lf 1071957877524906022) (lf 116558702747780) (lf 116558702747780)) (lf 17114325151) (lf 16040911055) (lf 136353133035596)) (node (lf 12819095703) (lf 44535388921869) (lf 2007229) (lf 134700241289238)) (node (lf 12550791339) (lf 1777753) (lf 3408193) (lf 5682263784414951669772))) (node (node (node (lf 112710479126669) (lf 7969732118148251156512) (lf 112710479126669) (lf 112710479126669)) (lf 16577454231) (lf 127008828350631) (lf 125354795368476)) (node (node (lf 10404224882845128286226) (lf 999907981276201030) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 141300197695665) (lf 2007267) (lf 136353669906516)) (node (lf 2886000675) (lf 5302214727) (lf 1153061708849987774) (lf 1103490771363348516)) (node (lf 130304007577765) (lf 120410684874907) (lf 3211601) (lf 828744804203675660))) (node (node (node (lf 1695919) (lf 8560289137286418513952) (lf 1695919) (lf 1695919)) (lf 102816351084699) (lf 136904835916005) (lf 9372062976718496792620)) (node (lf 18143888236565) (lf 1459212463857246274) (lf 991351) (lf 136354743648356)) (node (lf 6778363941) (lf 8781650092566125297862) (lf 3162383) (lf 1103478677137915946)) (node (lf 4228243499) (lf 140202699612367) (lf 3408231) (lf 8560009907512451268628))) (node (node (node (lf 12013723795) (lf 8560199067492894195748) (lf 12013723795) (lf 12013723795)) (lf 11732696719620923834398) (lf 130857051963562) (lf 136351925076026)) (node (lf 2214846487) (lf 15571026128) (lf 141303956054201) (lf 1103472078591655956)) (node (lf 319525) (lf 14698569923) (lf 3309867) (lf 1103496270666399806)) (node (lf 4362477615) (lf 1892579) (lf 3391869) (lf 5903651740395191353366)))) (node (node (node (node (lf 1597603) (lf 8560289131788860375062) (lf 1597603) (lf 1597603)) (lf 12416606375) (lf 61029808365639) (lf 116558702215196)) (node (node (lf 10604437650) (lf 936849889374634032) (lf 10604437650) (lf 10604437650)) (lf 175926223028272) (lf 140203773452495) (lf 136353133035596)) (node (lf 4362346525) (lf 114912724082829) (lf 69826438225983) (lf 1103509462121775126)) (node (lf 26941055131661) (lf 8120901717) (lf 3178821) (lf 6272559594774731063308))) (node (node (node (lf 112711552966797) (lf 828753601639006240) (lf 112711552966797) (lf 112711552966797)) (lf 1107989974287270038) (lf 135805189808295) (lf 105564659515436)) (node (node (lf 120407194837147) (lf 999910180299456586) (lf 120407194837147) (lf 120407194837147)) (lf 9445602264933595545760) (lf 2023635) (lf 1785946)) (node (lf 15235063971) (lf 7449731143) (lf 141304291852480) (lf 1044925281758674980)) (node (lf 6936768500368374268044) (lf 120410617757850) (lf 3424597) (lf 1044936278015803404))) (node (node (node (lf 14026940557) (lf 8191102056431446442020) (lf 14026940557) (lf 14026940557)) (lf 846779546229620890) (lf 136355080093924) (lf 8412670162993851039802)) (node (lf 86322065875085) (lf 13893165251) (lf 16712130791) (lf 1103463281961631756)) (node (lf 125355869642914) (lf 22549241934) (lf 3293455) (lf 1103490772168654896)) (node (lf 7449600047) (lf 139652943790238) (lf 3342703) (lf 6494001592850987663380))) (node (node (node (lf 7748434236364146507923) (lf 828755801064947750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115691405471) (lf 7315497005) (lf 119859653066816)) (node (lf 4228112411) (lf 1486237360290627659) (lf 9445854497302812229816) (lf 1103486372243030036)) (node (lf 401445) (lf 12544200349672429731860) (lf 3391797) (lf 134705744511044)) (node (lf 106114751766673) (lf 1859747) (lf 3506557) (lf 828750302432985110)))) (node (node (node (node (lf 11074183301) (lf 999900282681540634) (lf 11074183301) (lf 11074183301)) (lf 16577454265) (lf 128108608643271) (lf 9371900838335818137628)) (node (node (lf 5972959255) (lf 8560289146082511536176) (lf 5972959255) (lf 5972959255)) (lf 106115691389105) (lf 974947) (lf 9150566961834990714964)) (node (lf 88521290514576) (lf 1062963875027697804) (lf 141304358953199) (lf 101165808181280)) (node (lf 11068532857727317475340) (lf 52233044189211) (lf 3227975) (lf 666609715228344332))) (node (node (node (lf 918828892453732493) (lf 101165807730720) (lf 918828892453732493) (lf 918828892453732493)) (lf 16711688377) (lf 9076843046387410583718) (lf 1409068)) (node (node (lf 120409073901723) (lf 999917876880851032) (lf 120409073901723) (lf 120409073901723)) (lf 5033730115) (lf 1728691) (lf 1867876)) (node (lf 12013887651) (lf 14966989007) (lf 3318163) (lf 134702523793446)) (node (lf 8707709974640019669132) (lf 6241820749) (lf 3359067) (lf 7969669061156398088212))) (node (node (node (lf 936845490254913676) (lf 8191147092427720228900) (lf 936845490254913676) (lf 936845490254913676)) (lf 12685107357) (lf 16040878283) (lf 125356808634426)) (node (lf 103914386137229) (lf 14564335815) (lf 2023655) (lf 134702523580428)) (node (lf 125355869642884) (lf 1728595) (lf 3326235) (lf 1103512762401538096)) (node (lf 16040468655) (lf 1859683) (lf 3252619) (lf 936849887495585812))) (node (node (node (lf 696341) (lf 855785095410728998) (lf 696341) (lf 696341)) (lf 17114341567) (lf 15906676941) (lf 136352327729216)) (node (lf 6375858207) (lf 120410282221763) (lf 1007707) (lf 1103503964429336596)) (node (lf 1400875) (lf 134154714497172) (lf 3522869) (lf 1103512763877933126)) (node (lf 105564995944592) (lf 59930162274341) (lf 3441023) (lf 828752501456273430)))) (node (node (node (node (lf 147339658625037) (lf 828752502127362080) (lf 147339658625037) (lf 147339658625037)) (lf 12819259559) (lf 131407277777063) (lf 125354795368476)) (node (node (lf 729109) (lf 118759604551748) (lf 729109) (lf 729109)) (lf 141300197744801) (lf 811059) (lf 136353669906516)) (node (lf 105563922071696) (lf 5436465227) (lf 140204310388927) (lf 1103478676735262756)) (node (lf 130304007577771) (lf 104576584816600607743361050) (lf 3195211) (lf 7969660049559096819724))) (node (node (node (lf 1433745) (lf 972878685319921696) (lf 1433745) (lf 1433745)) (lf 11585104751532957909034) (lf 66527500755045) (lf 9371972904725949218860)) (node (node (lf 981886983952629915) (lf 1071978769453793374) (lf 981886983952629915) (lf 981886983952629915)) (lf 15235342531) (lf 2007253) (lf 2031736)) (node (lf 303139) (lf 16040714443) (lf 3195149) (lf 1103496269055787046)) (node (lf 3288719399) (lf 6376087631) (lf 3514795) (lf 6493974571253223391252))) (node (node (node (lf 10403094675) (lf 972878685588357156) (lf 10403094675) (lf 10403094675)) (lf 864795044787617948) (lf 130857723248842) (lf 125356808634426)) (node (lf 846763051944411276) (lf 127557846040774) (lf 206716307161176) (lf 1103512759985618956)) (node (lf 15503515811) (lf 6107586627) (lf 3309863) (lf 134704671424600)) (node (lf 12819226791) (lf 15504023779) (lf 3449251) (lf 7674755343157132083220))) (node (node (node (lf 85771907383428) (lf 936849888703545382) (lf 85771907383428) (lf 85771907383428)) (lf 12819325087) (lf 1648378493358686254) (lf 119860458373196)) (node (lf 14966595743) (lf 14698504387) (lf 2105589) (lf 1103472078725873686)) (node (lf 11745468587) (lf 6376071191) (lf 3277119) (lf 1103512765085892696)) (node (lf 1466531) (lf 1099008067021611234) (lf 8412490002516081475612) (lf 828759098526138390))))))
set_option maxRecDepth 524288 in
private def p17966 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x278603e837693bf0f941f1801093bb0d841d449db830a11824ecc1850491090e0fd824293af012c02449d5800a05324e9c01702a5261607f80531309274625e8152939f0f9c22f457f83820a342bf49cd8202019405d49cb88f60c624e4c3a31189271e1858020934311c44d040bf817602fc03683a8938b03ec14e811c932b0fbc4ca49c3872a0f3215fc33707a50af615f82bd097115260e3823d0a9127060ea8297137926fe15582a30a1526f602a81f493770c8c2a349b9801601fa150c2a10a1526de2398464936b0f841ff49a98512095c4d449b383ae07ca4d8c29d135f07544a449ad8a5614924d5c23d01de029a4d4c1fd049d269e14b81d503e909be137804891c7042c47149a588ea06da4cfc345133d268e1a082d491c7078c47149a187c211924cfc521126926760fd823e93370c2c00f4991883a0b520d6c3af07a906ae0d681ab0a150a6e14d823892ff0a6c285493583c6124a478c10b0799239620382d491bb0ad416641b3866a0b520d7c1b30a1206ba28dc1e30a360a22463c4730a15085e2e988f300fe0fec0318217097117c623a81b48bdf03c42a345ed864a0d322f4c52911b9179e02e808e87fb142c1fe81ad029d08ce0698990845708ac25882328bcb0c9c4bf45e389ea231a2efc4bb11c9174e00b88f08ba30c8416645cf89f224d22e6c01702990e7627b839c873713dc1cd451189ea144211fc4f9047d0e7e27b839e848713e4121424189f20902289c4f50a2516fe2ef85d28b3b17a42f345478bc6151a298c5e30a6116362f1859c8b1716342c545778b1a15da2d8c5bf0b61170e2e885c28b07160c2e745ab8b0616aa2c9c5830b2516f62de85cc8007179400144fd8be213f22f5c5ef09f9179e2f384fc8bab17b427e45358bd613f2251c5d50945000e29a80028a6314c40014999847a03bc0e382649233133c48c48f9897623e208fc4bb023d23ce00b88f289d712ec27543ff897a0ffa202c4bd0809100625e8400880712f42014379897e0de21bac4bf06e90dde25f837689db12ec27644f1897613c2277c4bb09dd265e23b850a932b0fb400849938a5e142a2b4c5d10ad126460258116877f11ec189426987820efc1344555815615540be48e981fe0f4a2b2c8e907a515562b285548b0316f42c045a38b06168a4c7c1b7131b01340fa498b81f601224c4c12902a5153601e804107a915262a4817c8077153401d498780aa261619b8048930724ac010498183ae07d24bfc53912dd25f615c82f092f701544bc459f8bca167a4bcc1d1009125de026897583a601224b9c041008e07ca4b8c04103e925be18f82b9059915462a8803a92db00f42e5c04303e515fe01d854d0b9615fc1324269807615342e5857f04d1151e2a3803a92d708f41344969821208d24b3c01700fd25962e5857e92c7075411645678b7a159a4b0c05d12bf023c083822c92bb01744adc109011d175e02e89548b23175c2c8495982a6255e09581b492ab03ec047459b8b06166a495c92b0075254e00a81a112a304ac0a6494f854a08e20bcc23d02f1252e021894a852707a4149494d84c60a3a2bdc5e90af515962e58564929700f40fa4943809a250a4a4c05103e9251e2d585830a89150e2b385bd0a8524be02681a5125d25162ee8588928706940f9494189ba13f42ed85e90bcd15862e88560927f130c26e45b98bd216e22eec5df0bb9153e2a7803a8b5b17a42d6493d83f6082249dc1fb040d24e619c8048926b07ec49a456382f6152601d85490ac524de093841102b515762eb855c926b081c2bc82409267014c08e4931840e244426e453f8bca14fa497c015006124b62f285629257151c2f1853c8a73166c01d85390aa1152e2a5803a8b2f00ec166854b0ad7175c2cb4537866601220f5c03b0a9e07ac29b856a9253172c2aa45538bca154a493c32101e214ce01d85330a8d15262f28548924b152401d4923853a0a222afc5370abd055e2af803b0a6e153a0a7c14f000e055a490c0130061247e0ef891d8252058a48dc009001e0532463c4c3118d17d6022828886e712fc1b945798bea15e2099c133026a12e2481c25b1205246625d8391089613aa48bc4bf0a152456013831a9227130c28a4907920e15e2488c5db0adf17a42b7453b8bba14ec2c4828e8a6714cc2d2834c921f042c144890d808e0f4a485c4d1097614b411b84ee91cf04bc008451589ea14522fac5f50ad915c627e88e70ae1174e2e984a28b5f177c2d74909899a14922dbc5f50b6d241e2fa85d88b6b17d42da49058bbe15c2481c115004e0372480c1db031523fe23988fd85f60c4a47dc4bd06e523e629484ec91ef04b4095824e91eb0d0446f48f380c201fa46bc2bb11ad23c603f800b02a523be12a824e91db00f402083cc91d714ac12c850a91d3010402281168843105c21084b891cf177c2f5412f825a04bc25c48e589d6133c16a48e3868a0122470c06306d5237e07f83cc823f133c2784119823e00f408c44f3897613ca46ec4bb099a13ba46dc051054a07d246cc1d70925235e19d8300879f03fc08b43cb879e01141e548d588f612a4469c25d0a15234612d850a919f04c40c548cd89ba0fe42ed85c18bd21702465c4b7095e0404081822e9193018c03680da918f137428985d90be717d42f948c580da02f2461c3890d3923061b183650021) (ReplayFast.packedGroup 6 0xcf41e64acb86a22b2a599c2bd05a928d603b8a349663036c06e808580260212597c44d15052cb6029811d008a0d52591c00716452cae109824896530f7c58ec47707fd1a4e58e83ae8cfb01041e9458f80e2036a26fc3b70d090e3e1c784de8a6314c42c782c88cf719f433d83b30d25280e25e83df14052c9e1d886b0964b07a4147466f876219ba179c3d3066e0bcc1894b2380160212590c205049124560298914963f023c1154b1d867a0f4a4f6c3730a0227b258dc20504952c661a288de840b080c1028010962f25cc1584b1581b6037c025811c96270924588c459097117e608a82b08a2717e42894a4f84d607f45274b0f8282081a586c47714892c2e097814c9613028c1cf4b0783fa0a041254b0583fa0a041244a7788ee100a266c529099909461128250919b23342ed849f14ed29c624d8a70887310e42704a3f947e27ea581c6b107661a1a312c6b1076a1892580c02b06352bfe0b4887e95fb1a041d986aa95f7011405e4af9896a092257bc20b00e20dda57ac1fd04fa0922579c62507761a1a578c6810776187a577c361002e0dda576c4bb03fa2bae26884b88c1f1a4c1da860e95d307f41284ae788da167230cc3b90762186233ec3b1076e19f226fc07709bd2b9625284a708612b8e0fe8ae189ae08c256fc3a7097117ae2f585b115511336266852294ab0b0452a4a8b951613f256ec4a90a152b6e2bb820a95b3094c0fe826b049500ce00a803289bf126426f49119222136a56bc14513f52b5613f824895a723041b94ad184b227e2567c5290941076e0ed81030511090e0518242959b0034004808495970d4c024499d80e2028c06f490784c624fc483899c8df7134c21d45f78df617da564c10100ca02f226fc4df0413176c2b785ad04112ade27a8ab69503167429a85db120a2a0426e4a8f888e2a3a21cc4390bb52b1e0048152958b12942854ac381f20ac2560c1ef037127e625d89f8957f010c08e4579848615e449d4abd889610ca55dc14b08051bee2ee893e8def18ac03c86a68ddf1bdc377850f0df52ae607c8048956f16742ed893e8b9f098c2e74a6d83a207d22d9c5b3041910d616e82d7086912862668526823703e408d420986de1284104454981de1522530c2b714c120d6536883494530cdc514496b838e25aa54fc475153d271602889c48fdf026c3f740ab81e202aa511c1d5144527be12b89ee82f3071c0bc4a9d864e25f249bc1c9126d0bae18f82ea87a304141e84a6580ca299252cc52b14b127a623889e8874704141d1441988322a72541c5291505272608289c8921314a448448cf83b2233a55ac0b507592ace1d584b7049d2ac61a28aaf83ba0122556c147032d2aae0fe822c955301dc51c4aa78a020dcc25784ee954b09c42924a5984ee2962551c00b000a054a200c3e10801284e509846094a7049c52943a380da0e8a550c3610755021e08280868bff0fac00842eb856e0c1417543d1867a0e941e842c388e60fb417c845e845305040a285fe844708a4111813309720b0c0084a9f830a06c254ec4ad094e12cc09981d302c50e2e1c5838d0d3d2a6e190830b0116260a54cc2a1047114ee29d84e0952f032c00f4a95824e000a549c3ff152312cc1bb4a8f87be0ffa150c2a705412a3612b80bc951715dc1064a8989ba24441044a87854a0472542c09510192a0e26684ea94770ec451d4a818936082221cc56f041910d621c84ad086929fe261851094fb0bec22f4a7b88f600bc18d491384c6244a53cc4af096e08d253bc56f040d29d60a2893a91f3133447c4a7388f2142a538ca3f040d1ed6538809501361ed2538c7c10fdf024c3f74a6f812a21022fcc28f0b1617e24fec25d13f929b60b68173105929ae0b4816710a529a622d845d0861299e25984b702752996080808e94c70dcc0424a61863e0c1417582c70b22168252fc423123920d641a81691061297602280410239296e24383e70861296626a852487470e8c0614a5784ae142a055c3990155295616184b894a707140ad4a51802e100a527c08f046927fe12989fe949b01cc03b86109497094c2854a4989a6148a0d9c2e503660b9a51bc39106e5126624c849b146d28ce26a8277146500d606e80db002600d2523c2fb063129161ef8a448b6b097423d802f03690e162da838480eb0ee403a8a38948b11241ff4a4388e60c62520c47d0a2528fe2e185728ae315c449d4a3d8bb615bc49d4a3b86b60dba51cc35907160dba51bc36f146b08242d9c5770b6528ce29585269463105425c45bf8b7e17da2d7c5af0a6928be0ec813102c528b60e9891c826f04dc09c84b8945706f42a74a2987a6289e01e8354944b05cc4424a2380a203f40244a2180a2287e07f8048943b07440f94a1b83a2066c50cc12b0315285e18383050f2d28563cf80990f09284e233847306012846029804b0f39283e1cc82ea941b005c0424a0b91ae28262398460940f01ac0614a0587d2280e26b84b894030cbc20482cc835306a40fbc04d006907c60fb803f03e11626482858893ff09ac0fe824893fb00bc07049fb87b20fe24fcc52d0a15021e02f80ba8107021c002808293ef0d841b949f5868a124a4f9c04f06a927c61b0837693df00bc05a80de93db12cc1ff49eb830a23ba4f4c3e108bd279e17d83a88b5f16bc1b749e583b60a224f1c4bd132d)) (q (ReplayFast.packedGroup 6 0x107c16687a50ad608943ca81cf01de152a610ca2d18221e2a60fc05113150bb618f82b705d9307602380430a1a143c1e987a096b7019c5ad4c1b80a2306604a8788982f1e6c5d18798835b042c290845b03593056600878c9827071c2a5416b86420c7c19183250f321e6c3d087a517462db40b5879092f706fc0e2879112f61e3a608c167181f1e4c606c2190f19302e10c878498131e14603ca650f0d301614b8792945725242e8c2a50f2517260b4878d0b9215ac2de832f0ba2101c517891d0f1e077c515879501e6300e3c28a3184321e4a2e8ca310ba13006109879297ff16f423f4bfd842a1e4a0b5c41d0f4610b40b5878c97f714844744bf9859a28c615a87968837106c5184bf78132027c05087b091df095447745fb80e601dc2fd47df97ee1f7c184879c97ef0c2c182879a94030ad45004bf586862fd24c4c4bd13112fd65c9842d001e0b525f9c3930ebd2fc61828bed17df169c2cf82ec97db0c141a64beb897608e43764bcd897a12ec5e68389028a1ae25f4c34305a92f9e5178a2d036d2f965a8886302ce22125a8c16d02e2212a477c8ef0206092251eca3d16a12f8e1ff814e90a305c40b68818909321244284be186b20e241b748d388f6234a5efc4b1096a10c2424c16d02e605c4424424d84a609325dcc4d307ce2ee25eec39106f12a465488a76976f13ec59fc445176d194612e8b3e8c0719441da8602957711e455d4bdb87ca052453b4bd1897a2f4249ac33f12692f661d288de97af25d42194bd5867a0d1422f4bd3828a18d60a0863497a306940a74bcf893e081a5e6c4bd097e051434c4b3f971e2cfa2dfc46d0b7d2f2e29f801e9793135c11a4bc787ce11820a8c185031205425e2c14513252f0e5198b6d14b12c4e12389c916252f062428460977f12fc4694bbd897e0ab61168231020e2d74047427184e20ab2043c3af010e0ea22dfc1470b7d2eee0c088ee977312142184bb7828a16fa5c1c48514b12db61a28b82956b0bec55a4875868a0cf44e74859820a2db2428c85102d2059c42c485190a205bc43a429b89ce0a6a5dac12913a5225e2278baf112d2b7e56f824e880b11dc2024bb383ba2e125a7c4af169d2ec60748550975f2ebc22184450d892ebe36384410d951fe605087f8975b058c10d8132975704bc4e94ba984b6037209bc137031502fe0818245017d1fa607487e88c5b24f43164ba781221e4a2c9c5930a892e9658a80fb01b52e8e19d82bb05a92e860eb897111b12e662388b98919b0cc424145ff85f60eba2dfc5bf092e17fa2dfc8cd09b90d3618f834c8a2b16fc28a43c3878600ea5cfc57712752e7621682e493e70c3c4f94a5788e6295a5cdc0f900a614da491c0fd1245282e15d8a0b07ce0b5209cc18b0272117a3d9c09b012a1eca5ccc3e108c11fe604a87f8972f095c125424183f609024ecc25513b12e564ed818515f1276e23a89da972710b4537496b81de25aa30cc02f1395183e30c860e972311ec55d4a9f84aa2a7a523c473148d15fe074857e971f07bc0f68048971b0ecc29a4a35955207ec51a4b8b80e624f25c4c4d3092214925c3c07912792e1602989389707075c510427b84f609e40244ac1804a2b025c0c461119e10ea5bfc4af096201ba215c42b097110de26b843696fb0d841b280c296f7018c06f4abf807e2afa5bcc0f901852dde07080dd00be283258dc01101622c6a5bac21d09712dae0fd8b6a96e7041406c4b7186c60dda5b7c0fd16b20472592c26316491a1e34f83b70d0d2db6085824a96d7098c1204b6983a2075c23043ff896a0ffa4eac00b13a91fce3f987b78f8a02543db47f38126026c3f94b6785820c024afc95f046117de1f085f68d630f043584891912205a44404b6583be058a542ca8510892d8e13182909137226c45b850f11752d8605783aa969b135c5ab84b894d72d34535884a82eb05040ba4b5f828224ea5aec23116b701a425c4b59807e00f41444b5783fe2d5a5a6c16f169917de2fb846096af08040084b55812a211a537c1e102c5201e537880690bf22040b3885e96a702cc1d74b51912a05a44424b4f896e08b241fc89b11220a3441f423f84c608fa5a6ca6b10e12d2e084822a960b13445474ab380c2018c25c4a8f840208b253fc0fd051128f60b9816d10e1264e51e893e8bef11d41f083ff08ea29fc23a825d097a17dc54789928bef0f8423a8465067e124c0a5814907c211d4232833f08fa010c2fb82ff002202cc1b483d3075517de21e89a9089a17da2a4c1270a9117de09e85f70d7d19a601280dc8ca7131c26e45f7898e13742ed856f1276194c33483c10bed29fe12e81b7036200944c049a984ba0f8423a818508c209bc53f80b5156609340f18521021626a253fc4bd07c211d40c2846108ca0cfc53f830105822c1253fc26f07c211d40c2846508c209740178abb0b6a0be40db81d7029207d40288011016203722fbc5f714fd2c160c2825d03fa2c145028935049109be0c289fe84db09b41374b49816a0eba319c1430c6529c62cf85a68507095c14180ad049517fe53883f887d30fa42ff4b47816a092a1c2c3850bb12d1626b8a4e968702d456c4947928e0d2a5a0c58d0a79163e051858e967f17e40244b3d8d5e0ec434e44a18a52128459b83cc967700ac0704b39828e07a40ca4b378a5224241a284a0966b) (ReplayFast.packedGroup 6 0x29e071878501da016401c854f0b0224942a9857f04ca029c3c4828b018a046220dc0e30f0a03b402c80390a9e16044928553135608f44cc80c50afe0a2c08c8788857307643c78c1d12d501be3ca80a302fa1e640718785007610f403781e105720c7419081ad00910ae6071817d014610f40378425080e1e14076879900720034002803b0d9e153c2a885810b360e0c3d08345059a0ae43cd8c2b0a1a2ec41ea406f96fe2f7c21884b300dd0cae19a879c85e301ac03681cc82fb038c3c2803902fa0c741a0833b066a1e843cd879d01ea15442d58bed0f2d05f60718785142a025416b82db0f121e743d1816b02fa05cc3c8417d81c61e1401c800d05e2074c0ea81d10f1a1e543c780f302fa152a178c0e30f0a00ec177cc1b009105f62ae88e514a5038e071817d0f4a07843c681d717f105f617880e300d2019c01c86cf06561e440e9878d02fa0bbc0b687a3083610843cc441b865e2492177c17d05e200e4177892482fb01943c380e306561e440ea879503a21e3c11e81d30f1a049c01c817c865705a460742f181c6011c032878701ca03bc3c487951446077c3c8812382d21e32071c0e317fa1e52071c0650f0e00e4077812301c60c741a18345067e15443cc87a10f36168c1cc897c81c7048c518878d00d2019c36782f10836038a0bec92d02f90bc609180650f0e28c43c6806900ce003419582f1085e1e6a178c00d0246109c5f4879900ca1e1c01c80ef14621e340338069065615442d182b900761b3c17883950a3e12e422c842a8a3f14741ea4427824601943c3803901de28c43c6800d00ce01a419585510b461e8428f879b07320bc415c84268a3f1e1c217c45b085715243c7432b86561e84196842797d21e62195c6cf17d21e6419583270f350cae249845702a3147425c41238f4a26940328787007203bc518878d05de15442d1854f0b7a048c3d081510822102c3cc87a317460b643cd879d07322fba0a8c50f00722332091c2ef001a268c3cc879314621e3420880650f0e00e4077854f0abe01a403380050d9e0874529815b09721e3c09181690f161e441f0815114350bbe197832b182d0736213842f097106b65088c18807306b43d281cd0f3200e401d86cf04020bbc2428487015601a41b4878507aa300a177c0390376089e0058162835b073c0d68794839b00e46118039001a073c61287a4835b300401c40ab884a10aa01cc78d038a1e3c0e587950a3e091411381cd0f4a00ec01c87a10a4206b41b483d480731e340e2878f039a1e9422d879b03961e5428f82450f0e08ec4bd879d007201641cc80ab0aae168c50b82ee8a3f1e340df8791007606ec11381cb0f2a288c3c48049038a1e3c0e687a500161b3c48081ef13ca080428f80691725089e3c681c50f1e06fc3c881cb0f2a07343d281bb00761b3c5888c0712460a241008789052e11645ae8227174e1e12603c1cd0f4a0cfc3cd83450f4225ec3ce81c50f1e072c3ca8059047609143c383990156155c2d18bef85d61e5a588c1cd09161e924bdc1cd0f4a00ec19c897a8a3f147c588441781ee08543ca437f81ea03c4604434d86461b3c2a385a506960d3418182bb0676235c16a837f082e00145d8c36916990dfe01d837f011e1e123efc32506921e6c3ef834d056e2fba54ac00f05aa2e8c3cd831d0f2e285c15b8bef06952a1e0eb804903ea0d145194a2b8f2a03cc3c280ef180d089601d808e84470cf451587a5150e1e243cc8797069200ec36782e3044a101c208878d145a074c4ba8419003228bc0b1800b001e306c61382230f09089615a8321059a02542cd87930f0a08943c68215039a2ec43ca4a87807601445434a2b8f321e5c1a481d705c62a545158788952b1b3c54a80950f0a256c002800d00d210545a64a95856a0c8422d899f0f1e1e5407481c7124a02543c28c2112b61e3402c8a9496eb08040348b74869b0d243cd87df069924e60eb893897f305a43c84a87950e1e4a4d7cbf901ee03ac3ca8789180a26ba5fcc1c9065e2fe42a7855f07061e1461089370f192fe601d83830f0a023c4d2c20100d230445018aa30f1505ee0e4817a92cb101c4b2878d03a607d40f9825917ce11e422782370f25259601d84110f4a0d142c1c1d7009112062af8a528077160c01d8799134a1e3416d80e382da1e8a01dcc310f3a26943c680e3008a010c1908c0d0f0a041c08087950f0e072c2a5803b0a8e15ac4b285a5069612043d28bf9080e124c28687970fbe30ae22d8c2a986330c43d182dd0b0530c64d2816d0f1930be22d878e985b108c0b14c0d812a1e2407f8c0387061e825c9c0950f0926966018481012a1e943c489a501fe04a43d08b9318170e0c3cc49a58f1605c40b787a3134a1e42240c4810b071e7c50a80a101f61e22240c481185a1e22240c0950f0a1e4c606858309021e8c04a878501c6041c3ca81cf0a9e16f408487a10a1e23342088c0a985b12043d180fb01fe1e143d0838318170b6c3cc448189021e4a2c1c3310b061e840848a14890305b43c684811815160e19783250f320b5c3ce4481812a1e2407e8795039e03fc3d0850f066203e43c380e3007615444b285830902101c5178c2b92d61e3a4d2c03d0086107c4d981f5145e09644d24c29833607ca613c3a1142530962168be8984730043ca4225864229943c38c21080e))) (q (q (ReplayFast.packedGroup 6 0x125e0a2849684e314ac129827089fb0b1c2c9801e892f175427e85c30aee2f3c1fc43d787ae125c52084608abb05ac25985fe8aaf048c219410b821614842a5c34507a5152618d830089470f6426584a280630f840b584770166291c00a81a1006110fe21f84c5126100de02580368a730ccc180451f8652283a288c045144d143606e801301b5120e00b801501bd11fe02f80bc885f017c07c80bc88571ac4361442788e629f2212c00f03160774161442187de05aa20dc41b02de059c416441b903a05a440c441794020cbc29c43d588ea061412a81b686ff2ba45468248869b0034004807e865701dc0398612864f0cf450f431d80e618aa177c80501261f5a165c37707250ae60828b348517096c070426783fa281a132c4af096e08ba112ca6f08c1086e26881eb94ca08ba0e2c479080506fe23889b4835b042c1e9417b88ea0614232416b85f626da018c031009e23fa0adcb270d3d0566015831882af095c48b41278d621442091c4b5095a08b208dca6515d103a619180f70a8d038e04187b4814f096c158408b89260cfc232405784ae015a037c04d033a287202bc02b163500ee17a803988e6273a000c0390f0a306400080510f2200ec0e08795037e305201dc0390f0a000460d803b00de0d24000816b00ad00ee01d878d18021e5401d878d00721e140798001007e152c2b5806f04ca1e443cb817302de1e8c3c58a5f123a1e64203817c80df00e43c281ad000100ee01c8785000202543c4805117f100060008123000201bc0dd808b0f3a05cc3d180a700761e62053c4230596046c3d0403b8f2601bc0f081df008e00ec071821904361e243c283830f4223a44d6811c8117022c000406f800201bc3ce808b82e6022a037c06f0f4605cc000406f800201bc3cc8321014e101c20f87a5038605bc3c585c908fd029e000891d02de1e2a037c42302b100063c882670f4601bc053879d00021e340e9842302b50006053879d0f2200ec0938001064a160c3d2400182f603a43c781c50f2200040ab417b8f261e444d38a2a824f03a43c78127038a1e4c3c8806f008e0c741a083430f421e940bd841701ea1e120bdc54f0ace05ea074c16703d5029e3c88267011501be133808b00de00ec05389790f1d029e3cc80010f3a03a43cd896f0b32157c0538a530f19029e0bb80e900de099c3d1803b0832029c23340e98f321e74190806f007625d43c680e905161e3c0fa898103aa1e943ca8a2b04490a2e01d897881d301bc01d89750f1a1e6400080e90f4a30bc1908793052e1e545158c130aba294a074c32102ce1e2c3c982a5052e1e243ca80e903b21e3c112cc130aba24da037c04703e6011c03781a70f16059c112406f808e07d436782a10f250006145878d000226043d284110f32099c3d1800113021e9416c8797080e2e8c3ef879c80030a2c3c6800113661e94208879904ce1e8c16d879f014201ba000c28b0f1a101c13387a3007607b4045879d05721e64000878f038a0b2c3d0834100910b2e3cb82db0f3e0dfc1a64001800200ec0cd897900320b3c54a80108573099c145878d01161e740c687a30642259415c878f0336059c3c542b98f4207140938c050f2a03dc2b1428b880e099c3d18a2f0f1e00ec15c87a503a601241458799135e25943d042b983a626cc0fa825908ea2f9a145c1d302b60caa133c16d0f1a09963c981d301c6236c3c442278266058a112c78d14621e143c988db183107ae3c8878b03b30744614417b83e606340bd417d864223720adca2d0f1605640b887a282b32a54616411b86820b5415982bb0f2e1e6c18f8bf081c71e4c10c8b9281670f84201408b81161e8a053c1e10091022e16e879f000200ec1c3808f142901be2e8878880730004112400380aa24e2000c6cf02fa1e64037878700d601b4000832f065a0c9c3d287a10f36115c25c851d07a10006071878501161e3405387a100de1e1c00080e701e61e243ca800302d21e44510829d14b9000e01f804711d2237c13c80b3023500060be87990072249400082cb01161e3402c81590005000601c854b0aba15ac045878d02fa00043cc415782ae294a045c0a70f42022c01c81d30f22038c3c281df0f2a03cc2a885a303b2153c2c080470076056c3c4828d01e60f54286826683b301bc3c3817d0f320e541d28a9d0f35056e045803901c61e140ef879501e615442d18047014e1e84037878702fa1e640f588df0f360e5454e408b83b2029c3d0806f0f0e05f43cc80e30f0a00e4005808b012a1e240f5879b02b61792111c34517f507ae19e8bd883b3029c3d080e30f0a1e744c28c1882b7101c0b140a781c61e140be8c0a80df01bc3c68bf9014e1e9407187850076075c17780a70f4a038c3c2817d0f320d1460140a782fa1e64197806f0f1a1044071878501da00e42a785510abe166c000c15b00020b32037c0a700de07640ef81d30f1e1e5420d879080df01bc11340a782fa1e64071878500760cbc19087a50f3a07845c28c1880df3004203879500de1e8c20f817d0f321e9419780e30f0a03b401c803b0a9e15442c0859b07061e8415c80a70f22261c3ce896f04461e6a053c0e30f0a101c3ca806f0f46107c3d2817d0f320cbc07680390a9e160415c85bd0016106c3c780a70476062c0c6848302fa1e6419780e30f0a03b401c826303d5) (ReplayFast.packedGroup 6 0xbfe05a836705fe0eba57cca5d11d110961f6842515f12c4601f80410925187615d82cf0b05185630e8697076a1852584c41f08c12c1e022858295f30be44db4ae9867a118a349c693075520261558ba88d13210c04a88088c6318c431d846f0d1111a62348ad095b711b436347b985f226823cbc797013602543dc4a3987be28e2455ca650455103644080990ff9102e56d840b081a22aa56dc87b0812221a568c08b08c121ce4ca8460909b21340b3816910a92136439816f10992b0601f8043022d172e2e58116922f11dc48b461d87720ec430e43c18d820f043574abd80fa27c2310c621076a1ab2063cb6b018e24f2557cba3062528ee5488bdb0296165a4baca3b00e225d21c4c3890d491a6634c83b10d55187e35583b50c3d2ab65d182e09377043c311492d87ba24b44b247d99012024c3ec455783a6155a334c2590cd1251612a894487c70f8c58e4237848a2c4a10dc2370435145627a85148a67070c29949b588ee26d22b8c0eb13750446075811089f313e42b845f788ea17da554c46d167107de2808503036106960d281f6953b01e45f04a958d3a0ee43114a93802e0de2546c07f0b2d216608481070a4d19fe05b867f075a12dc42c467f816e0eba30dcb73079900ce01981b08c1b11ec48b43bb877618341d9861a87770eec1da867e8b7b09742de452397d2268c2914a7d973226842458300947f28bc51f4a7589aa237c5194a73802a005c0704a6d8086249252fc0710b2d137e26f869c94832c7447d8a39895a12d425984bd0ace01740478043020e28e251fc16303a606c24bfc03f008e0d52222c445087a06fa14ac29512fd0896517822494730f940b1812294630e243354033806606d2515c265044d289e180800f031504e609c84628cfb00f433e4a258ad6304a50fc4d7045a08bc0b0808d0091287625f83610971286e25f88c11699285e168836b03992856142804887d309f413f804886eb12cc1f48374942702544024a1186c60dca507c1b10fd206d2505c05f01812806519834514b1111622286b68aaf135c0ea81d70aad162649d858912990bf617e83a893e707f412b8b07050227b65328234886f057c21b44918922123c02449e580ba08c24d9c275009126be12a8b94935b09744d5c02f01b9269e2438489009126962438a5b0676273a097c1b5025e1fa23efc0730fbd209e25f88d08ff3107c20a8bbc8fd702b45c747d38ff2209c04c87ea8f9b1f340b787d2933f1ffc0b787f682f305e406f49998a4e2c64292428384ae07f41408283168e12823e3c2fb0f8d259612e8964931f263c0d8498394ca2e922d9c5b3155126065cf85c492fb11ec475497b805e27f453d86191736037a4bcc47b15a125d612e802f0c32037c1748b0892df0f9c5c0496b88e62f023e3c4730f8d259623d802f036d25160c28af902f524e622e824e926f29441bb493180260dda2a1c543048a17fa2a1c47305f605ac23183e7133d02fe4f38ab509660bec0b580bf075906462428a488303060401781910582272a0c8c2570f0e00441228b7a82f32de407041258322049400e854302f124b60288a6c924b2d6c04745af856a0b1a1acc3590b5d22ee4528881082222ea491c47508c1244612c885188ea142a3e7c7cf02ce1f2a418c0a1083520ae428882b02ce20c2480c4f717190f7612e802f08f606e21edc3db07b919a608a8668848f07f44f541378972091c09b41dd88be11940ee813691f711dc5494817889a0e444f684ea86ff12bc1c888fa81b7140c06d4267874a030e133837f01851aa642087ad0192205a33cc3890d51191632281e90cf1239e0f486428b2f23041bb457d856a0cbe19785968aa703bc4b5823d0afa154c054436986d20d9c00842f185a20bc400848e5864a0d3a409c44d037d1e7e1f0879f0b05128e0a28adb09451fc60bd833f13b51fa600a81528417082c32e47e789aa12e2073c47507de060c23040e581ca03b407380f3102503963f380e501de1fc23f3c7e90fcd17c612a81850be11e763ce868491bf256c11a4533864a14ca46ec4b1096a10ca318c46d08d618c246dc14514ea110451f48cd827a24ea3cac4b306c20d8c3ca482d86ca01fa40cc373096629da3facb6913791f7e488893c8f8f12144e744c5898a110c26e429184c60a423d2c33f06010a461488945127d1e8e0b18a2f03a606ba30bc07700e6185a3d0c64d08d6197a3cfc489139d0c7e183831f13051e761dd86228f3720243fb83f510011e663e381730f7d1e5e3e380930fe9072e25a8566838f072c0e3886e8b9f04f42e740c7818e2d8a3cac4851425166e1f3859a8bf3096c2fc4793888a2f123c8c33b14151e3e12d8ac08f1b05a4512478b860a0bb23c4c0fb12650cce19989f2885f03342174217802e085a3c3c25716351e161008b5c8d9f133c55e46b188da2ab234fc45f08ca0d0c55742b9874a0ae22a7c01711cd0ca6194830505d629c41a5453181e6153a1f4c07d00f60fa21eec3d907ba14c2309c3f1089d17961c889f68acb03fc2b245d5811e01740348374870b0e1426d45d188f62efa2e4c3df14ed16f625e8a728b4717042d683f909f628e217bc2f70631166e24289cf08ce11d4467458388ca117c0ee84928b03014408e413b831204ea105c1fb0415159e117823103be089a2afc82f012a1ff2059c4710165)) (q (ReplayFast.packedGroup 6 0x52c0a480109377134411c46798cf21b0a055c1e1175a083c05543fb87f62a8a309c5410b2215ac15a817d0592101c309464d8a020c6a24fc9bb0ce10eb61d682fb0c3229221ebc49f0c9a0f5a126c9a1049a28620aeca2f02ba08923e0c0830f812c2607e80ff159d1fce5fb87f2906320c442641a7834e07c24b8c04712e125262c0804312912bf60ea89088f671ecc0b9879695e301244c580fd04c9156e5e5855a93cb0d3403f8b5713c909460fe8a6504a12b7619c849289b7135413b84db146522ae25788aa95ab0dc41704ac790f60cb444145e3888a178a223c44709d92ade0f4863a956b13542974a9f8722242a54ecb6514de2422544c9d7037109265178b6504910f9623c83e50292100a542c4b315762302540c4bb0a52234a53ac3b91539293609e80b2949311dc1f080b305f62c62515c3e115a1287e1b084bf15de2c2a34fc3e1084d0cee19d869e849704a411241eb83fa07ac125494587ce233c584452d8a5a251415740798c5201e4352466f89ae19ba4b7c8cb16f9257e242896e923f257c48f891d045e27ce021808e93cf12dc1b949dd89a212ec515822a928b2cac4a247cb8f961f260b487c89307179c4c1421b83fa09ac10d8ad892f70d345b8496b94020f345194961879228ca4a2cb05163d1a4e5328692928300ac52342c588e6187417c82c491af134425d88ab896612dc156486585f21862416c1fd13b1205e12a8ad48e5f07f414089d88c8f13d439781470c8d1fe61b086928c6311cc4f382fb0c611f7e25f81fd04d627fc56c80ad01622c7c51784d707ce2ce23d0c2f5027119be4b08ae08cd719bc335479f80522cd23c9c26b15551e3e1b9882d06f11a6e2818b148a7715bc2bd853a8077269c01d46318d36117a2a5c2f9002110ee1d682570c6212cc2a543ad88e6095c1d68add0c610eb605a83ac886710ec16d84328c3b0b4430e478780fa2cea247c3c7091e2922346c2dd14f50b0e1618a090312004233fc9a70c4518c617d8b488c4711cc504845f030e1a322a5c2fb084e2ad433f854a8bff0174598458f801e2b1a29dc93d0b1e090224ac4950f0d131e0a78236892b062459040bf85f605ec4a284b3017d0bce17d847306c227742ff810505e50ed635783b50c45080e059878f15e21114263862700e6125209dc2030275131e3c782370166131c33981fd088a02cc3188a9f13b20e3429d44c781661e3c2228627098e13742ed856f1716197a31ac4c70c69031e2ed85e10ade15ec2c580c68f1f22ac59f46c588d62cfa348c3e71699198e1ca88d68c9b05dc11f46358c520e343ef8662892b2a0424a849d151118b603b85b282770fbc09d459b84ba25ea126c4710499150e100886489870f9c4b5437f86fe205a21fc201143d0f5626b87f8851709dc53a426d89aa27ca05fc543017d0936023879e846f09345c1824d04da02cc222823709b2113c1458bc308ea126452c81d70a5609dc5008a330ca204241c9838b15090a2e126826d14b2075c51981f311da09340598445046e096c1368a5903ae07cc0268055022a28cc26c839516860a2c06e83a507aa0db403884d9089e0b9c1c384e10bb61b142b781410c590f56227839305cd09b6126823704ee14ac2fc8a59014e044c2454237849a296411b80b304da09bc59f87a1090a05140fd843f0b3508de0598941049a02cc11b80b30c622bc432f863509f108de5198a5909aa136412989ff15b208dc25f838d010629341c986f4849b11141ea824d167e11ac34843d5849a02cc364424d849a09b43c9865a84db02cc35b424d8c9a130c23a8a9f07aa1e3c014824d04da1fc425a8995016227aa326c0b315fa2adc59f846b0c992ade5788aad156d2bf613784c2935f05ec3f883008c9b1e4c32647eb889e0b8a126c185128a09344d7833f0fd5130e26180b3128318c459f44c381661b24222893f0bb615bc26184f5016618ec5ae863116be250432b8b4315f92d760598445127e176c27a863115e21672573ca4d0bf62b9c2ed41e383c60ac25adc36116992d2e0a088528a7709840f2853a93db07f44f6824a94c3298451f4b4787a606b45a54b39924a08ba2fac0470be9072e25981ca966b001403e81788187096c14b82a51752038403d80c2965703ec1154a8f86f201f456944db951e256c115415d82ba2b4224cc52b104d082603c84990412136a593c479097a23aa0a8c2fb084e05ac0c1801106d20ebc4f3806b02a12c6e17d84270b060ce41894a61945e05744c74a15945e2caa432c4d510c90e16263838491e32b2c18d48e7883e2e7231cc38d0c7121a62428b9890cf0a1c50a4865850e023411a46fb92fe26f216fc39305bd1b16434886514c2219a33bc8e70ced1a3617a80488a332e8c5f48462891712342458048834b00540d2419189a612140c885250a3223c213cc52b04f22e222cdc68d08d61b1228cc48507ce0b4c19e859b0df50eb617d85ff075a12cc28c84268fdb11ac32646438fda190a1b3c3670d6d2b560c28ad4907f06b441f4b1988ca117c2468a189627118423183ed06011fb6237868e8f671ecc3df80930fd92ab635b88ab88d61a12356c8ab0495104e1ec84128d370d142c145fd955a0c4a2aec1770ab90ec635683b10d35043e08785fc8d6713d427b86b295ab093c56a847e95b70bd41a3446d95b6190a1b3c46d0c6d) (q (ReplayFast.packedGroup 6 0x522056c479097a26fc08a81130b6a05fc30c853714f5028e4d480be80672da4019406f847222aa02bc263005e015c2c3856f0af624f44ce824080af2d8c4a6810d03ca26ac1ee80a30b9d015615b83090a3e2d0400f403b800e26e201cc9df163900161ca83ca8003001412989ff031207f4000824904de00e425e83e108e2142c295803b095e01543188237029a005c5778b4304a607f413586ad04a6142c10d82a9043a0e2c1c9832b0f6d015601c847107c2100c02b89ff0312000401c825308e212f428581fd0492061c1378ad912a6053400b8055063206fc3268ac905ba2e6c3f9405793fe0624000800500720f841298471097a142c29581fd049209bc56c823713aa015405e814b160d0156135825303fa015415486ac8077094c0fe824904d62cac3c94039800a1114129800104de09ac10d844f029e08dc01c872d10c6231c2958ab7088a12bc256863107960f04436403984de2f4a002c00104de086c00284bd175e113c01bc14f00321cb2002c25313fe06240fe8001049209bc56c826b043600145958a65095e12b426a80370a160a84154803916860f2c215803b08060156539814c80772ebc227814f112e22240b2886c807300ec5d7844f029e00e458d83cb08562f4c436403b8806053400b893707260e2c37b87b680732bcc3218baf089e053c3638647092d00de135800104a627fc0c481fd0492001459584d5095e2b64137821b0a0211c422a87b9007200dc1d48565162e0f4a01cc21b168600de0a7844f175e1b1c1e5842b028a21b2002c26b04a607f4356400193fe061c1378ad904d6094c10d8037000a000428284bf09fe12f44e787b9029e121c4d3823700720ac42fc88ee807301bc011c055062d000613784d707ce00142228037000227fc0c481fd15b209ac12984b900da008c0a7823708e600e446389ed14ca07ac20f82a9007602f401e831912421e5a01dc03908e601b40568159134e00444608027159a0382011c4d704d6094c4f481bf083e27b2002c21b17060004359803707ce135c4ff818903fa09bc56c826b04a6001428084ff139e12e40118071085e00ec06783190c862c0c02b8b77016602e202bc07d118100ee26b8ac9010608d41b888e680472b640fe84d7000a00dc28089cf04362e0c000826f04d6008c5648235083e06fc114402395b207f41f384d709fe12e403680370a02273c4ff818904a6086c05689a7022a0384011804f0022230415e839305c1001600083e709ae27fc0c3818903fa09bc56c826b04a61ee4002843d007612e4525806d118a114c5a2843105e2285c169807d00ad00ee10d826f006e001421e81bf0032053c129826b15b21ee400089ff0a0a1c844e789a70076017c2178b450e22086404a86fe807712fc37386f70bf2045403780e0800b094c1358ad904de1ee401b800107ce135c4ff818903fa086c01d8ac9017a11fc4628235000a003425c8a1b0a0a1bdc4e7841f0df100ee129826b15b209bc3dc803707ce00ec23980390cfe17e40138003062d00ee5c1821b04a609ac56c826f0f7200044ff803b08a6142c41384bd016d00ee5c1821b006e00041f384d713fe061c0c481fd04de094c4f489cf016e141425c83cb118201f41bc803b00af012408a802301c100ee1698a5b05ba0d1a01bc0011706135c4ff818704de2b6413582530436115401b80570a161ee425f84bd0092053c01d89a5046e10f405b4057800207f41f384d709fe12e456c806d00ae27fc52a8b8307a2115417480a304de086c35f8357088a0c1c1e0823b071a0dc4522814f17a621aa183c3b50656230c27085db0b5a16e41b7839f0d2908ee1da836b07820de41c384e10bb616e41ce86ae84530ed4359831d08da02e600c8a8a80af2b640fe83e709ae13fc25c806d13fe062452a80111706061c137803708b611540008253043602b43118049134a10f41b587df055229cc11b80b30c862c0c3598056816f1acc321867b00af125c363403793fe2e0c22a800107ce135c0c481fd04de2b641358253007a010401b84ff097229545b388c500ae125408a80e10f0e238201bc9ff08b62b6413582530436142c25f80b70a9a00da05bc04104a617e408a806f00aa03845668548806f12f40a784bf007a11fc3078037088a02dc398872b0e461b9c2878616816f00dc25e84bf045202dc27a893f15ce1bba05bc1450cf208243524037897a053c25f86f7006d00061f384d703fa09bc56c821b1686287400082fb074e280c25c814f04061bdc04180378dce00660a2863c8003135c56c80b9016e000452781fd13fe06241b48b43139212a41f38a1d04de09ac129821b0476020c0f580190a020a9c15489cf07260e2c216832b0fc21f143ed87d50fba0cb42bf401987ce2494041850b118e11c40a78307006e0062183c3930fe5000656c80b709ae07f41f38a1d168627fc0c3826f04d6094c10d83a9140612e428284ff029e273c43a89a7010623bc158806f130e0c5c10186f70dce1bc437980010c7a0c1c31948ef810614140288bb313ae0c5c10186f70dce05bc37547b992da2b0a31ec1410c79133e12d84bd0a56265a05fc3e1172212f412a80bf030a276c0bd87b91642081449a89eb11de23143484447899e111a595c253156d2bee09e8236956f07f450a89ec94932adc339414b9236275457d83008293) (ReplayFast.packedGroup 6 0x153c219884b08b60494437406b821a054404d87d10abe04440808815020e21dc0218013110603ac02e81fd03fe01fc062804b00c321bc0e3823d04d208f4054855312520f0a025c18b033a0684535401f81a212c4030882f003e1eac02580c501361f4400989e4803f04dc441816510fe0c8c0b5834b0b4e14fc00f80bb0fa20184417806b007a031406480f48177059443f81371106018441783230196056a030c0610fa2034404981750ff9018601e803f0082275c3d580d1096212dc0b2887f0e6e018405d8179025a153c1598153029a0fc40c688790616271c2c982c882f3014453540bb80a2005c535406b826e034425b83ab00960314068803d00d607f405d417580ce2552025c04b0f56059443f813711060c8c0adc87902b30c2c4a3899a8223157c033808e8097059443f813711060c8c068804d009621c44178159044221dc14681c1022206542ac41598096157a09bc15b10f204dc40a803d007e01044eb87ab02ca21fc1858a2110e2034425a84b1096e1cdc49287fd012603b43e8853311da0184443822310ee07040ac818d0326063c425886f025a153c47982ff031505660b2887f061614cc44380d1096200f425a8737124a1ff454d831f10f621f45d1841d0f1904de01e803f0082275c3d5816510fe0c2c5108871026e008429e858d11da0ae41ca8158826f034425a84b1096e00fc39b818d031e04da0acc2eb10f904de09b886e8287268c20e82e681a30344440803d081a027c0a140f588fe2052068c1750f56034443d80f5008200fc0ac882f144205e4535882f02ca21fc1908947008200fc51088710042007c0c6818f018a21bc08c8a1904e223a20bcc17502d61eaa0bac0f5009605460a8882e81a30b6c06887ab009a28f2068c737008203d443c816510fe0c2c0ba887100a203442f6888702f22ccc28e88d882f303d4214867d0a4208b2068c82f0b4e14fc0c080d082eb0b6c3c6416b82ca05d443f4159821a056207ac88301ea05e443e816b10e201440ad416b838606f40b58886830300f40cc417982ca21fc19181790b4e167c0c041998bce157a0c0c16510fe1e2c43c40f582ca21fc441832301ea1eac025817902ca21fc19185a50bde061c2af417982ca0d3c43f40f582ca21fc441832303021ff407a854702f106060b2887f11060c8c0c081958bde061e53288148303059443f81798b4a0d2c0bac30b10f105ae22d886e82cb014c0adc82f02b300f40a541518abe026c4ae87d08297157c04d81438bce1f42070c81514ca1ff2068ca970fa102de37c850a80af02dc59e86c101c2034421e814b09be11cc0a8805709f619c435b8b2504c6050c2c385850b8215ec2f983d707f1052e26f82fb02a2015c34f89a108fa05dc33881e9164a098c2c385130af6126c11f40e189be2a5421d865a81a32a5426f843b0cb605d402b81e9037e05942c486c0816f02dc54a84df00ae063459e843b087a05440f88425037e0bec4a0814f01c210840988848816f02dc068414789aa237c56740d181a212f426f8a950d7e14a452b865b07c2137c0a8805709f605045af85730ad22cf40b58177032a07a433840d180ae13ec068814b02b61ae40ac8147130227ea0a5c6b709762a5426f852914ae052c02b40d189be015c54a8179028e06041d886cb097614a40c3893b0ae615a44638a47003603442ae86b0830f2a5426f83b1087619620c0c4df152a060432d843b05021214484815a8303015c0a3893b0ae615a426f81510f8e130c3358177155105e626f86990f8e1ad20bac1510ce102de26f830302a2015c54a80c5028202dc335843b0c9224ec2bb85e11462138205bc14109f607a405b84dd098a126c58785730ac215a40ba81950332156c52940b78282176c2f0856f016d05460a884de82cb015c0c68bd282a305940a88445030e2a5459e843b030224fc2ed856f02f105960b28b3d030e015c0c68a9508760bec12641658b9205920c3c165152a2cf42958279091e14ac4b0827714b228cc0248903004e17e41d28003062906065db86ba82f3015c27d8b3f16be195a0b2c16502a22edc35b4165952a2cf421d865b152a133c360815100ae1af4221893f0bb615bc5af4159952a1a1c21d865c82a32a5412d815113f21afa0a8c47309bd052e0a384fb13f617142bb80ad9276196a02bc14b02a2056c02b8a9509be18dc0568bb70d31054654a84df0c6e00bc523414b8c6e137c4bc805780ae137a06fc0df02ee090a036c0b5048d015e02b806d0d7d0526253842680db18dc5db8a9500da1ada07cc4450d7d03861b48b53002102fe086853a80af18dc59e84bb152a097426f806d00ae02d44f789ab09a207f4496824f0b1e2a8c24181810a9d015e54a84df1502015a05ecb09023902e608482be80af2a5412e86710cb6015c36040b7841a162c04d829280db097405c80ad04ba11e425e83e1118e01b405b8ab3017a17dc28b8460817b01b405b84bd07c22acc056807b04ba231c23c80e1033626ec0df84e3161a1a34125838b112101b605f825d005e037c07c83e1172212f446389a9015a02f4297815102f2281c03687e6817b097401780df097a0f8405e806d00d62baa070c0ad125902fe056861908f2003400483e30582245408e868d0086298c2cd40bd815a052449640ad84ba02b405cc9fd1356017c05bc0b310ca))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc1e483c70492136429582030b1e2e3c15881d101c20e4c0a182e081c312fc48840278492131c51983c914b20384245402384b628cc1e483c7004e008c2958475158a122c13d8524804728cc0118249098d009e51980230492009c23a84c6804f28cc29581150492008c01380a70a422344253845f057219a4263402783de131a011c25b07920f1c295814905f611cc246810b009217e40138022849312f4295824908e22342126c1f9040d0926124832b088a092426c838b016604f421c424981660d845778b27097a1354585424789aa0a1c4b485268487095c24a42418a4e266430d423f850e150c0a3423b896e07e457b4229888a194a0a4c149118d076610684fb0ae6170c0ec42238caa28d434b40df81be2a42110cb310105087622286f6841f29dc22740318f8e00c422742098dea02643704205808609d448e822a83b3110456b406b80e201aa0e8cac1130900ce0c280a30065072e039820c838f01dc34e40ff81ba2a8407f87f88383107c537419589660d941b08363032a26bc08b80108377136403041b188ea01820d4c0470f4100ae2398313063600ac2a5419f84e626ca0cecb8f0331066e4ac83dc825f04bc0d8419992ae06e20cac00f08ea0fbc0c18186832700441028bba831f20dc42183f5103d062e51f829b0469061e23087a508c906064458899051a20e20bcc6ed0a1505d609487e882d70d044d1844b0bbd0276426809d02b105965518a0c82b724f432d41598f9e05bc3e4415183ae2bf20a5cb09126504de22688f8825b07a431b410f821e18ba019c3e1124628ac588803281af035c4f1412584ba2142051c72f0145047612c8916822f09743cf40ef895a03ba088c3eb086d03d65948a4081df129c0e540ed841e2852075c3ed0c3903a6526893a81030fa4416407f8b5a16e40404021890a134c010807e81c311cc47e804f148d00261f0847100122aec53e80b314322c64023830081bf29dc11c8a3881ab1a7402b862c81a7034c06f84bf09a614ac29280a701aa25f44fb896d0799037e089811511d209e402440d581aa121447440d5897e0dd406984990a56029c1bc807d15a606a40078ba9020a2d6c1e640d393ee0f2a068caed050207f453c8069028d033e22481be819712bc25b8365123d03262378534817705140a0863e81530ee4104407f84f202a2018c3ad0061017e009805f019e01fa054c3df08e221a450c840281030d6c4ba406b84ba00bc06f896480cb098c2f14061829e018431d823900c9018631b80610b7e1114030406583e229245a5406183e219dc0a780190472214a02cc44f036501561c9838b0ef9012e3fb8095103d00862958aa4803f00fc0eb8bd6803b0c840ac4003803a20bc025802110fe0074417801f0006045c1e780fb11061ff416b838310f5000e010887f10f20b5c43d82b505ba221400e882f003e1e344388b51129226c402a81d9022621dc40a81c70006033444387d1082e024c07b87fd00b2220a02ac87b004221fc00e882f129226c40898877000603bc443840b039e0cba010c05510f60074417801f0042045c07d87fd01fe0e0c441402180aa008400e882f003e1cdc06980d50fa2024c04f87fd110203ec08e8061115614b4165406181aa0d244e2829f05c60ff4535405981f6256c03484db0d260f2a02ac021003a20bc02a87d101a6007c02c80fb022d0166010801d105e01543e880d3081a0b6c51e892f17c9015643c801d105e024c3fe895514ca003440a805513462e8c5f4888310fa221c1cc830505d629c42f64055803a20bc04987fd12aa007c169843f13160fa4142827316dd0086010887880972204206809f0bae1f42010c7ab0042007441789b100aa252400e882f05460aac0c689c70a7a21dc025873700b2071c0cf850a80b321dc2a380f301de038202ac01d105e26c443b804b003e0154062899b0a7a16340f9896d037607442a380e901e603bc441878b0ffa205443e806504cd015600e882f003e172a010c7ab10e200842c888710f560154010c30b0a8216842d480210bda063c443886f08b60bb443e405590e20c2c00e882f0ad61e340b98a6b02de01543e8801700b2018443d85d705b61032030c7d1003a20bc15a8321059a16bc16484cb06da0f6404085d70b4603343fe85c7102a03b4299841280b31f4402c805d00be1ff4206881501da14cc16d887b056a0c8416685af0592132c1ed84130b46171a02ac01d105e027c04988810ffa015416d887a80ab0ad416483f115462552025c3250646221c5b68882803b043404d80a10abe1f444408151110600740258a650cde20545d1887910fa0b5c1cc832910fd012e00e810d014222040a8888301361f442af805d10f601ac40a80a90096020c1b68aa110f20ad403f834d00261eac064805509fa0c2c43e83030a7221fa025c107172e21e45a7822d16c213441c9887b056a03140838877008a010c40a888301d604341b6804b0f56037402a84fd04ba018443e8303144d012e062810710ee010c0758061009604ac535819d12d902a6086814a80d70434532855e803b0434050888102a2220c04d87d10abe1cdc25b84b1096a01ac3d5822103fa07fc43b887901522b1c5368187110603ac064805510fa21dc44180610316116c0c68887003a073c49540a980ba1cdc53288150192015443e82bb1746) (ReplayFast.packedGroup 6 0x274400b84bd029e06344a9803f003e00dc25d817302d21cfc369873b0dd21d144e3830b0a8a184c2d5873d013e17b420e82db0efd012600f8054807f007c00c84bd0976113c5d7875502d21d1200fc019097a12ec00f844f175e28bc3aa803f003212f428385050252012200fc4bd00a2007c0a78089080e00dc171841f00e602343b94073880e01cc0b7873080e705bc393872502fa15ac2d488e480a302240288037097a108c21687790f0605bc3b0872d02ea084c10c876f0dba1da4039870e803f02240288037097a007c3b98775083e1ddc0b7875b0e4e05d410982190ed61b6c3b2870900e70c2c0798532803f00dc00f841f05c5007e0c68089080e00dc25e808d003e1dc40be85950a7e271c0b786df02ea1cc200fc089080e12f428384ff0a0a05bc05287210eb205d400f86d700e605e2052c18d097a084c10c80a50dfe1c1c0ba801f0da21b84039c073003902960e184bd014a1c8c3b1817515361b62052c1c306422ffc298408d8ef61db40e1857d0eba084c10c876701e61c2a044c051080e00643aa8423083e1d3c3ab8749042608643a58703039e03cc2be874c80a300dc00c84bd0a0a05cc3a8808902ea1d3418d80510da9022600c8173011901461858445043900de028803700320224046c1710e3d02260b9805080ab006402a801901121c7a02ac16f02ce1cd2028c0510032015416e816f0ea90156028803705ba1cb2028c03700a20154394408982d21c7202ac0190e3e05a438e80990e42086437f4051979a00640b78752807f05bc3964037806e00fc21e82e5097612fc1c9403f816e00dc16b801902e61d4a01bc03f006d0126507814e807f12f425f82dd154600fc50680890126082201fc4bb097a00fc55182dd0032141c27f8239009208544aa82b0809312ec25f838b0e1900fe00c8749007e1d8416e875f009201360b480028093141c27f8505003e027c0bc403f803205cc3a4401f802e262200cc019129212ec25f82a500990066046805100321c4401f8236803302dc00f808d0976012425e80a50032015425d8239028a12f425d84bf0d161a8c1db8a350002198205bc4bb097e0e2a052c4bf0045015634689fd0e32015404a870c80a3141c25f8bd116ed01260288048811b12fc04184bb07260e2c38c809b0de9015628384bf14ca17fa028c7150a0e13fc25f85050186026c080817900ba0882024c7150a0e13fc28280c30136179c0bc4037897612fc02a401f897600dc4a78049003d01361c58bf2806f00dc00f84450e36013428384ff0a0a179c04d80b6806f12fc00f850709fe14144a58037088a0144041832b016d0146222871b0a0e12fc0288b3102020132028c4450e360234026c0950e1d01262228760806f011402184a50956012200fc4a50956007c0218045129600dc024c2a5053a307c117403f8e22141c25f809b02921b9c080808d044100de00f803f1296141c27f8037055e041c0614037897a12ec5d7894b09560a5c01b8bc902e2055201bc4bb097e1a9c03b84a50a0e12a410c8101021202344f68b310756199c04180370c2a1b8c0528222807f12ec28384ff097e141438d80950e1e04040468b3101061bdc05b401f897600fc25e801f0032014402481f5140201345d781e30f02075c215404d897612fc1698ae506720b7a00fc4bb007e12f428384ff097e141400f805103ea013415287210d4e2a8c08a404d803e014425d84bf07160132028c4bb03a607b411c8104809b12ec25e8507097e01344a18aa3141a2ddc04781130dee050a026c4bb097e0e4c394401f803e00fe25d84bd007e00f40208051009a07cc0f781a503a2006438882378292026c2f386e683a314140e841f380a200f425d82390e2a026c06185e717d500de25d862a803f12f425384a5097625b44b981f3006e007c5d7421d89761a3a0f1c4a70a0a2f520ebc4a905f907464788236834b12f45c7814e82ab12f40a486fd0e22024c5da86e4829312f425f809b012a1b840b286fe8187030c3824143812a1b9208aca0d00ee05e2089c4bb097e1c3c10e86e0820b12942558962806f12f425d80368187025438a403388f600bc17b402984aa00ca012c025005220b40fe83e913d61fc40588994806311141c68030815b120c0aa40a78bb615bc0564091827a02b2011c69d00ae0e3a010c023164e008c010822914b2176c24680b30ade04f44ea891d049a0a2a03fc0570d5601fc34e40278a4e0d1429240238286024451980270226296408a8ab11402008c26c8b6d092216d4227835511ea0b8a013c1430186024452c8a3304ee280426a825b004614ac05380270ca204144d68237154628340d28240828708a42ed856f00020382061ca5904ee135404880230a5612640a1814908a6266452c82770a56029c4b68a87009a030a0a4c4bf146609dc26a825b004614ac2e8896b133208dc08281ab01b9050e048827709aa096c011852b13320aba048cb8309b2113c0a182290bb615bc00080e11466008c4b5810909aa14ac13b8999088a136412c860d01060e4c1c5880d0fc6024442241438452176c00080230d5e13dc101813d0ade0eec085859d12761fb2085c203027a15bc49d865e81c32f4c05640318c4e02a4350402783ae078a011c4d90a56009c12c8445004618344be838b072600c43be402394b209dc01382590046)) (q (ReplayFast.packedGroup 6 0xd440308a37072200ac259814f03e20c341998bd307960e443e98a6501ba140c48c815d005b0f0442b8169109d00ae03080bd10ce12845678109029e2f4c3e94017802e2a7c008800101c215dc2f0802a802f006c016801715260b744da402d90320b74202401780360d4c1a8819f08ee2c34008814d13aa25440ff812900720a2c16e837314f217540218a2a80272c3400d80f505ba0dcc06588188023006400d835106a60db4181803300260e4416b82dd047203d400880c5005e1864469852f09aa005c5d788a311521ebc15a84fc802f016453485b4802308e404080f512f60154088805900ca00b418788c10022165c043843f10ce005a032c4d7047203d44e58a69035e174c4f883770f2a005a02cc5571379015608c8239175e127c421401787960f0407c88bc802700cc00d837913ee279c02a881708f6006c4fb8379006601543c7837309661fd40098017035e05fc56581b90a06290c1748a51023200ec357807106ae279c02c823912321e8c12383c100ca13ec301861f11b61882032c39b0b7624140ad405986f21e3c1b984b314a227dc25784ef00b206441e5806480ab0dcc259847b005e097454787f5033100ce23d8259000200cc1b9860d00aa00bc5478199054e25bc40440558032096400080330c1a11ec47589f707960de402a878f0ba6004c0dc82a7137e01961e088b701422102019c0190036015423d88eb00ca00cc1e0806e80670064017825908f623ac1a889f100662af407f807b015e0674008406f803200bc12c847b11d60f2c08b860d0336006415389bf101229944034065803211ec475807300de0f04505806480df006423d88eb05e5019600c801b153e015416e825908f6183403288eb06da0c0c3578089079602344e581b905d20a9c4df806f0f5a1aa4450835f09f9023600c807306e200ec00d8a9f00aa0b7412c897b0c1a00b4546805d011a1a445d7408d917a203c1548b5480e7006400d8a9f00aa0e1c16b82dd08f60d4447589f106ee1abc044835709660d94039842b00de0ba418c802d151a04442c14073879611141e087e501260e12032c01908f623ac2e989f106ee0f2c1ab84b300ca11141e088bd0fca0aa404d884680cb0224357847b085601bc1748319034226da02ac01b07ca2a141b982dd037d006e00d847b14f60c6c016808d0bfa01541c882e312f6019422783e514762a3402f805d013e2c9c12c8ad9023a029403981c5095a062a039c44f147601c41df82e914f604f447f86af016e1894105835d00e502de11485db0ade056a052cb27147603bc53b820504661fe41e583c1100d027e00c801b011a11ec18d85fd07220154171844f147600b453d83e5151a0174542897b00ca08e406f8567156a06aa046c01911fe1abc586801b08f60c6c01683bf05d229ec4bd878f072202241f3869114360d5c0738485078201be1cd85bb0bba00ae11486be803723fc00c84730626006c046809f06ee12cc504802b11f60b8c0a78ba3085a22ac54c88488057006400d809f06ee12cc5048365095e0de4239831b011a01bc000831305f2019418182db016e033c4af894507aa053c1e58a6715320a540158a790182023c07d80a517a6026c3e540b7813e006c1bb84b3141211cc18d808d00de0c4c17c806505ea00641b284b308e6083c065824b052a0a2c53c89f30925027e239801b011a0c4c04f8b99178e1e443f5409f803211cc18d831305f2004c04f82e108ae019456a84b909aa1304171843d0d220e1c23e807100360234107813d087208342b685f3024e1b0a052cbd30149027e00c801f17460b9c1b88690811b11cc18982f917ba28dc1c884b315aa0234504406f8032006c239831305f20c6c037837306ee004c348805505c6027c439846100ba08e4077409f80320be41bb80130d22019422b84b909aa083c0a785cd007614bc06b406f803611cc18982f9096628240378371013d01be00c8473063602dc00a8597025201ba05bc4b314ee0182052c81b104220944148811103a06f4493401b803602941bb84af17ba0de4239831308ba116c18d800112a6233c53b843300aa1faa052c37717ba11cc18d80a50b2e018400a8a90814b0064098806e80370064239831308ba0c6c17c801300360dcc51b869100aa0b8c4a9820e80370064239831b00260c4c22e845b02ee0bd4174801b0d5e0d5c1b2837111820b0c2fe812b0262033c36788ab014a08e414a8b8301a603845e9865b06ce15cc03985790ad20e5c0cb863910d50296009878e813f2b54046c01f05cd02263128bb70c3d01ce357856d0aee16dc2f0839b045210aa02cca1100b1019625b893116ad015616b8aae80a311d441681850102238c574404989a213b201fc93f0bb217cc2ed857b16d6241c489806501e207241988562806f16ac2a8401f8686264200cc049007e007c01b8055003212f45518407097612fc0b981690e7e1d14001873302ca08e4374809f0136024c3a087130e020b6c14c895b0e761cf439c8743064205f407b8a248033012400c801f00aa00fc01b87510e8e1cd40b687550e9a101c00c80510e9e05f4240859880a3006416d8753003212f425f809f02ca1baa024c01f006e006425e84bb0092053c0958953031a274400b80510ea21cd436a874d0dd605b44e3830b0eaa184c3a7809f05b61d4a028c0490256) (q (ReplayFast.packedGroup 6 0x20ccc0c91295065e54e8000832b111c00041918192260a0c5c9dd0001061e06485808307032437d417f850600020bec0c914fd05ee1bf800082f3204c000417781921e220bac0c9174105ce2f4800082e303245ac416d960a00020b3cb370001056e597800082ab032458a414d899a00020a4cacf0001050e0648932827f2a0c000413781922972099c0c9137904be064851a8257246400041298192243a093c9090001047e08f8000824b13cc000411d89d6000208cc5290001045e2688000822b0e440004113819219b2088c0c90c15042e0648288820b03240fa40ff8192046207cc0c90ce903de225800081eb03240f840f3889a0002078c4e9000103a6278800081c313bc00040dd819219c206bc4e70001034e16a804702c50336064849e8197032457c40b1819202c2050c0c914c1026e000825d16620e4404840998002032404c883d0142026c50988b30fae0e4402e8a0d0bce21744a5816f111d0266064809901f629942eb808f02322afc4a4888f00020324065869b0091032e000800b019902660648001100a0bbc04c88b307222afc4a48b23111e032c066c44b02c62bfa065c0c91292223c0b988b4817703240a780bb0c8a07c442a40bf81920cac05f40c98002086c06480570d3a28d432d404b829e2f4c02540c9953e0002063c001026e1adc061c1450c5902fe08c849f0f8102d605a80bf00ad02d605a869d017f000421e84d1072213c205ac001087a23e436084f50bd618b41f9813d08021ada059c8a5014220e2058c0cd023102ae000890b023208443f940a9864e029e021890c804f270c01380048147283c09481f6812300241b94089883e29aa03fc4b3096a24e40354045808a010419d403184ae00c41274079866e270a036c39506d501ae1d786ae80c30e84357403f87921aba018c0b50d5d00be23981a880530fb416240258cb62f4c27c400180021afa011c24503b500861d586ae80130d843574001804200940118009000200a4017808909b22ebc364806b0cbd009604480010052008c12e8009005e13645d786c90cbe19cc3298263052202fc2ed402380fe008611485db0ade000404880b2801313640108023004a1354004806108e20f8405980c31236254450f81868013009401084d900c2008c000802901862af400440258452176c2b784d50052008c0088195004a0f840598013027a08ea012c0230052008412e8011032a278426c823909aa111423a802f089e00940558a2f0306054c5f24025929616044c186888003000439780290002008401784d900c211c41f080b3049609b2000c4d900520094238825700020372012c02904ae00bc00081fd007e0094018403f89b200040d8402580da061401289eb15ea17c40588ad1174225c44de899516022c4a018c001037500a601780c9006200fc3978028807f08a42ed856f0062035c01f8203027a0384114403f80620f8406480b3163a04f421e80a3014e194a018c023002208a42ed856f006203243978203119a032a018c03f011208a400085db00620044085403f81121114063803f01d218a43528389015100fe11485db0b5a0224069803f14ea181201fc22901a6176c2b78089127a2e1c03c803f0c11031e11485db0ade111404480f101e6031c325893b027a004410140c78452022401f80c70cbd00fe11485db0ade1114064818d0112181449d813f007d03ce044863481e3022436480e9819220b41308255030a08a42f0858b011211d42f1847d01ce283c0f2828f0ce500a623a8028819301fc07481410452176c2b7820d0192004419540c981d2050411485db0ade081c24e85dd0f3a032434240e9805e02cc3208601027a1314070c5db0ade072a06fc64103d219d2069c0890d4a19b40698610805f030c01740dd8a5e005a017c02f03fa08a42ed80cf011207fc25b80230cbe042c2b789e114be24f2017c0cf005e01fe06184d9098e0182032c0130fe205ec5b3825502f60614032402f805e033c01183e709ae004c11485db011228741b18195135e042a017c0cf002208a42ed8089071a00c40178a4700fd00c6044803081af03a430340d3818e193a035c93f0bb615ec2b7899300d62bea065c65f01131b14065402b80560222065c6850187004401140c181fa288c54440b784aa2bd44c740af84ba2dda035c93b127a04f4035401980322c2a055c019025d029600c8124813f00640554093803222aa046c019044d022600c8690810f00645ba408180320ab203dc019124901ce00c81dc80df00640e6406580322b7a02ac019175500e600c878480670064559402d803204ca015c0191409006e00c8216802f00642854013803212e2008c011002e004c00d85e500c1006e0098011002e07c400d811900c2053c1c8802b005a112c5e987d304322122016c02b0036004c00b801100c20e4451b8bdd007625ec0d984e5003212cc0a7806103e211cc11288c704be03441e58bd3005900ae00980170022018451b84b300362f7401d84d107222a9c27888d708960892009c0170025006e00b801b00270dfc11c80128037004400d801706a20d4c0308bdd072200ac01985d717a60f2c0a783c110d602643fd40338022006c00b835306a201841c8802b0796053c357803317a61f4c5328039078202844354039905220441cc88228067004400d801706a6) (ReplayFast.packedGroup 6 0x23745704025800a03dc02485030006045407e81031662143410088c90055007600280cf003a06e40b881a906aa00940838103135a012a012c0f70092000c085812f02c210d200ec00501ee0124281827d04fe2b2c0a1819107ce00140fe80cf022e01940254013843e01ba006c117046208bc0ef817c800b000c00283f1022a0034009801d154628343da401d801a03bc00981170006045402b8005070e009416e82db0132007438b8837103e20e41fb82b50fde038c3da80c5006602143d4830b133615042c88359058d00760018005022a045c0068013004a0b7404c82db01de0254401880101c61ed40628033010a00743d340258f3602540c74013822e06cc006818901fe000c08a80ef02c628bc005800f03fe08bc00981a900da00c2006c117004a06cc09b817712aa03ec005800d00f6061c16a82e307f6058c535402594ca00bc08b800507e201140478107033200940498a6b008e015406c4025808a023c0218003022a2994017811700ae00141f8808d02c628bc12884b3001e01b404d84690049011e08b80a314d608b400a8b56808b000c08a8a65005e00dc024811700ce01a402e801301b20114023841903aa05b2023c003022a017400283f11546071c3e640458016058c0d080b2806f140c2ff80da805f000c08a80be800b1adc07980490a020ffc08b83e102ba0202001c173005e001400180a1038603cc16c814f17a6216c1c0837d133e02e4430402f800603d2002c105022e03a40798005005e0b3c001814f022e038428080f50a3228bc535402f822e0384280817301b90016001811701d203cc21e80f5000a00bc01b8175112500de0b980a701cd00be001814f01422f4c1be885a800b000c08b80e901ea00bc0fe80df000a02ec04081fd022e03a405d823101c2140c22c8a65049d00160fe8047022e0384281850102e604940b1822d068e117c0c58005004601fa017c047022e0384280800301ea00dc09c802f05d2022a01bc1730372045c070850101d2000c05d833f169e048c0394003800600dc19c834305c100de08b80e100060414280803706a217f201bc04d077a000c0ce80a1008a022c1748037068d011600182cf020a045c0708501012e05cc28c8045030a06e4091404d80060674082805117460d040264051800601040b980f9037202a402888be815303e40b9800303720104054835100a22b6a054c003033a01040458051015103e608b80e10006067428080970246117c06fc2e905ea022a001c0030332025c06f813303aa03ae115816d011d000e08b80e901be0b6404b800301d605a444540eb812e000c05080eb06fa05a444940eb812e05cc5a340df822e0414070850102e60b8406ec0eb05a902ce5358a3d01e62a8a051ca3d14d603cc2c74097812e028c0cc819d12ed028e059811701c2140c28080e901e6028a059c117016603a204bc11701c203a42808503012e02ce07b8a2e812f06dc0da80f7145900de0c1803701160ba41be8096815311f4174804d820a01344494097820a05cc514897f11262b74026c04d145e062a045c1730142041408680b301ba022c33e81af116202a419e812907a6025c084880a811722fc457845108ae116c04540dd82e6041406e8043014e22fc4578457126a045c01cc039163d03760b980dd014e078445f40dd820a28bc0b180070016045c07080e90a0202ec43940b382e602840828037021a047c06e80f9000604b4059818101bd04b605381df113903e620886bc81bb041406e812902e609840c080df01f21b3409682630cca045c5554181820a0374094817308121044001812d019605d645e80f3029e06ac0a28860825b04140d980b2825305cc420883b014e0cf4073c1ad02ea0f4a06ec47d020a05cc05086c101ba1af4264837b051a04b4207841101ce145400181f903f62d944ec865a823f2234449833d0cfa02a41e988330212025c3ff410d806e0df405040b3945e247408b81f701c100de01b8099034e02ca01bc88b02e61b0406e81e7021a20e408f8323078a00dc1a7411f82e6032c453410d911603740f3812d02e604340c0811f114e19f40288128823f0c8c2b885a5069d0286050810581ee047a050c173014222dc33e80a7020a06bc06e81c5031628bc44841c582e619f419e80a9107d062e23184670a0212b407041758212062a050c6bd038a22e40508173017605d444840bb82e628bc0e081e1022e04d4045850101c102861de8173039222ec050889b16ca04d408b80e10a020572050c1c5117203cc0508501017502860b980a10177045c07040a18a0628bc05d80a1145a028a0e4c1c511720ef40b98ba3022e0384280850303960b540e480f3001e163c5b280a1113602ea0e5c89f115a0cd404c8313060a1a120e4c2d501e6163c42f41c5887a070e08b80e8835f029c4fa4189846208ac0fe817c82a3003c0038242824b002c00389950312118208ec11d035e0492064c367004900060a88000816f032405b40df8192037a024c049000101660648058837708fc00041b9819217d2011c0c9004506ce0648abe82d705ac000414b8192052c000410f8192043a068c0d10001051e0a3800083632f7400040bd8002032405e41af819226ea0d5c0c9149106a60648b6e834f032459641a5819225220d0c0c91319067e06481a6833b03244b8419b9502)))) (q (q (ReplayFast.packedGroup 5 0xc00a813f0426049c0e0803b06f2000c1098219022e005409f8127038200b40a489c901fe039401d813502620484007800b00da004c030846508ea03d408785fb0f761ef43df87b10f86016c11e81bd0aa9005e0018119022e085442c800c8003069400081a101b1005600b8015000600840a74015800603c400b80f5002a0b8c00e8848802f006406680250032046401181a3033e005a011c003022a020c07f8022804b000c00c801501e203fc171801d019a20aa00ec00304262fd409340198232029200ac003022a03c408c814b05ae006400a8083004a097400e88490b7a059200ec003010605fc109801d0292018c1d18b30804b000c591801901e217344248bb9032d005600180190296046400a8213003a059c0a484b3004a05fc1d180d9009e0ccc1aa88d50622233c2324025822a033400180190296008e078832b0f3100660008132802b000c0a580f1022a20d401180cd000603c4424814b022e00940b3801501b2299411a8b77015e14245f14015822e013c00a835503360062012c003042a1eca011c117096612dc0dd807b0f65003608c800c804303c40df401d8006084c04f81268027004c195818d010607a407f80f5019a1efa009c32b028208342ba85b1022601d4088400580060b8407882e280070014001811500ae031c34e400d804e0522002c003022a02fc00280f7001a299400e80b1016a1f62006c00501ee01242818003022a004c012800d01f60642006c0030026045400280f700920094065800d0046045c2808265045e00845ef82d116ae2c0433189ce804b140c08b8b31006e0804117402381ee000c08b82d717be08bc0bb8a65005500360028117004603dc1f3800d034e144403d801d816a1a22006c00300460094002833900260d4c21f80f700b2033c08a8057003a12240178b3102ee0034578802916ae120c1ee80c8805f0014011802501ee0d4c4d3848900b2033c19c8013022e040455c88cb045e00a45ab8a7307ba012a012c0050a060974024819501ea053c04440238026008c0b6822b004a00144aa802b8006045407b80370091008e0118004804b00140098025020208ac011c41f004500960028013022e009420a841f0071009600980eb0046001200ec11703d5004e00280f70092140c00e8025032200ac5718013004710b41714013800a03dc0248503004a06440158ae302be09f428080cf002604dc0d2802f004600c4060848302a500c60248503015a02d444a816f10c500be2808bc68027001407b80490a02004c0118bc68027001400180f70092140c012819100562b8c00e81151662232400982e280570124085812f02c2) (ReplayFast.packedGroup 4 0x1b04005817b0d6d002e0a2868508d6002c27a800e802711d40c280b6801f0de41b9807100120ecc545400381da000a006c0f10005002e06b80028003003400a8379038e005c00081a5017a014c007819b00ae0034005801502b204f40ad80130cb62ab427c400f801a002c00a869d00ee056448d800f05c1000600b801b002e003400580150fe6299400080190139006e006800b002a1fcc53280010836006600182150292046408b8859002a04fc4ad83fb00f5005e0018017042a005407f800d0fe5005e001800b002e00640a3800d002a02aa00cc0030016045c10080870469005e09380130016045c25984b5046a273400b845700d5004e005811703fa0a040688127046a116408d400d801a020c0bf801502b6003402b80c9001a0064041400f802a04fc08c811701ee148a006c0150122000c0078015027e046408b800d00260d8c00e80211382008c00d80a502f6053a011c015001600440d388308043005409f814d003e0b8200ec07902d60b82009c01506e5003e00a800b0232045c42c828714f20dca005c003002a04fc08b821302ce049c0e0802d003a002c5918009001a00f456a801106a9002e0018117002a04fc1098127038200b40a4801302fe0e8c09a8131001e002c010806d00c200fc232850902a9008600a83788027)) (q (ReplayFast.packedGroup 3 0x436040058d3a000e001811500160472001c00d06f2002c095817b001a003c1b9800502ae095c03e80031182001c0cf88f7029e017c2f84007918204ec0074005801a0dcc1b28967000e00ec00682e1000a0044005812b030625fc0b18830800f00341b98363000a002c095817b05aa067400389d301a620c2003c03b000e00341b98363001604ac16a8005003e0044004866306ca12cc0078151002a0914233401584ae01040c98034800b002c095800d06e60d8c00a8005026e0b5200ac011034d003e08a8373036201c4008800b025605ec1ab80090cb624f448281fb09ee2ab4480868309461a02005c0110232) (q (ReplayFast.packedGroup 1 0x1dc003814503b1001e0a285b2800303dc00181c7000a000427a8009037e001a004c00300ae035451a813d0026196a003c00300ae2f4c1b38a8a8003) (ReplayFast.packedGroup 0 0x1000e05e435a80050186000c02b4007800e05e435b4007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17966 : (runProg 6 (evenMask 217) (s17966,get4 s17966 0) p17966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h48 h56 h64 h68 h76 h84 h90 h91 h98 h107 h110 h112 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4661 u48 48) u56 56) u112 112) u120 120)
  have u67 := (R (R (R (R Z4662 u48 48) u56 56) u112 112) u120 120)
  have u5 := (R (R (R (R Z4663 u48 48) u56 56) u112 112) u120 120)
  have u69 := (R (R (R (R Z4664 u48 48) u56 56) u112 112) u120 120)
  have u20 := (R (R (R (R (R Z5175 u48 48) u56 56) u84 84) u112 112) u120 120)
  have u26 := (R (R (R (R (R Z5400 u48 48) u56 56) u90 90) u112 112) u120 120)
  have u43 := (R (R (R (R (R Z5799 u48 48) u56 56) u107 107) u112 112) u120 120)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u100 := (R (R (R (R (R Z5690 u36 36) u48 48) u56 56) u112 112) u120 120)
  have good : Claims4 f s17966 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7249 u28 28) u98 98),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2610 u98 98),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R Z488 u76 76),(R Z7593 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u91 Z1592 91),(R Z2850 u56 56),(R (R Z5732 u48 48) u112 112)⟩,⟨(R u71 Z742 71),(R Z1919 u69 69),(R u126 Z3201 126),Z6182⟩,⟨Z1054,(R u43 Z2198 43),Z3611,Z6702⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),Z7404,(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,(R u91 Z1379 91),Z2647,(R (R Z5037 u48 48) u112 112)⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R (R Z7745 u28 28) u98 98),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,Z1643,(R u57 Z2947 57),(R (R Z5776 u56 56) u120 120)⟩,⟨Z811,(R u7 Z1984 7),Z3257,(R Z6362 u28 28)⟩,⟨Z1108,Z2332,Z3665,Z6898⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7450 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1470 u30 30),(R u20 Z2670 20),(R (R Z5304 u56 56) u120 120)⟩,⟨(R Z650 u69 69),(R u65 Z1703 65),Z3018,(R (R (R (R Z5851 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u26 (R u20 Z875 20) 26),(R u71 Z2021 71),Z3375,Z6434⟩,⟨(R u7 Z1137 7),(R u43 Z2413 43),Z3776,(R Z7072 u28 28)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z7528 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1553,(R (R u117 Z2767 117) u125 125),Z5575⟩,⟨(R Z704 u110 110),(R u100 (R (R Z1866 u68 68) u98 98) 100),(R (R (R Z3097 u28 28) u58 58) u64 64),Z6102⟩,⟨(R u91 Z961 91),(R u121 Z2115 121),Z3512,(R Z6562 u28 28)⟩,⟨(R u71 Z1174 71),(R u121 (R u117 Z2538 117) 121),Z3864,Z7167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7255 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2619,Z4985⟩,⟨⟨Z493,Z7630,Z493,Z493⟩,Z1603,(R u117 Z2864 117),(R (R Z5740 u56 56) u120 120)⟩,⟨(R u71 Z749 71),Z1931,(R u126 Z3208 126),Z6206⟩,⟨(R u117 Z1067 117),(R u43 Z2245 43),Z3616,Z6886⟩⟩,⟨⟨⟨Z290,Z7408,Z290,Z290⟩,(R u91 Z1387 91),Z2656,Z5046⟩,⟨⟨(R Z623 u5 5),(R Z7752 u28 28),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1651,(R u121 Z2952 121),(R (R Z5787 u56 56) u120 120)⟩,⟨(R u65 Z840 65),(R u7 Z1992 7),(R u126 Z3291 126),Z6386⟩,⟨Z1118,(R (R Z2342 u110 110) u125 125),Z3691,(R Z6936 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z7490,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1495 u125 125),(R u100 Z2695 100),(R (R Z5514 u48 48) u112 112)⟩,⟨Z654,(R (R Z1735 u2 2) u36 36),(R u57 (R u43 Z3030 43) 57),(R (R Z5861 u56 56) u120 120)⟩,⟨Z897,Z2030,Z3384,(R Z6494 u28 28)⟩,⟨(R u7 Z1145 7),Z2443,Z3821,Z7082⟩⟩,⟨⟨⟨(R u65 Z428 65),Z7559,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1579 u27 27),Z2772,(R (R Z5585 u56 56) u120 120)⟩,⟨(R u7 Z713 7),Z1871,Z3117,Z6118⟩,⟨(R u20 (R u4 Z976 4) 20),(R u121 Z2128 121),Z3531,Z6594⟩,⟨(R u20 Z1193 20),(R u121 Z2547 121),Z3875,Z7179⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7293,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u91 Z1370 91),Z2632,Z5015⟩,⟨⟨(R u12 Z547 12),(R Z7693 u28 28),(R u12 Z547 12),(R u12 Z547 12)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2869,(R (R Z5751 u56 56) u120 120)⟩,⟨(R (R Z782 u8 8) u48 48),Z1966,(R Z3232 u64 64),Z6294⟩,⟨Z1082,(R u100 Z2282 100),Z3635,Z6890⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7421,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u91 Z1391 91),Z2660,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨Z631,(R Z7758 u28 28),Z631,Z631⟩,Z1656,(R u121 Z2957 121),(R (R Z5821 u48 48) u112 112)⟩,⟨(R u65 Z849 65),(R u7 Z1997 7),Z3317,Z6398⟩,⟨Z1124,(R u62 Z2354 62),Z3713,Z7038⟩⟩,⟨⟨⟨(R u71 Z368 71),Z7499,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1499 u125 125),(R u117 Z2748 117),(R (R Z5559 u48 48) u112 112)⟩,⟨Z686,(R u100 Z1794 100),(R u121 (R u91 Z3048 91) 121),Z6034⟩,⟨(R Z913 u84 84),(R u100 Z2057 100),Z3390,Z6514⟩,⟨(R u71 Z1158 71),(R Z2451 u112 112),Z3830,(R Z7097 u28 28)⟩⟩,⟨⟨⟨Z440,(R Z7578 u28 28),Z440,Z440⟩,Z1583,(R u126 (R u117 Z2803 117) 126),(R (R (R (R Z5635 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u7 Z720 7),(R (R Z1897 u5 5) u53 53),Z3121,Z6146⟩,⟨(R u20 (R u4 Z986 4) 20),Z2166,Z3566,(R Z6626 u98 98)⟩,⟨(R (R Z1230 u84 84) u120 120),Z2560,Z3879,Z7193⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u98 98),Z7398,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,(R u91 Z1375 91),Z2643,(R (R Z5029 u48 48) u112 112)⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z7734 u28 28),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,Z1638,(R u57 Z2940 57),(R (R Z5768 u48 48) u112 112)⟩,⟨(R (R Z807 u76 76) u112 112),(R (R Z1975 u98 98) u110 110),Z3245,Z6334⟩,⟨(R Z1102 u30 30),Z2310,Z3649,Z6894⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7446 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2664,(R (R Z5296 u48 48) u112 112)⟩,⟨⟨Z644,(R Z7764 u28 28),Z644,Z644⟩,(R u1 Z1672 1),(R (R u121 Z2964 121) u125 125),(R (R Z5841 u48 48) u112 112)⟩,⟨(R u65 Z856 65),(R u71 Z2013 71),Z3328,Z6414⟩,⟨Z1128,(R u62 Z2367 62),Z3735,Z7051⟩⟩,⟨⟨⟨Z387,Z7520,Z387,Z387⟩,(R u126 Z1541 126),(R u117 Z2758 117),(R (R Z5567 u48 48) u112 112)⟩,⟨(R Z700 u110 110),(R u100 Z1850 100),Z3071,Z6066⟩,⟨(R u20 Z921 20),(R u57 (R u43 Z2086 43) 57),Z3469,(R (R Z6538 u28 28) u98 98)⟩,⟨(R u71 Z1167 71),(R u57 Z2509 57),Z3858,(R Z7135 u28 28)⟩⟩,⟨⟨⟨(R u26 Z459 26),(R (R Z7589 u28 28) u98 98),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1588,(R u126 Z2816 126),(R (R Z5651 u56 56) u120 120)⟩,⟨(R u71 Z733 71),(R u117 Z1903 117),(R u62 (R u57 Z3131 57) 62),Z6162⟩,⟨(R Z1044 u5 5),(R (R Z2188 u98 98) u110 110),Z3589,Z6682⟩,⟨Z1235,(R Z2582 u58 58),Z3886,Z7211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z7250 u28 28),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u121 Z1279 121),(R Z2611 u98 98),(R (R Z4972 u48 48) u112 112)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7594 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1595,(R Z2851 u53 53),(R (R Z5733 u48 48) u112 112)⟩,⟨(R u71 Z745 71),Z1924,(R u126 Z3203 126),Z6190⟩,⟨(R u117 Z1056 117),(R u43 Z2207 43),Z3613,Z6710⟩⟩,⟨⟨⟨Z284,Z7405,Z284,Z284⟩,(R u91 Z1381 91),Z2649,(R (R (R (R Z5039 u48 48) u56 56) u112 112) u120 120)⟩,⟨⟨Z599,(R (R Z7746 u28 28) u98 98),Z599,Z599⟩,Z1646,(R (R u57 Z2948 57) u58 58),Z5777⟩,⟨(R u1 Z814 1),(R u7 Z1986 7),(R Z3258 u125 125),Z6366⟩,⟨Z1113,Z2334,Z3670,Z6899⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7451 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1472 u30 30),(R u20 Z2675 20),(R (R Z5310 u56 56) u120 120)⟩,⟨(R Z651 u69 69),(R u65 Z1704 65),(R u57 Z3019 57),(R (R Z5852 u48 48) u112 112)⟩,⟨(R u20 Z877 20),(R u71 Z2022 71),Z3378,Z6438⟩,⟨(R u7 Z1139 7),(R u43 Z2418 43),Z3780,Z7073⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z7529 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1557,(R (R u117 Z2769 117) u125 125),Z5576⟩,⟨Z705,(R u100 (R (R Z1867 u68 68) u98 98) 100),Z3102,Z6106⟩,⟨(R (R Z966 u67 67) u84 84),(R u121 Z2117 121),Z3519,(R Z6570 u98 98)⟩,⟨(R u71 Z1175 71),(R u121 Z2541 121),Z3866,Z7168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7256 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2620,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z7690 u28 28),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,Z1606,(R u117 Z2865 117),Z5741⟩,⟨(R u71 Z751 71),Z1937,(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6214⟩,⟨(R Z1070 u69 69),(R u43 (R u12 Z2246 12) 43),Z3619,Z6887⟩⟩,⟨⟨⟨Z291,Z7409,Z291,Z291⟩,(R u91 Z1388 91),Z2657,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R Z625 u5 5),(R Z7753 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1652,(R u121 Z2953 121),(R (R Z5817 u48 48) u112 112)⟩,⟨(R u65 Z843 65),(R u7 Z1993 7),(R u126 Z3294 126),Z6390⟩,⟨Z1119,(R (R Z2344 u110 110) u125 125),Z3696,(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7491 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1496 u125 125),(R u100 Z2700 100),Z5515⟩,⟨Z663,(R u43 Z1779 43),(R u57 (R u43 Z3032 43) 57),(R (R Z5866 u56 56) u120 120)⟩,⟨Z909,(R (R (R Z2052 u8 8) u36 36) u48 48),Z3385,Z6498⟩,⟨(R u7 Z1146 7),(R (R Z2448 u107 107) u112 112),Z3823,Z7084⟩⟩,⟨⟨⟨(R u65 Z430 65),Z7561,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u91 Z1580 91),(R u62 Z2789 62),(R (R Z5610 u48 48) u112 112)⟩,⟨(R u7 Z714 7),(R Z1893 u5 5),Z3118,Z6126⟩,⟨(R u20 Z977 20),(R Z2131 u107 107),Z3550,(R Z6602 u98 98)⟩,⟨(R (R Z1206 u8 8) u56 56),(R u121 Z2548 121),Z3876,Z7188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z7298,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1372 91),Z2635,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z7694 u28 28),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2876 u120 120),(R (R Z5761 u48 48) u112 112)⟩,⟨Z787,(R (R Z1971 u98 98) u110 110),(R Z3233 u64 64),Z6298⟩,⟨Z1088,(R (R (R Z2291 u76 76) u107 107) u112 112),Z3641,(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7434 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u91 Z1392 91),Z2661,Z5266⟩,⟨⟨Z632,(R Z7759 u28 28),Z632,Z632⟩,Z1659,(R u121 Z2961 121),Z5837⟩,⟨(R u65 Z851 65),(R u71 Z2007 71),Z3318,Z6402⟩,⟨Z1125,(R u62 Z2356 62),Z3715,Z7042⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z7512 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u126 Z1530 126),(R u117 Z2749 117),(R (R Z5563 u56 56) u120 120)⟩,⟨Z689,(R u100 Z1797 100),(R u121 Z3055 121),Z6050⟩,⟨(R (R Z914 u84 84) u90 90),(R u100 Z2069 100),Z3443,Z6518⟩,⟨(R u71 Z1161 71),(R (R Z2452 u107 107) u112 112),Z3837,(R Z7118 u28 28)⟩⟩,⟨⟨⟨(R u26 (R u12 Z452 12) 26),Z7584,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,(R u91 Z1584 91),(R u126 (R u117 Z2806 117) 126),(R (R Z5640 u56 56) u120 120)⟩,⟨(R u7 Z722 7),Z1899,Z3123,Z6150⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z2183 u98 98) u110 110),Z3568,Z6634⟩,⟨(R (R Z1231 u84 84) u120 120),Z2573,Z3880,Z7198⟩⟩⟩,⟨⟨⟨⟨Z247,Z7399,Z247,Z247⟩,(R u91 Z1376 91),Z2644,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z7737 u28 28),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,Z1639,(R u57 Z2941 57),(R (R Z5769 u48 48) u112 112)⟩,⟨(R Z808 u112 112),(R (R Z1976 u98 98) u110 110),Z3246,Z6342⟩,⟨Z1103,Z2316,Z3651,Z6895⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R Z7447 u28 28),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8)⟩,Z1447,Z2665,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R Z646 u69 69),(R Z7765 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u65 Z1698 65),(R u126 (R u121 Z2992 121) 126),(R (R Z5842 u48 48) u112 112)⟩,⟨Z859,(R u71 Z2016 71),Z3333,(R Z6418 u98 98)⟩,⟨Z1129,(R u62 Z2368 62),Z3737,Z7053⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7524 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u126 Z1542 126),(R u117 Z2761 117),(R (R (R (R Z5569 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R Z701 u110 110),(R u100 Z1852 100),(R (R Z3092 u58 58) u64 64),Z6074⟩,⟨(R (R Z943 u3 3) u27 27),(R u57 Z2089 57),Z3500,(R Z6542 u28 28)⟩,⟨(R u71 Z1169 71),(R u57 Z2521 57),Z3859,Z7141⟩⟩,⟨⟨⟨Z473,(R Z7590 u28 28),Z473,Z473⟩,Z1589,(R u126 Z2818 126),(R (R Z5710 u48 48) u112 112)⟩,⟨(R u71 Z736 71),(R u117 Z1905 117),(R u62 Z3191 62),Z6166⟩,⟨(R (R Z1046 u5 5) u53 53),(R u43 Z2191 43),Z3591,Z6686⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2590,Z4927,Z7212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7252 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1280 121),(R Z2612 u98 98),Z4973⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7595 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u91 Z1597 91),(R u117 Z2862 117),(R (R (R (R Z5735 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u71 Z746 71),Z1925,(R u126 Z3204 126),(R Z6194 u28 28)⟩,⟨(R u117 Z1058 117),(R u43 Z2212 43),Z3614,Z6884⟩⟩,⟨⟨⟨Z287,Z7406,Z287,Z287⟩,(R u91 Z1384 91),Z2652,(R (R Z5040 u48 48) u112 112)⟩,⟨⟨Z609,(R Z7750 u28 28),Z609,Z609⟩,Z1649,(R u121 Z2949 121),Z5778⟩,⟨(R u1 Z817 1),(R u7 Z1987 7),(R Z3259 u125 125),(R Z6370 u98 98)⟩,⟨Z1114,Z2336,Z3689,Z6900⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7484,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1487,(R u20 Z2681 20),(R (R Z5311 u56 56) u120 120)⟩,⟨Z652,(R Z1706 u98 98),(R u57 Z3020 57),(R (R Z5854 u56 56) u120 120)⟩,⟨(R u26 (R u20 Z879 20) 26),(R u71 Z2023 71),Z3380,Z6442⟩,⟨(R u7 Z1141 7),(R u43 Z2420 43),Z3783,Z7078⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z7544 u98 98),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1574 u27 27),(R (R u117 Z2770 117) u125 125),(R (R Z5578 u56 56) u120 120)⟩,⟨(R u7 Z707 7),(R u100 (R (R Z1868 u68 68) u98 98) 100),Z3115,Z6110⟩,⟨(R u20 Z971 20),(R u121 Z2119 121),Z3522,Z6574⟩,⟨Z1182,(R u121 Z2542 121),Z3868,Z7170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7288,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2623,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u91 Z531 91),(R Z7691 u28 28),(R u91 Z531 91),(R u91 Z531 91)⟩,Z1614,(R u117 Z2866 117),(R (R Z5744 u56 56) u120 120)⟩,⟨Z758,Z1953,Z3211,Z6218⟩,⟨Z1076,(R u43 (R u12 Z2252 12) 43),Z3620,Z6888⟩⟩,⟨⟨⟨Z292,Z7412,Z292,Z292⟩,(R u91 Z1389 91),Z2658,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨Z628,(R Z7755 u28 28),Z628,Z628⟩,Z1654,(R u121 Z2955 121),(R (R Z5818 u48 48) u112 112)⟩,⟨(R u65 Z845 65),(R u7 Z1995 7),(R u126 Z3303 126),Z6394⟩,⟨Z1121,(R (R Z2345 u110 110) u125 125),Z3708,(R Z6998 u28 28)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z7497,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1497 u125 125),(R u100 Z2706 100),(R (R Z5539 u56 56) u120 120)⟩,⟨Z679,(R (R Z1788 u3 3) u36 36),(R u121 Z3045 121),(R (R Z5867 u56 56) u120 120)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z2053 u8 8) u36 36) u56 56),Z3386,(R Z6502 u98 98)⟩,⟨(R u7 Z1148 7),(R (R Z2449 u107 107) u112 112),Z3824,(R Z7085 u28 28)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z7564,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1581,(R u62 Z2790 62),(R (R Z5614 u56 56) u120 120)⟩,⟨(R u7 Z716 7),(R (R Z1894 u5 5) u53 53),Z3119,(R Z6130 u28 28)⟩,⟨(R u20 (R u4 Z980 4) 20),Z2136,Z3563,(R Z6610 u98 98)⟩,⟨Z1210,(R u121 (R u117 Z2550 117) 121),Z3877,Z7191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7322 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1373 91),Z2640,Z5019⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z7695 u28 28),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,Z1633,(R u57 Z2938 57),(R (R Z5765 u56 56) u120 120)⟩,⟨Z798,(R (R Z1972 u98 98) u110 110),(R Z3234 u64 64),(R Z6310 u28 28)⟩,⟨(R Z1098 u30 30),Z2295,Z3644,Z6892⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7442,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u91 Z1393 91),Z2662,(R (R Z5292 u48 48) u112 112)⟩,⟨⟨Z635,(R Z7761 u28 28),Z635,Z635⟩,(R u1 Z1663 1),(R u121 Z2962 121),(R (R Z5838 u48 48) u112 112)⟩,⟨(R u65 Z853 65),(R u71 Z2010 71),Z3319,Z6406⟩,⟨Z1126,(R u62 Z2358 62),Z3716,(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z7518,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u126 Z1535 126),(R u117 Z2755 117),Z5564⟩,⟨Z692,(R (R Z1817 u67 67) u107 107),(R u121 (R u91 Z3057 91) 121),Z6058⟩,⟨(R Z915 u90 90),(R (R Z2080 u112 112) u120 120),Z3446,Z6526⟩,⟨(R u71 Z1163 71),(R Z2453 u107 107),Z3841,Z7124⟩⟩,⟨⟨⟨(R u12 Z453 12),Z7586,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u91 Z1585 91),(R u126 (R u117 Z2807 117) 126),(R (R Z5644 u56 56) u120 120)⟩,⟨(R u7 Z723 7),(R u117 Z1900 117),(R u62 (R u57 Z3125 57) 62),Z6154⟩,⟨(R (R u20 Z992 20) u28 28),(R Z2186 u98 98),Z3569,Z6646⟩,⟨(R (R Z1233 u84 84) u120 120),Z2576,Z3881,Z7200⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z7400,(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,(R u91 Z1377 91),Z2645,Z5034⟩,⟨⟨(R u12 Z559 12),(R Z7738 u28 28),(R u12 Z559 12),(R u12 Z559 12)⟩,Z1640,(R u57 Z2944 57),(R (R (R (R Z5771 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R (R Z809 u76 76) u112 112),Z1977,Z3254,Z6350⟩,⟨Z1105,Z2319,Z3661,Z6896⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7448 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1461,Z2666,Z5301⟩,⟨⟨(R Z647 u69 69),(R Z7766 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u65 Z1700 65),(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5844 u48 48) u56 56) u112 112) u120 120)⟩,⟨Z864,(R u71 Z2018 71),Z3372,Z6422⟩,⟨(R u7 Z1132 7),Z2401,Z3756,Z7070⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z7526 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u126 Z1546 126),(R u117 Z2764 117),(R (R Z5570 u48 48) u112 112)⟩,⟨(R Z702 u110 110),(R u100 Z1861 100),(R (R (R Z3093 u28 28) u58 58) u64 64),Z6094⟩,⟨(R u91 Z954 91),(R u57 (R u43 Z2095 43) 57),Z3501,(R Z6550 u28 28)⟩,⟨(R u71 Z1171 71),(R u57 Z2522 57),Z3860,Z7154⟩⟩,⟨⟨⟨Z484,(R Z7591 u28 28),Z484,Z484⟩,(R u91 Z1590 91),Z2825,(R (R Z5725 u48 48) u112 112)⟩,⟨(R u71 Z739 71),(R u117 Z1911 117),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6174⟩,⟨(R (R Z1049 u5 5) u53 53),(R u43 Z2194 43),Z3608,Z6694⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2599,(R (R Z4930 u48 48) u112 112),(R Z7217 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7254 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2613,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7596 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u91 Z1598 91),(R u117 Z2863 117),(R (R Z5736 u48 48) u112 112)⟩,⟨(R u71 Z748 71),Z1928,(R u126 Z3206 126),(R Z6202 u98 98)⟩,⟨(R u117 Z1064 117),Z2242,Z3615,Z6885⟩⟩,⟨⟨⟨Z288,Z7407,Z288,Z288⟩,(R u91 Z1386 91),Z2655,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R Z620 u5 5),(R Z7751 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1650,(R u121 Z2951 121),(R (R Z5786 u56 56) u120 120)⟩,⟨(R u1 Z823 1),(R u7 Z1990 7),(R Z3260 u125 125),Z6374⟩,⟨Z1115,Z2339,Z3690,(R Z6907 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7486,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1490,Z2694,Z5312⟩,⟨Z653,(R (R Z1734 u2 2) u36 36),(R u57 (R u43 Z3021 43) 57),(R (R Z5860 u56 56) u120 120)⟩,⟨(R u26 Z882 26),Z2024,Z3382,Z6450⟩,⟨(R u7 Z1143 7),Z2441,Z3786,Z7080⟩⟩,⟨⟨⟨(R u65 Z427 65),Z7555,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1578 u27 27),(R (R u117 Z2771 117) u125 125),(R (R Z5584 u56 56) u120 120)⟩,⟨(R u7 Z710 7),(R u100 (R (R Z1870 u68 68) u98 98) 100),Z3116,Z6114⟩,⟨(R u20 (R u4 Z973 4) 20),(R u121 Z2126 121),Z3524,Z6582⟩,⟨(R u20 Z1187 20),(R u121 (R u117 Z2544 117) 121),Z3874,Z7173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7290,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1369 91),Z2625,(R (R Z5014 u48 48) u112 112)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z7692 u28 28),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2868,(R (R Z5750 u56 56) u120 120)⟩,⟨(R u12 Z770 12),Z1954,Z3231,Z6226⟩,⟨Z1079,(R u12 Z2258 12),Z3632,Z6889⟩⟩,⟨⟨⟨Z293,(R Z7413 u28 28),Z293,Z293⟩,(R u91 Z1390 91),Z2659,(R (R Z5240 u48 48) u112 112)⟩,⟨⟨Z629,(R Z7756 u28 28),Z629,Z629⟩,Z1655,(R u121 Z2956 121),(R (R (R (R Z5820 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u65 Z847 65),(R u7 Z1996 7),(R (R Z3315 u112 112) u120 120),Z6395⟩,⟨Z1123,(R (R Z2346 u110 110) u125 125),Z3710,(R Z6999 u28 28)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7498,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1498 u125 125),(R (R Z2714 u84 84) u120 120),Z5545⟩,⟨Z683,(R u100 Z1792 100),(R u121 Z3046 121),Z6030⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z2055 u8 8) u36 36) u48 48) u56 56),Z3388,Z6506⟩,⟨(R u7 Z1149 7),(R (R Z2450 u107 107) u112 112),Z3825,Z7096⟩⟩,⟨⟨⟨Z436,(R Z7568 u28 28),Z436,Z436⟩,Z1582,(R u62 Z2792 62),(R (R Z5625 u48 48) u112 112)⟩,⟨(R u7 Z719 7),(R (R Z1895 u5 5) u53 53),Z3120,Z6134⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z2159 u58 58),Z3564,(R Z6622 u98 98)⟩,⟨Z1222,(R u121 (R u117 Z2551 117) 121),Z3878,(R Z7192 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z7359 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1374 91),Z2642,Z5020⟩,⟨⟨(R u12 Z553 12),Z7730,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1637,(R u57 Z2939 57),Z5766⟩,⟨(R (R Z806 u76 76) u112 112),(R Z1974 u110 110),Z3242,(R Z6311 u28 28)⟩,⟨(R Z1101 u30 30),Z2299,Z3645,(R Z6893 u98 98)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7445 u28 28) u98 98),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u91 Z1427 91),Z2663,(R (R (R (R Z5295 u48 48) u56 56) u112 112) u120 120)⟩,⟨⟨Z641,(R Z7763 u28 28),Z641,Z641⟩,(R u1 Z1666 1),(R u121 Z2963 121),(R (R (R (R Z5840 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u65 Z854 65),(R u71 Z2012 71),Z3326,(R Z6410 u28 28)⟩,⟨Z1127,(R u62 Z2365 62),Z3733,Z7049⟩⟩,⟨⟨⟨(R Z386 u68 68),Z7519,(R Z386 u68 68),(R Z386 u68 68)⟩,(R u126 Z1536 126),(R u117 Z2757 117),(R (R Z5566 u48 48) u112 112)⟩,⟨Z695,(R u100 Z1849 100),(R u121 (R u91 Z3059 91) 121),(R Z6062 u28 28)⟩,⟨(R (R Z916 u84 84) u90 90),Z2083,Z3449,Z6530⟩,⟨(R u71 Z1165 71),Z2507,Z3854,(R Z7132 u28 28)⟩⟩,⟨⟨⟨(R u26 (R u12 Z456 12) 26),(R Z7588 u28 28),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,(R u91 Z1586 91),(R u126 Z2815 126),(R (R Z5650 u56 56) u120 120)⟩,⟨(R u7 Z725 7),Z1902,(R u62 (R u57 Z3130 57) 62),Z6158⟩,⟨Z1023,(R (R Z2187 u98 98) u110 110),Z3570,Z6650⟩,⟨(R (R Z1234 u84 84) u120 120),Z2579,Z3883,(R Z7205 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R Z7401 u28 28),(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,(R u91 Z1378 91),Z2646,(R (R Z5036 u48 48) u112 112)⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R Z7744 u28 28) u98 98),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,Z1642,(R u57 Z2946 57),(R (R Z5772 u48 48) u112 112)⟩,⟨(R (R Z810 u76 76) u112 112),(R u7 Z1981 7),Z3255,Z6358⟩,⟨Z1106,Z2320,Z3663,Z6897⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7449 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1469 u30 30),Z2668,Z5302⟩,⟨⟨(R Z649 u69 69),(R Z7767 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u65 Z1701 65),(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5850 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u26 (R u20 Z866 20) 26),(R u71 Z2019 71),Z3373,Z6430⟩,⟨(R u7 Z1135 7),(R u43 Z2412 43),Z3763,Z7071⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z7527 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1547 u90 90),(R (R u117 Z2766 117) u125 125),(R (R Z5574 u56 56) u120 120)⟩,⟨(R Z703 u110 110),(R u100 (R Z1865 u98 98) 100),(R (R (R Z3094 u28 28) u58 58) u64 64),Z6098⟩,⟨(R u91 Z958 91),(R u57 Z2100 57),Z3505,(R Z6554 u28 28)⟩,⟨(R u71 Z1172 71),(R u121 Z2535 121),Z3861,Z7158⟩⟩,⟨⟨⟨(R (R Z487 u76 76) u90 90),(R Z7592 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u91 Z1591 91),(R (R Z2848 u53 53) u56 56),(R (R Z5729 u56 56) u120 120)⟩,⟨(R u71 Z740 71),(R u117 Z1914 117),(R u126 Z3200 126),Z6178⟩,⟨(R u117 Z1053 117),(R u43 Z2196 43),Z3610,Z6698⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z2607 u98 98),Z4931,(R Z7238 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17966 ok17966)
