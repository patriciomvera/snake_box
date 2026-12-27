import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s13577 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 893021) (lf 126450682888216) (lf 1116998268757803072)) (node (lf 1400875) (lf 3547567) (lf 8412634117704157593628) (lf 1035953265466703962)) (node (lf 55530236715075) (lf 136347495104523) (lf 4832264236) (lf 55530236715075)) (node (lf 15973810407) (lf 136347495645195) (lf 112155286896692) (lf 15973810407))) (node (node (lf 153933775577110) (lf 3514795) (lf 125352782102552) (lf 112156226453576)) (node (lf 4228259887) (lf 3318163) (lf 3490021416) (lf 12348293132)) (node (lf 5436465225) (lf 136347495235595) (lf 102260621656108) (lf 5436465225)) (node (lf 892973) (lf 3489988632) (lf 8456421428) (lf 892973))) (node (node (lf 10478164982626875818004) (lf 3309863) (lf 1008892084880769052) (lf 1026943867054456904)) (node (lf 11437512784544503578646) (lf 3359091) (lf 6040223784) (lf 15569551392)) (node (lf 6241869853) (lf 5771788299) (lf 112156226453548) (lf 6241869853)) (node (lf 202317387923504) (lf 125351036813336) (lf 1008906378532159542) (lf 202317387923504))) (node (node (lf 10625756950164884652056) (lf 3522869) (lf 837755298638151708) (lf 1026932873683042380)) (node (lf 1564735) (lf 3539325) (lf 123151745351720) (lf 101166478655530)) (node (lf 1585320401323032608) (lf 1116998268757737483) (lf 1117019159478976556) (lf 1585320401323032608)) (node (lf 8523800631) (lf 864793387331960856) (lf 102260353335354) (lf 8523800631)))) (node (node (node (lf 352267) (lf 17181802684) (lf 1117004865827602456) (lf 8412634137495366893632)) (node (lf 26941055131661) (lf 3440973) (lf 1008892084881113116) (lf 126452293746778)) (node (lf 180325276262468) (lf 864776894657298443) (lf 125351036878892) (lf 180325276262468)) (node (lf 136904835916005) (lf 1117018059967332363) (lf 125351037042740) (lf 136904835916005))) (node (node (lf 12483526811) (lf 3211535) (lf 85765396955164) (lf 112158642372680)) (node (lf 3288703017) (lf 3514795) (lf 4832198696) (lf 101166478606348)) (node (lf 6510223433) (lf 105557411594251) (lf 105559156588588) (lf 6510223433)) (node (lf 1941733) (lf 4832165912) (lf 8456454196) (lf 1941733))) (node (node (lf 1286298) (lf 3522857) (lf 837755296490618908) (lf 1117018059967332424)) (node (lf 16644513974) (lf 3449251) (lf 136347495333928) (lf 15570026528)) (node (lf 53332690034775) (lf 8456142859) (lf 6040502316) (lf 53332690034775)) (node (lf 1007715) (lf 105557411659800) (lf 100064014434358) (lf 1007715))) (node (node (lf 55528357437477) (lf 3359035) (lf 8412580074508629049372) (lf 126450683035734)) (node (lf 69823350956063) (lf 3441023) (lf 1026932871938015272) (lf 15570026544)) (node (lf 6778806307) (lf 125351037042699) (lf 1008906378532012084) (lf 6778806307)) (node (lf 2039929) (lf 102260621656088) (lf 1035930175722405946) (lf 2039929)))) (node (node (node (lf 9961593105864873558022) (lf 14093884496544902398014) (lf 125351037190168) (lf 1026926274868363328)) (node (lf 59926403915789) (lf 3342673) (lf 1008892084881145884) (lf 9150621013826612281444)) (node (lf 51132727140365) (lf 1026906483658555403) (lf 918834384642424876) (lf 51132727140365)) (node (lf 16644907236) (lf 85765396856856) (lf 112155958018100) (lf 16644907236))) (node (node (lf 18143888236565) (lf 3490073) (lf 1026906483658653724) (lf 126450683002952)) (node (lf 3959857203) (lf 3457381) (lf 123151745122344) (lf 12348293140)) (node (lf 2031840) (lf 123151745122315) (lf 5771952172) (lf 2031840)) (node (lf 8523735143) (lf 136347495235608) (lf 123153758814260) (lf 8523735143))) (node (node (lf 6375612447) (lf 3440941) (lf 85767947190300) (lf 1035940071327055948)) (node (lf 11585104751532957843482) (lf 3187075) (lf 1008908577555300392) (lf 6308626468)) (node (lf 69825364418639) (lf 1116992771199516683) (lf 123151745499180) (lf 69825364418639)) (node (lf 991349) (lf 6040223768) (lf 1008906378532306998) (lf 991349))) (node (node (lf 56628540153895) (lf 3522875) (lf 85767947354140) (lf 1035953265466703958)) (node (lf 1581121) (lf 2952986635) (lf 125351037190184) (lf 127556100276286)) (node (lf 13134604257418382426148) (lf 1117004865827602443) (lf 1008908577555300404) (lf 13134604257418382426148)) (node (lf 25233924212) (lf 102263037575192) (lf 8412724206189379584058) (lf 25233924212)))) (node (node (node (lf 47832447049751) (lf 3195139) (lf 1117015860944044056) (lf 1008911878103760960)) (node (lf 11068532859376786292748) (lf 3391835) (lf 8412724189696705167388) (lf 12348194828)) (node (lf 6376005711) (lf 3489988619) (lf 100064014286892) (lf 6376005711)) (node (lf 15839346858) (lf 1026906483658555416) (lf 112158642372660) (lf 15839346858))) (node (node (lf 51129505521685) (lf 3473693) (lf 864776894657429532) (lf 125351037190216)) (node (lf 11363716796102272647188) (lf 3441009) (lf 8456077352) (lf 12348686358)) (node (lf 12765696388745191309338) (lf 102258474123275) (lf 126450682888236) (lf 12765696388745191309338)) (node (lf 7449747505) (lf 105557411594264) (lf 837769591081353270) (lf 7449747505))) (node (node (lf 53328528777241) (lf 3391797) (lf 819740898920677404) (lf 1117004865827717196)) (node (lf 103366643761306) (lf 3416479) (lf 1116998268757737512) (lf 15570763812)) (node (lf 53332555735073) (lf 1026922976333217803) (lf 1026943867054456876) (lf 53332555735073)) (node (lf 8121147479) (lf 136347495333912) (lf 100064014581814) (lf 8121147479))) (node (node (lf 26940786663461) (lf 3440961) (lf 1116978477548503068) (lf 1026943867054456922)) (node (lf 175926222913568) (lf 105557411430411) (lf 1117018059967332392) (lf 175926222913568)) (node (lf 1900773) (lf 136347495612427) (lf 105559156588596) (lf 1900773)) (node (lf 1040507) (lf 105561572507672) (lf 105559156654144) (lf 1040507))))) (node (node (node (node (lf 319495) (lf 1711434936395595868) (lf 136347495497752) (lf 105561572573248)) (node (lf 10994520702000933650442) (lf 3408201) (lf 8486421093999130017820) (lf 1117018059967332442)) (node (lf 55530505183301) (lf 85764859985931) (lf 112155286732844) (lf 55530505183301)) (node (lf 130857454854310) (lf 1026943867054456843) (lf 5771952180) (lf 130857454854310))) (node (node (lf 153933775577108) (lf 3383707) (lf 1117019159478976536) (lf 1026932871938015304)) (node (lf 7449485359) (lf 3408225) (lf 100059182366760) (lf 15569518604)) (node (lf 53331750395977) (lf 8456044555) (lf 1008908577555300396) (lf 53331750395977)) (node (lf 7315693645) (lf 100059182333976) (lf 123151745499188) (lf 7315693645))) (node (node (lf 10478164982626875817996) (lf 3408169) (lf 1026906483658686492) (lf 1035951066443415624)) (node (lf 12752191671) (lf 3375481) (lf 123151745187880) (lf 127554489204768)) (node (lf 6510321741) (lf 6040223755) (lf 1008918473160097836) (lf 6510321741)) (node (lf 1007735) (lf 136347495268376) (lf 1026920777310076982) (lf 1007735))) (node (node (lf 2617548835) (lf 3359031) (lf 8412553052910864777244) (lf 9150621000632472748108)) (node (lf 69823350956091) (lf 3359103) (lf 125351037042728) (lf 12348686384)) (node (lf 2097377) (lf 5771952135) (lf 100060390408244) (lf 2097377)) (node (lf 7986798679) (lf 102259413696536) (lf 1026922976333332538) (lf 7986798679)))) (node (node (node (lf 614411) (lf 69826438225983) (lf 6040502296) (lf 105559156768832)) (node (lf 24741897609229) (lf 3457357) (lf 1026906483659030556) (lf 136347898544218)) (node (lf 1663051) (lf 85767678558219) (lf 136347495333932) (lf 1663051)) (node (lf 136355080093924) (lf 125352782102539) (lf 126450682888244) (lf 136355080093924))) (node (node (lf 1278107) (lf 3293455) (lf 85766739132444) (lf 6040502344)) (node (lf 4362477613) (lf 3539297) (lf 112155286667304) (lf 12348424204)) (node (lf 12396644407632502292552) (lf 4832198667) (lf 1026926274868150316) (lf 12396644407632502292552)) (node (lf 1941709) (lf 6040125464) (lf 1026943867054456884) (lf 1941709))) (node (node (lf 12617752730) (lf 3309867) (lf 864776894657495068) (lf 125352782102600)) (node (lf 16644571321) (lf 3473785) (lf 8456142888) (lf 91262686642212)) (node (lf 69825498701915) (lf 837769590141796363) (lf 125351037157420) (lf 69825498701915)) (node (lf 1007667) (lf 4832264216) (lf 8412634131997808754742) (lf 1007667))) (node (node (lf 55528894308389) (lf 3391803) (lf 864776898818342940) (lf 8456454230)) (node (lf 69823216705591) (lf 3506559) (lf 112158642372648) (lf 15570763844)) (node (lf 1876069) (lf 136347495497739) (lf 100064014286900) (lf 1876069)) (node (lf 206716307161204) (lf 1026922976333217816) (lf 1026922976333479994) (lf 206716307161204)))) (node (node (node (lf 29139004465171) (lf 17249018081) (lf 126450683035672) (lf 1035933474257322048)) (node (lf 11068262641749675245580) (lf 3359063) (lf 1026906483659063324) (lf 1117019159881777254)) (node (lf 51132458639373) (lf 1116978477548142603) (lf 100061598367788) (lf 51132458639373)) (node (lf 16040681643) (lf 837755296490422296) (lf 112156226453556) (lf 16040681643))) (node (node (lf 18143888236557) (lf 3375389) (lf 85765396987932) (lf 136347495612488)) (node (lf 3959873587) (lf 3539301) (lf 125351036813352) (lf 15569518612)) (node (lf 12765696389844770185290) (lf 125351036813323) (lf 6040387628) (lf 12765696389844770185290)) (node (lf 8523735119) (lf 8456044568) (lf 1117018059967332404) (lf 8523735119))) (node (node (lf 6375596055) (lf 3457325) (lf 1008892084880834588) (lf 1008918473160212556)) (node (lf 11585104749883086422042) (lf 3219847) (lf 105557948629032) (lf 15569649700)) (node (lf 1843297) (lf 864793387331960843) (lf 125351037190188) (lf 1843297)) (node (lf 958565) (lf 123151745187864) (lf 1026920777310224438) (lf 958565))) (node (node (lf 88859811084653856798556166) (lf 3350935) (lf 1008892084880998428) (lf 125352782102614)) (node (lf 35738356162593) (lf 3489857543) (lf 136347495645224) (lf 15570026564)) (node (lf 13134604253569890156580) (lf 6040502283) (lf 102263037575220) (lf 13134604253569890156580)) (node (lf 17249018041) (lf 105557948629016) (lf 9150620990736868098106) (lf 17249018041)))) (node (node (node (lf 18143619768341) (lf 3318163) (lf 123153758814232) (lf 1026926276613275712)) (node (lf 11068532857727317475340) (lf 3440987) (lf 1008892086894460956) (lf 15569420300)) (node (lf 7449747535) (lf 102258474024971) (lf 102259413696556) (lf 7449747535)) (node (lf 1941613) (lf 1116978477548142616) (lf 6040502324) (lf 1941613))) (node (node (lf 51129505521677) (lf 3490077) (lf 85766739165212) (lf 126450683035720)) (node (lf 1387172460461588500) (lf 3457393) (lf 105557411659816) (lf 101165404782618)) (node (lf 12765696389844702937114) (lf 105557411659787) (lf 136347495497772) (lf 12765696389844702937114)) (node (lf 202317522370640) (lf 4832198680) (lf 8264979114614571089974) (lf 202317522370640))) (node (node (lf 53330676293661) (lf 3424565) (lf 819740900128636956) (lf 112158642487372)) (node (lf 12953559227) (lf 3441021) (lf 112155286896680) (lf 15569813540)) (node (lf 1585320401457348688) (lf 1116994970222805003) (lf 123153758814252) (lf 1585320401457348688)) (node (lf 8121147447) (lf 8456142872) (lf 8412724203990356328502) (lf 8121147447))) (node (node (lf 1333091880732508196) (lf 3473729) (lf 85770363273244) (lf 1035951066443415642)) (node (lf 1153027620231151800) (lf 5771558923) (lf 125352782102568) (lf 1153027620231151800)) (node (lf 1933541) (lf 8456421387) (lf 1008911876090232884) (lf 1933541)) (node (lf 1007707) (lf 112155286896664) (lf 1008911876090298432) (lf 1007707))))) (node (node (node (node (lf 106507) (lf 2105581) (lf 112156226453528) (lf 918839883140268096)) (node (lf 1523883) (lf 3457353) (lf 9150503880653881835548) (lf 125352782102618)) (node (lf 56630687899719) (lf 819740897712504843) (lf 6040223788) (lf 56630687899719)) (node (lf 130857454854310) (lf 1117015860944044043) (lf 6040387636) (lf 130857454854310))) (node (node (lf 1269787) (lf 3326221) (lf 136347898544152) (lf 1035940071326974024)) (node (lf 7449468967) (lf 3440993) (lf 102258474057768) (lf 3221520396)) (node (lf 5436448841) (lf 3490021387) (lf 105557948629036) (lf 5436448841)) (node (lf 7315693613) (lf 102258474024984) (lf 125351037190196) (lf 7315693613))) (node (node (lf 10478164980977407000588) (lf 3424553) (lf 85770363043868) (lf 1117015860944044104)) (node (lf 12752183462) (lf 3408249) (lf 125351036878888) (lf 15569649696)) (node (lf 6510321693) (lf 125351036878859) (lf 1026932871938015276) (lf 6510321693)) (node (lf 974947) (lf 8456077336) (lf 1035927976699035702) (lf 974947))) (node (node (lf 29140078338083) (lf 3408183) (lf 864776896402423836) (lf 123151745499222)) (node (lf 35738356211743) (lf 3383707) (lf 136347495497768) (lf 15570763824)) (node (lf 6913040483) (lf 5771952139) (lf 918834384642424884) (lf 6913040483)) (node (lf 7986798647) (lf 918836583665713176) (lf 1035930175722291258) (lf 7986798647)))) (node (node (node (lf 42334217805837) (lf 14093884496544902529118) (lf 136347495612440) (lf 1035933474257289280)) (node (lf 59926403964965) (lf 3539277) (lf 1035913683047989276) (lf 1026943868799320160)) (node (lf 51132727140421) (lf 85767946993675) (lf 8456142892) (lf 51132727140421)) (node (lf 15638249700) (lf 136347898544139) (lf 136347495497780) (lf 15638249700))) (node (node (lf 1523867) (lf 3408153) (lf 85767947091996) (lf 123151745466440)) (node (lf 4362477609) (lf 3391845) (lf 5771722792) (lf 101165404733460)) (node (lf 1540295950055694358) (lf 112155286667275) (lf 1116998268757737516) (lf 1540295950055694358)) (node (lf 15906676941) (lf 123151745089560) (lf 1035951066443415604) (lf 15906676941))) (node (node (lf 1540253) (lf 3375405) (lf 85766739230748) (lf 126452293746760)) (node (lf 1531963) (lf 3506553) (lf 100060390408232) (lf 101166478606372)) (node (lf 69825498701911) (lf 100061598367755) (lf 126450683002924) (lf 69825498701911)) (node (lf 811059) (lf 112155286732824) (lf 100061598629942) (lf 811059))) (node (node (lf 55528894341157) (lf 3473723) (lf 918820090991411228) (lf 1026943867054456918)) (node (lf 69823216672815) (lf 3539327) (lf 126450683002920) (lf 12348801094)) (node (lf 55531981545509) (lf 112156226453515) (lf 102259413696564) (lf 55531981545509)) (node (lf 206716307161204) (lf 1035930175722176536) (lf 1116994970223067194) (lf 206716307161204)))) (node (node (node (lf 29139004497941) (lf 17249018049) (lf 136347495645208) (lf 1116998268757950528)) (node (lf 11068532859376786292772) (lf 3424599) (lf 1116978477548650524) (lf 7852507216)) (node (lf 100344827939109294114947084) (lf 85770362912779) (lf 1008906378532012076) (lf 100344827939109294114947084)) (node (lf 15973843146) (lf 85766739034136) (lf 1008918473160097844) (lf 15973843146))) (node (node (lf 15944730714125) (lf 3391773) (lf 819740897712635932) (lf 8456421448)) (node (lf 1387172460461703204) (lf 3375473) (lf 126450682658856) (lf 12348686356)) (node (lf 12765696389844770185242) (lf 136347495268363) (lf 123151745351724) (lf 12765696389844770185242)) (node (lf 8523735087) (lf 3490021400) (lf 125352782102580) (lf 8523735087))) (node (node (lf 6375858207) (lf 3522861) (lf 1026906483658752028) (lf 1026932871938129996)) (node (lf 104466222637226) (lf 3375485) (lf 105559156588584) (lf 12348686372)) (node (lf 53332690051153) (lf 102260353220619) (lf 136347495645228) (lf 53332690051153)) (node (lf 958517) (lf 125351036878872) (lf 1035927976699183158) (lf 958517))) (node (node (lf 1491111) (lf 3375425) (lf 1026906483658915868) (lf 1117019159478976598)) (node (lf 175926223028272) (lf 3489857547) (lf 8456454184) (lf 15570026566)) (node (lf 13134604257418382180388) (lf 123151745466379) (lf 105557948629044) (lf 13134604257418382180388)) (node (lf 16712016057) (lf 105559156588568) (lf 918839882200711232) (lf 16712016057)))) (node (node (node (lf 1261025489527685140) (lf 3449251) (lf 1035953265466703896) (lf 9150620994035402981440)) (node (lf 11068532859376786243596) (lf 3490139) (lf 1026906485403975708) (lf 101165404733452)) (node (lf 7449862223) (lf 105557411561483) (lf 918836583665713196) (lf 7449862223)) (node (lf 893029) (lf 85770362912792) (lf 123151745466420) (lf 893029))) (node (node (lf 51129237020685) (lf 3522845) (lf 918820090991181852) (lf 136347495645256)) (node (lf 1499191) (lf 3482023) (lf 4832264232) (lf 127553683849242)) (node (lf 6510321755) (lf 4832264203) (lf 8456306732) (lf 6510321755)) (node (lf 202317522370608) (lf 112155286667288) (lf 864791188845625398) (lf 202317522370608))) (node (node (lf 53330676293657) (lf 3473717) (lf 8412535038512355262492) (lf 8412724216084984234060)) (node (lf 12685107357) (lf 3473789) (lf 5771952168) (lf 15569829924)) (node (lf 1585320401457348640) (lf 105558888153099) (lf 1117018059967332396) (lf 1585320401457348640)) (node (lf 8523800679) (lf 100060390408216) (lf 1026920779055136822) (lf 8523800679))) (node (node (lf 162730472685604) (lf 3506497) (lf 918820091930968092) (lf 1117015860944044122)) (node (lf 140750441922748) (lf 6039994379) (lf 1117019159478976552) (lf 140750441922748)) (node (lf 15839592677) (lf 123151745499147) (lf 1026926274868150324) (lf 15839592677)) (node (lf 1007675) (lf 6040387608) (lf 1026926274868215872) (lf 1007675))))) (node (node (node (node (lf 221195) (lf 1941693) (lf 1026932871938015256) (lf 8265060184905422045248)) (node (lf 26941055131685) (lf 3391821) (lf 85767947468828) (lf 1117019159478976602)) (node (lf 44535120453701) (lf 837755296490422283) (lf 123151745187884) (lf 44535120453701)) (node (lf 15973802150) (lf 123153758814219) (lf 123151745351732) (lf 15973802150))) (node (node (lf 50031738724379) (lf 3162383) (lf 85764860084252) (lf 1117004865827602504)) (node (lf 35737416605737) (lf 3490145) (lf 105557411594280) (lf 12348325900)) (node (lf 6510223437) (lf 102258474057739) (lf 918839882200645676) (lf 6510223437)) (node (lf 7315497005) (lf 105557411561496) (lf 136347495645236) (lf 7315497005))) (node (node (lf 10478164982626875768844) (lf 3457321) (lf 819740897712701468) (lf 123153758814280)) (node (lf 136902151184567) (lf 3424633) (lf 126450682724392) (lf 12348686368)) (node (lf 6241755165) (lf 136347495333899) (lf 112158642372652) (lf 6241755165)) (node (lf 974899) (lf 102258474123288) (lf 1116992771199664182) (lf 974899))) (node (node (lf 29140078370853) (lf 3424567) (lf 8265006121918684200988) (lf 125351037190230)) (node (lf 69823350956087) (lf 3408255) (lf 8456306728) (lf 15569829936)) (node (lf 6778806339) (lf 123151745351687) (lf 100061598367796) (lf 6778806339)) (node (lf 7986667575) (lf 102260353220632) (lf 1116994970222919738) (lf 7986667575)))) (node (node (node (lf 1207006483456303114) (lf 14093884496544902529086) (lf 123151745499160) (lf 1008911876090445888)) (node (lf 26941055082509) (lf 3178833) (lf 85770363387932) (lf 9150621011627589025888)) (node (lf 44535388872717) (lf 1026906483658555399) (lf 100060390408236) (lf 44535388872717)) (node (lf 16644907238) (lf 85764591550488) (lf 8456306740) (lf 16644907238))) (node (node (lf 1286173) (lf 3424537) (lf 1008892084880736284) (lf 125351037157448)) (node (lf 3691421747) (lf 3424613) (lf 6040158248) (lf 127553683800084)) (node (lf 2040033) (lf 6040158219) (lf 112155286896684) (lf 2040033)) (node (lf 1957999) (lf 125351036780568) (lf 1117015860944044084) (lf 1957999))) (node (node (lf 4228128799) (lf 3391789) (lf 918820090991247388) (lf 136347898544200)) (node (lf 11585104751532957909034) (lf 3539321) (lf 102259413696552) (lf 12348424228)) (node (lf 69825364451415) (lf 1008906378532012043) (lf 8456421420) (lf 69825364451415)) (node (lf 13651140118578578866226) (lf 5771788312) (lf 1035927976699150390) (lf 13651140118578578866226))) (node (node (lf 1368103) (lf 3506491) (lf 85767678918684) (lf 1035951066443415638)) (node (lf 106115691405495) (lf 2684551179) (lf 123151745499176) (lf 12348801104)) (node (lf 13134604257418382426180) (lf 1026932871938015243) (lf 102260621656116) (lf 13134604257418382426180)) (node (lf 206716307161204) (lf 1116994970222805016) (lf 102263037837370) (lf 206716307161204)))) (node (node (node (lf 47832447000599) (lf 17248821441) (lf 8456454168) (lf 105561572720704)) (node (lf 90673421184014633310388236) (lf 3359067) (lf 85770363420700) (lf 15570264144)) (node (lf 1933517) (lf 2953117707) (lf 1026920777309929516) (lf 1933517)) (node (lf 15973843114) (lf 85767946993688) (lf 1026932871938015284) (lf 15973843114))) (node (node (lf 18143888187405) (lf 3440925) (lf 837755296490553372) (lf 123151745499208)) (node (lf 1387172460461703188) (lf 3408241) (lf 136347495268392) (lf 15569551382)) (node (lf 104576584825608357357895706) (lf 8456077323) (lf 125351037042732) (lf 104576584825608357357895706)) (node (lf 7449976913) (lf 102258474057752) (lf 1117019159478976564) (lf 7449976913))) (node (node (lf 35736342732825) (lf 3375413) (lf 85770363109404) (lf 1035940071327088716)) (node (lf 104466222637210) (lf 3391869) (lf 1026926274868150312) (lf 12348801060)) (node (lf 53332689952801) (lf 102260621656075) (lf 8456454188) (lf 53332689952801)) (node (lf 8523817079) (lf 126450682724376) (lf 1116992771199811638) (lf 8523817079))) (node (node (lf 1884327) (lf 3408193) (lf 1035913683047874588) (lf 126452293746774)) (node (lf 175926223028256) (lf 102258473893899) (lf 1026943867054456872) (lf 15570026576)) (node (lf 15839592677) (lf 125351037157387) (lf 918839882200645684) (lf 15839592677)) (node (lf 140754200363192) (lf 1116998268757737496) (lf 105558888218688) (lf 140754200363192)))) (node (node (node (lf 153933305790484) (lf 3482023) (lf 1117018059967332376) (lf 112155958018120)) (node (lf 3288719399) (lf 3539291) (lf 9150620974244193681436) (lf 127553683800076)) (node (lf 5436465229) (lf 123151745089547) (lf 102260353220652) (lf 5436465229)) (node (lf 893005) (lf 2953117720) (lf 126450683002932) (lf 893005))) (node (node (lf 10477894764999764770828) (lf 3178785) (lf 85767947124764) (lf 8456454216)) (node (lf 11437512784544503578662) (lf 3539313) (lf 112155286732840) (lf 12348325920)) (node (lf 6241869901) (lf 112155286732811) (lf 112155958018092) (lf 6241869901)) (node (lf 1657385143260282928) (lf 6040158232) (lf 100061330079798) (lf 1657385143260282928))) (node (node (lf 10625612834976808796184) (lf 3506485) (lf 837755297430192156) (lf 9150593979034708475980)) (node (lf 12953559197) (lf 3506557) (lf 6040387624) (lf 15569911844)) (node (lf 12986944728738600452128) (lf 1008911876090232843) (lf 125352782102572) (lf 12986944728738600452128)) (node (lf 8523800663) (lf 100061598367768) (lf 9150620988537844842550) (lf 8523800663))) (node (node (lf 162730942472228) (lf 3522881) (lf 8265060165114212745244) (lf 123153758814298)) (node (lf 140750441906360) (lf 136347495104519) (lf 105557411659820) (lf 140750441906360)) (node (lf 131407277777063) (lf 125351037190155) (lf 105561572507700) (lf 131407277777063)) (node (lf 1007725) (lf 125351037042712) (lf 1035933474257174592) (lf 1007725))))))
set_option maxRecDepth 524288 in
private def p13577 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x67c16f42bd83a20af219fc0e7055d0cae0d4819485c704f40a1836c851b001c00480d28517049c0ad4115867e04543e3819b0f860b7c145828d04aa07540cd82c103f206a40028009066e0e2c144c06d013504563e1819b0016001409781a906d20cac0928103022a0a2416382a905c50cae1b5836506560764036876c85c70b8c0ba81c500da07ac19a4369801600141b4838906ee04940ec811503d60b1c14447c78336001400481a906620e0c036809b049a0a5c003800b02720df23e1c1a90f851f1638380988f871f0c0d5836e8f871f0c0cd8009000a01b404d82510e4609540ea80b50396080a3e1c1ab06591f060358170867f0cfc19280a906310cfe0cd8319035206ac3e08325068a0cfc1288069055205d4081833c8f83066c002800903520c941a28069012d1efe03481a50ea505de0d481768f7b07043af81f08f77078c0ec81df0d251ee63c681bc80c7075c03147b78f6e1ee4219806b08851ee6033806908a91ede213843100da10a2171c1a302dd018e171820c8007018c001475d8eba05823dac2a704f91ece05580f88f6306c407387668f5f1e0c0ba400380f2000a3d6c2c504b21dfa3d5c17b03211ea60eb820c8f4f038c39a47a584b202d23d1c06d034a05d23c4c1a50f111e86063878a8f3f02b407c47658eca1e763c180b48f3706c4106479981ce0abc3cbc0f50f2b09fc17641938e460a9204fc1930301000e04f80028f270374104475781b61d5a3c8c1a3020605ba3c7c0e701ed1dee0ea877a8f1b0aa415c478b842a07da354c2a10e4602d2047c08f0d511e2603481748f0f04940dd46b18e02083a356c1a1050d1a6635886ad00661a623c2c76b016d1e0e158825c8f0302bc00a80b68eff02bc05b477d83a203ac15e477b8e2a08fa3bcc2c504b208fa3bbc1d103d908c60f382308eeb0b0410f81ba85770aec160477385820ac40b7477183fa0a1a392c72505d11dae130876a8edf087c160476d83a207ac16282ad050e07240b8476b859e07aa048c1d504b20a1c04880ba8ed30a64151815c8ecf07741074765833a1d4a3b1c0ab0e211d860de875f843e0b2a394c72902691d7615382da8eb706ac0cb475981c2020406a42798e4609e23abc0ef01a91d5607080fa8ea705940b842eb854e0baa3a8c21504111d3e0ce82d48e9b0754160474b8582087c0e0413b829e04ea068c0e301a11d2605780e701811d1e0eb81d103f207b23a2c0e101ad1cce151815a826f052c09b4705816e071c0f542e581560262170c0db0411034e05880d285bf002c002812702290b76129829b058e07aa0ccc1a903310b660d5870e85af04f415040618162033a007c10f001d0046008806085a3067414342c983560822039c2db054e056a001c00300e5088e0fc8222857b07e438242af83f21cca09dc1fb027504de0fd8136826707ec099417383a605ca007c005001d02e60ea80b8816f075405b40bb83aa02ea05ac1d50169020e0048082841b07e410640cf83fa033a09cc1fb027104d60fd813481a707f406940d183fa03420f8c1d103e1083e0fc820e82eb074c0ba416f83a605ba0b8c1d302e10a56164829484cf0b24133424585920912117c2c9045d0aa616482ae850f0b6416b428185b20a1a127c2d9049d08d616c823480230b44008427f850209fa138c28104e10986140826084ab0a0412a42498502092211ec28104790a9e15482a6853b0aa414e423b855208ea145c2bd05150a1615e828485630af415841cf85ca073a101c2e104050b6e16f820285af0b5c10142c185ba080a150c2db0405073e16081ce847f075411f425383f61d12108c1f9042108a612e8227857a094a10dc14d0a91086615f828104fe03e2008c227002101ce10d80728003000400882290431092e150824a851f0044095828f044d1cfe39f80f88e8b04f40a481348e87052434647418e7201ec12382ca8e73074439c4291814e03e2139c0e301e909ae16c826a844b0a4413982248e7f0b1c13c41ed83da1cf610182c505b20b5a39dc25d048f0af4123473983ae07b2394c2e705330b6414c4703831205da0c1c1af03050b4e05680f4858f0b24163422b84560042120c1d5016202da108c1df029a084211fc0b10169088e111821084530b4c1144061847e018202fc05f00221c0c11f421b8482004410d822a8e070b4411342bb837a087e10f82ba8a9f07642a742e38e0607aa111c2e304460b5616a82028e0b075c38242698e5209a239bc14500b2057239ac1d70e59096616c8258843b0b1c10e827901e91cbe101815f0e5e0b5a399c1e104211cc602e80f684c70b94131472f85b20a8a396c1f90421096e12d80f7043a09e2395c2e30e530b9412b4727816e1c56101871504b508c600b80c084430884118429785ca0a5a392c21d04ce0302149c2e505251c8e164825a8e43079c096c01702591c7e0fc820d03760b8c17282b48e3b07ac38dc15b058e0b24152471983c2039c05f471784060abc38ac2c905b50a3e168828e8e27085c1044711840603d416b82d904ed1c3e06f82088e1b04cc101829705ca0b52385c1d103da05c416282ad85b20ab2384c0950e0f080c12982bd05b91c160f6820f0e070b0c380c2e505c507be0e881db03dd1bfe0d080ab03811bf609e81fb029204ca37dc0ab034202520f5c1d103d51be609281290cbd) (ReplayFast.packedGroup 6 0x7440ea85a690eb050c43a415d815a057244dc0e1046121ce0a688729133005c05941b9837203e2059c0eb01661c92440c19f1101225e0598230912b077c071827311271e5439648258282009c41247618ec207aa448c1a10541223e0c487a0902706844094707801a051c383809c8f7302a43dc401d802e0072390c14d0e411e0e035878306d122360ed8776911706a40bd4889848601f2443c06b009b07541608203056209840264885834a01b41568259009b21ac0b8404981c60842016c04d0092037401647af81621eba044c089011d0b8610b82e091070a840e4816e803b005400e822d0efd1ee60d081b10f721efa440c12703751c460ea87108e1707243854831906206f243fc21701be03ea014c0df01b600a243ec093045202d243dc1af0fdd1c5638a87f481fb037c07e48798356065243bc0dd00991a660d281a30a8d00d601a8698903f12ec25384d68f6b077c40f415d80ba1ed40ae4875824e05823b1c1a10ec521ce075822290e30804357486f892e051433f446788ce05140a0860e8f4b051414341738f4a07340b9486d83461e723b5c1db0ed61f423f6c4c30b5601a428347458fda1d142ac486b839a02d2434c19d0f391aee0d286ba8f2f0f64036841e8f1b01ac3bc471d8e761bc235dc06d0f391ace36f81f50da91abe035879c830701bc0c146a1824a070234ec78d02e91a6e0ec81490e39033e07580b3019d00d634e80350d3505f60d6817c8d3b00dc34dc6a100621a7201ac0350d7500ce359869b00661aba35ec037006a1af2264c4f9099201b425b45b380ce01a42d9461983421d2a235c1e90321106e0d0819d0a6d0fe61e983cf029a0f6a1cec73d015a1e5a08ec11d0c320fe402c846a823b047424d80570835047602e805b0739046e08e811b02b51fbe0d481968f3b1fbc0e2879c8fdf1fbc0f547f183421fc2433c1ab0ea10dde0e8814706ed21960d587928e4b077c392821090c71e5442b486182860a1a42fc0dd01ad21760138252839f07f405881ce8ffb02a40d087fc82c7085c0b142df82860b7a408c1f910211f860e987e090b704fc150480d810a065a3f3c80d0fcd1eee0eb87ba90b3037c0264855829a01ca3e0c0e30f8208fa424c06710a91cce09e8732902307ec0fe85ee8dc3038440846cd81c62042047c6e1011e1b323ddc7bb10911d260f0874890af038c07b4855902209e411f4853834e0272428c06701a51bc6033807a8dd3019c11f46c980ba050c091816081e71ba437880f30d910ba607180ce84cf099c17445bb816202bc2dd47798ef21ce2427c0ad0f311f2e09f87ca8ecf07ac39c8766909b039c15e47af8f5e02d2425c415027e1022424c1dd0ce9211e2b0806d0b6d04b60a7812c908b039c07a4825904a0b52394c1df029e1ca4106484382061e220f6c1d103d91e763ce81708e6b053c16282c305321c0439a8134908302ac37f815901f120fe1278276907b02a403f422582961052095c22502550db60e9836c8d631ac415a47db80da1f6a3f2c06b0fc91f6e3ed850c907702b40de4839850e20de13b87b28ed304f4129814900ba1da210dc14b04351cae19f872b0fa1200e0a588028f8b02ac3e2483580d20e8210cc219038120ce05586ff106320b407a478d8f1a07023d6c05d0f5908b612c822c905f1f4403384e2905b087c13d42dd83b20b72415c0ad0a491fce3f986fc905302ac05484d4904f02a40de47bd81521ef215dc0ab0575209614b8134904702b4257482182921c8240fc1dd0c61207605581bc90370a1c173820c8e4f02bc393481980ba03e240bc0ab043920560d68116902702a404a4811814e03d22d0c80f0b5205242d0480f829a052c2cd480d828604f42c9428b82860a2a405c2e302291c9e0ea8726901304a437f4807824e050c039473382921ccc37e480583621c7a401c14d0c1520063cb820e8fff019c05a47a9829e1ea23fec7610e711fee0d881ba8ff3053403147f7835a1c0a3fac0670fa11cde0a687368fe301b40eb87f08fe70a5414d47f18e721fbe38582c5039a1e923cec1c70f39010602c8040846f075411b823d0e46080c0e580b68f8f052c3e347ed80da01ac258425b802a015c12d465f8fda04fc09e865e8fdb19f40a186588fd7175c30a80e70d151fa6036806b096d1f9e2ca813f0b45114e3f384530282168a3f3c13d028a1142303c7e70c0e04fc30747e7827a050c302466b83ae19aa3f2c06d095d19ae0ec866a8fc704f4216446788ca04f4233474580ce13da22ac597028e115239ac735004a1d1210ec21d03d51c6e38d87388fc3069414344a780da01ac253466d829e19b23efc1c701691aa60ea86a88fbb02bc3db80b48fb701ac25c47d9829a08323c1c78301751f5e13c80ba8fab069438a47d380da1f4605780b48f9f036c3a847cd81b603bc06b425b81ce096a3a9c06b0ea51c5e38b81708f97077c0a782228f930bac0ad47c7829a199a0f6c1d903d91ed63da80f88e670a64399436d833a0db2104c21304111cfe39f81ea8f870784073820e8f831cac10747ad854e058212dc25b0efd1c1614382a1058a1c8c382479b83120602134c1dd0f35034e0698269047d1db60f5876783b216820f7c7ad03dd1cf60d8876687170674101437783f2075c0f6436d8e7a07c21b5c1d703b615aa1b4c19d0f8104de09e813685bf)) (q (ReplayFast.packedGroup 6 0x91c0c184bf00d220f20c1c739058a0ab40eb818303d212f438284c7030306440c0874483070a1439c82c5055a01a43df884303d2162c0c880a90ffa060c3a042858a061ce416582850a02040c3bd41c783f21f82096c88b025a0a4c27d416f838e05bc15b42938cc2157c34c87bd0c9505be12c87fe825b222c42c865481f703ec44581d1085204b445484f703f21ce416285cb03f212c4255847d094504b644580fb085204b434c88ad02de0a4c23586bb0596166410f839885271aec2d8416f82de151c026850c825b222c07d84290e720b0c14984e90fe204b42ca85650b221c841e6412d83ae10a439c82c504b214443f882c3052607e424c85690b3a0f4c09685a289d3222c07d84290e720b1412c851103f213a445d850289d3222c07d84290e720b1412c851103ae07e424c86a70f3a141a214c42909d213da214c5090e720b1412c85170852151228bc739058a09640eb81f90a2e069c24c86a70b561f442ed45178ab2050c3ee439981521a8a07dc0fb111613dc0f480c90daa0e6207dc0fb111607a428b88ad0192064436c454b9086163a28bc0fb111614262da85dd0fda157a235c1eb0d760daa07dc1e90a1203ec44581e90caa01a4064846b0db103ee0f480fb0a13032436a40fb8e720b1412c888b01f6144420340fb8e720b0c131821703d2142428b8545015e23ac47d80df01920f042a5889b01f523ee1bb844290c302a404e47dd91d61d1a2e5c7f110c2130a27bc4b909f61aec26544e989ee13a4296c1430a5910a62cb87f50b950e664548739058a09640fc83990fba221425f88e708511f761cf842709421e0425144078d5e1d1c21981470a050e6639c82c504b21d1c203839908aa1e043ee4511834a14440d188830a0520360d7880c91f307ec2ab486190c212fa47bc1430e9523d60cf86a28f7b04943de483f877a005428147ed80ce1daa072c0e502ed14460d181a50a2119560eb81f90caa23ac3bb452d83ae07e439c8777058a14b43f081a3095514b625981a709d112de25b80ad0a59024e41f8092812f02a404b476183421d8228fc5230a3a1fb428f452d815214b2479c19f033a1822454c19f115112164798495027e1212479c14702821962478c1a1033a12ca46ec0690e2d1d860548760831f23740c7473f815a1cfa15dc1a105751976092865c88ff04a4092847e8d331a6433081a70abd23be0fc81fb0d1523a6042875a903707e440d46f98df223a2476c1ab022d229e0cf88a68ca70514329471783a61c5a0bfc17f032d1d0e3a1868491d706840cf819d0a89214e006885291a3234427048e98c4e049c32248e7828e1f82468c14d09cd22062068415029e109243ac24300fd21be0a1813f028e1242217c3cd027e0f42060c0c1028e21ba145c457028216a20ffc2010522029c03388d08237050409f847e814710bc0a084ee80bf07ac16282c7055a07fa028c127033e220443a828b0382046c051805100bd12660a1877682f7081c0bd418f8cf2050424c40e583d2063a060c44f027e114200cc0e5003203022c3c58708991eae0d687ab02f9220e03587d08ef70494084415982b21e7a253c4a7103e01a427f465d8252197223ec1431119117622e847c839f07540e7416f838605ba385c0c7018507fe0e9888282df07fc385416783fa1dea080c10102ce05ba437c1410b25126e437813d0282126a46ec13d028a124a28ac435028a14520c0c1af03012096330814709391f1e0a788248cab23740a3865488bb04f423f44318862051c27444078b96051c22e43998732051c203466d8f8e19b22a3c5470286156a472c64302861892471c06709b923862c0813f0b09237e064887e91bb124c09f84808cab050432a48db81ce139a46cc2170e1d235e0d1886091ab1ba4278466d8cda19e2469c7e50981232e2cc81430b611e9e0a787a6918f07f43f04893912603da383c1a70e0d09e611f827904e5216e0cf885a8b0f05142c3482f9196231c1618293105e234c3f888d50ac5234e469850e91ab0f2c2c1812d0b09234e1dd8531025a14ca468c03b013920be2e188c7058a09642c4882f0a6d233e23a88cd8f020ffa21dc43b028214ca465c8cb0c951c9600b87249197163c35d853c81fb085c07e48c9833a1d1a463c1eb0e72076c2e4401d80b20072238c13d08e123160cf819d0c45230e03380690b1122fe45f84bc91831e1c36948bf80da12a234dc13d0d3522f609e804c8c77190c09e863a917721c444347d780da1f5c3d948b980ae03e245bc263112d22d605684e2916706743bb487b83f207ec31f482d8f6620b444f475f810221ea386c1fb0e191d160f5875f0e8922c60d1885a8dab085c06f80fe82af1afc36b81570da910863a3842090d70ab412c886b06d1216e0fd885a8fdb0524145478783ea1b3a3a2c19f0f0d1a9e3a287ec8d1b1244244814f093516862d0868d0b45136604386a6896f12dc05584d88d1b16c40a7859c8cdb19b434648af8fb6132c456c06900d614323c8c623028e11d239dc73b00fd1c160b287908d7b016400a8241045b08b401146a3824e070231bc473028218da34fc1d10e0900c635e86a300621a7a455c19d110d1ebe03587ae9153067427448a7833a101a452c0eb0421228e07582ae914304a40928652913f068440e47d983be1f62096c1df02590a260d28288913b) (q (ReplayFast.packedGroup 6 0x21e04385f7025a18bc06280ed042a06a438740ed818a18d4319853101da18c439c82c30e020b2c10f81b1057a038404385f703421d1c13480fd0c59031623780ed0c6218d40d881d510f61374298836b028218aa043c63501da18c40d880ed0c62021c070839d09b9021e0b780870bc2075443d85310156068444f882d05760adc12786fb013a020401d80d501ba11ba03bc077018905be4718530810f03b43da80b101c605bc3e0820f05ce0bb4135827f05d209cc043853082df03b40d88630825b18d4076863109ba1ee42984119834a209a076c4dd0a62160c076862f034a0da40d78885056e209a076c369035e160c076818909ba18cc29881a10ec205bc41340ed8a6218d426e80ed0342160c0ea8369035e21ec05480670ffa18cc44785f704f217840be861f025a11bc06e81190ec61d643844119828604bc31640ed86d206bc1b2836310f616fc29881a109ba02a42c181d500ce1fd412e825704c2089c10f8701013a18d40f0820f041a080c0df80ed00aa04640888155051d0da61b486330b0614c421986bb0c5d10ce2c185310fde02040c384dd00de019c05488130de2091412843698a6213742c1879b0c5e07340408432839b01ac40982510e460aa43ff81cd06d110ce26e85830f3618bc43d875b0c3e22ac09f862a88431084219443583a607542c4443389ae02a42954205829a225208bc205022d03ee07d881f0afa019c29542dd85ba22fa218c4310cda19ca089c1d3034e0ab412782870f12044c04e418580ea0612218c66d0e850ee605480ad077110a63cb83c2884f07640f541f7831207da210c0ad015612ca203c39f01560e9a029c14b00a507b623f8472836f07e40f687f9036e1c6a1e2c65d024e188a1dec1a911b109a63fd815504d10dde2d0826886d706843b7882686230534175c15b05d609a20bfc08502fd0c3e0ea84c485bf074c46b42dd80d601a42804223829a077c3aa82228517234c3f280690a09076e0ed839f00d60ed2142c0ef0e150a06102820701fd092e3dd872c83c7074c0ce81e2848f049434e422b8d62227a0ffc1f910a9078e0f181b103fd0876085873283ff053440d411b90de046a0edc06d1069047e3a383da8237091c08d865281f705ac2534065854e1cda02fc8590005014616682a70596087c162828105be0142027c1a511b9000e027806503b607ac162825900be1aec00184450f020f12001c04f00ca017c0fc81db009e07ac35d82cf04fe0b1412c81ef00061e040ce888d00721e3c1dc40038d76076c0f582cf04fe0b0c1318701000610e202fc1db03d60b3c13f80fb023e017c286411f83b607ac167827f033a1d1c0a08579108a02ac28240fb8896115c42280ab0865019603286bb0a32019435d80fb1192050428940fb8d7610d2032c1d306d615ac22381eb03f2067416382a10282159a001c44506061ec4001405f83d61aec162828b0d7603ec3f0404f809e047c03286bb0ab611140ce814500bd047e027806503a616c422b850d08d6068416287a501f707ec2d4404f81f6013c03281ab05c20dac2b981fd051622ca07dc06501f61f6c3b540fb8d761462060c1af10f101960328739058a096406088c908a6220c051c0a3028a1f8a067c0cf027a050422040cf8aa2051421f40c180ca232428a87f108a501960fc8739058a074c0ce8287009e096404180650282033c060856f0d761e041db40cf8ace1aec2894065809e019406084370fe21122060c739058a09ac3be80cf035e02043ad408383560b82032c4350fe2111a029c14d090d013e029888b00ca2094032888b00a601f402786090b2e120439c82cf04fe0b14127854503fe10c2032c04f1116014c330888b0fb9013e029888b050a209407d888b00a60a1422a8147091607640f582cf04fe0b2c10f82c5049e0c3c188819f0182033422180ab0dfe227c3d9821d0222047c0da804f013a0b9411580650496020a142c88b00a6067c3a382dd0b6a0a1400a842085bb1d1c24e40fb80fa222c0298469033e0ddc30d40c185861c0424584630f4e124a029c0530182067407d859881831ce4166822100a601f406082dd080e1aec1de883f00ae008a203c5030e720b3c13f83cd00ae0a4425f42dd8aee1aec29340c185ba113a029c053028e04fc06081c38d7610fa029c0530346017e35d874711f21aec3a3854f0eed014e0d1805f02061d1c2c740038ed602bc4268749108a0cfc38c81b300a6000a02fc1d100be07140e18772873307e415042dd8d7610f2149c1af030d0a1634f81c303961e12123c86f08b9046e09e811a8307067c403418183be21ca0bac19d0f5d04b6054870681f71abc275407d911604b403e80fb0d321aec35784b881f701f409680fb05620b2c3b640fb899616642a5850c80fb04b407d888b03061fc40ba807d0956150c3c6851d0f9a00940c0407d911605d43f8807d0a5a12c203ec88b02ea1fc439c82cd054e1e34035807d0a3e148203ec7390596091c07780c500de01f20c0c54105ba14fa0bac7f1050a23ac0ba84ab0f1a147407780fc82eb037c3f88739058a0ab40eb817503d212a43828181096905d63f88739058a0ab4438878d00d605d408185330a621cd428d42858fe20a1425588eb080d0a163f881a3050a0ddc213428583461fc420341c78e72071c1624183825a222c14287390596) (ReplayFast.packedGroup 6 0x6bc077885b11d2188a05ec0730b8608142fe864b025e031c320814b09c614dc46186d680e7192c0df82050bfa01cc05e882f0c9210d443d812d0bc6036c115826110ce23143c882028457233c2c4412d8b1201cc23a864b11460b9c12c88cc80e702f4417864900e604bc32040738c9601cc2f180eb0b1202bc325812d07fd01ce0a982050bfa02f44178649042a21944628623078a050c21a887b00e50816115812f040908ae1158648840b106c320843510f6081415a82db04ce0a741b1805b08ea217c31c802504a6021a1b1c43510f60a1c13b879f09c50ad6320813d0c710816320864b0bc614dc0558205010d099e070887b0b1222d4388422b8c9621ec0eb822b08361dda115c639027e23b431141bf837e18e20f2c1e5036208aa0fbc2670af607dc2d685070b6206c444f82b50e020dda133c4c304ce222c35342678a0e02a401e85af06c6099c03a43638a0e02a40fb85ad007a16bc36580710ad2099e06386ce83ef0d8c0fb82670d4e16843684363807a0abc2d741f7807a16bc0fb80c706c507de01e85af0986085428381f70d4e02a436743638ad201442ce8017007a16bc0fa83110d4e1ada188c1f502ed08ae073822a85eb07ac16282cb049e087c179c6fb0ebe227a01ec88b03d2141c2d581a5007a03ea149c06f052500f62d7811f0b4616c439c874705861f9c380859d0f5200ee0d788e8806f0bcc0d2806d015602740ea803b017600dc01e88388077098412c820304ee00ec3d942f380da06940ea825104aa089c391827b017602d43d981cb0072080a176c3b9080d0ba605480670e761ffa0e4c783039222aa170c88b05bf15c42f8852300da2214121883d09a10b5603580ad00fe21ac12142bd80d6029c4428874855f06240bb424b84b2220a10ec06d02cd06d63f9882081d301ac1d8405182460f6407483d500a2048c1ec80e90f560f52091c123079604a409783d282470f6c1e781df036a0f54097812307a60fe415083d6836b092c0ce83db079e077c0da83d307f21c7c0d78879043a0f42125c16b04950a8618882011009092e12583cc824704bc1e587f7079a0f4c0918143079e0f6c0ccc19904d106d6074812f07b103a60f483db07b203a41e483b500be1ce416280ef078e231c21781ab07a2050409e839111b20f4a074c3b507b2075c0fc82f505e61ce416282cb059e087c13f88ed079a239c16f889f036606d440b87b301d20042125c3cb07420f540ed81250206068c34e80a90769047e077805e80a3047c02883ca823f0f340cf8391028e047a028c24b0596087c028424b884e0f3a028c3cd024a067c0e0824b079200bc17980f1077a0f4c0f8814300a10a560a381a70541098e45784fb0abe019c2da41db83b60a52125c0ad0741073e0ea8714832306840ea806706d61d7c384416d833a01ac44381cb0ec904ae073880081f703f413180fb02da1aec09580ab015212ea0b6c0fd04c6067407d816d01961b3c056879d09fd05b63ce84a081f703ec12580ab015a12b4131828b01fa07640f882c301f6092c05580ad0942098c0fd836d02821edc0c880cb0dd605b40e7887709490a561e083d500ce0eba131c4210497032c0c886e481fb12dc07e812b81961b3a087c39f0ec60e9a007c10f0256003a0fec1d30e9d06660d7879a8317019c16780a7049201fa079c067014e0ae406cc24500fd023613b82b71081018609487328097018424f804b02821a1a025c4fd00961874030849f0ac2029c04688b9084502362b085b703aa09dc12c87ff03961ab2030c5b7011a0384343869300c204fc33188150cea053c025861d031603ca030c06103421582030c0610be6023407080dd0d26035c012868703f6075416a829701b204d2046c5610d26012c30e80ab01ea09d438086870cea053c12540618d2616dc030804b0c3a02ac2b040618096187407180f504fe0754025861d01c607f407a827904ee09ac0308199040602342b041998332211c40a86908333198c09f868681b3053c33a40b983420b82025c19904c6085c06d804b0592198a025c5b7052a127c15e82950ac2127c2db804b0bbe02bc1578691108e00340a380db0172097412f822704760a240228081004a0362170c7f500ce09741138860855f06a417082638be616dc14a804b0bbe19d4211849f0f02095c13182af112d0a562db82950cea1a4402585df015e06642b084230fa6095c131823101c2237a14ac3bd033315840cc81a10b6e0754347804b0bbe1a4c0fc82a1052a1a1c21188210ce90abe075869283331a3c09e8686809704c417686870332037c02580250cea0ba409a813f055e198a176c0ef0be616dc058829b0e4613f43ff856085d3053c34941998b6e06643488561108e069434380ef0be6127c0a08166833303bc2b084fd093e17cc2db80670332020406980270d0d066627e85610b6e1ba412b82970332042c3438141004e04e216cc06710250af600a8422855f085c16c428f83aa1dc2139c8db099909a60a687c90fb1099e2bd80ab0a0d058602c814502c103f613384c881df1f3401580ef01fa0a14098426784ce16cc3f4850a844b0894212426789f216cc2ae42118342209a0dfc14f010d05be12b82630462021a096c725010d02fe0f080bf04ce0aba076c7310f2a0842024c8630091021e0438582818b02a4038871d0fe9)))) (q (q (ReplayFast.packedGroup 6 0x38c135827701ea215c06f80a70662017417840df863e1cc41774063800e0024031833681270b8419380050012043419c831b00ba029c03380930521034e1948353000e002419d80d30173019c18e4063869221441914061800a00240c04041808204bc1a3806106260cd400280090172018c06d835b051a09b4113828911160e2205cc1150356051c1b840638e260102030c321066a01041de8389001207341a3404180c601041c6806300820d1c1c08007001604dc14d829f0e4609c4146835b01de0d4419a87f50641010600380b9027a0454030804105f6094c14f8271051a1f3c17b404180c204f408a800b000e010437e813706f50106003829f047a09c4020828d042a037c1aa87930615037e10a800b036a037c1a587930609037e10a82850e1e0c1a030c00b0682018419e40b986e60bf41a18215000e02e41ab828d04de08ec020830d01be219c17181150e1d02e61a182fd042a0a141a6801d061a1c3c432880a80c70e141be8375000e002c0fb8063050a0b84146826f053a04ec1c34063869e0c7c0fb800501720cc201ec8ed007a1aec3b3403d8596087c1628165007a1aec4658599118e23d42b980ab023e15fa01ec18300fa060c02f87f1007a03bc0d5880f101a018a0c1c1830fe2071c0fb813d0af1060e0eb81eb059e09fc165821f034a07e43bb87f1108207da0b2c6bb03ed02d605a81f6809f059402740cd8d1a0534066417f8d4e076c02c87b682c304a40b0415b8342073a0a4c0a910a5050e0e9830e819b052424b40bf81da02a441540798d821b0c03c86c4813f02bc39580e70f3201e405f4027829a07e40138183004e049c0a68694804f009c0d58145019a05340ef815b0286074c0ce809f1035050e0ad80270356050c0a280cd00e604a4134809f835e1d6c0ca818702fe027a0adc15b028606641518737083a074c0ce81a7082506660ad8143028a07e414c818b10ba1a020adc143028a078c0dc807282872054013c143056a009a0a1c14502b60ad40a1415b805e05140fc815b0b020904455807282b705140a681f90252056c151818b0b2e0a3c35e88a6828718242fa88f303a604a40ff4027828605140178027036e17d40948198836f009c0c483110f15050e0998145029a054c37c815b05460a6442e8658826705140a681b6804f050c0a9811b004e04ca0a1c483037211b2013c14d004e2174394829903620a8c312812902b504ce32b81b90c410436028810f021a0fac1f881f9115604cc170813d07d1043609982e1021a0f940a18127033e01440ea83f103fe0f9a086c1dd0fee04320eec3ed02660b841f8824707e204cc170804d03ba04a4402820105d5091e0a683e68317074c1684133825e04361f7813307d606740864133809a0fa40d4827305c20fbc1f3824705861c04162829907e2053c3d481af0656042c09981410726236408783b707c2062c028427387de0f9c094869b07d1091e1f8873907dd04360868050840706740818246809b0144150804d0806222c039810d8d5e043a026c20300a209cc1ee828507c60a841dd804d0352043c3a8806701be059c1ca814107f9013610183bb04e60f7414283e305420144058887b00e601b444280b5009a0adc12e82b1044e043c409808102190a860d083ba84e7014443d810f0776068406281cf00ce1fd4054840104ba0ac4113821f012a02040868223855e01ca086c0a9034204643c481c1035e04343ad83fa84070fcc1dd8051021e019c05588c082e70ab40358172821f07f4087812f075a04f41d541fd8762043c100805111160ebc0ed879c83cf06940264135826a0a5c0fe410f83ce0e9c028888b075e0ecc0fc810f071e00dc1cf410f91160ebc0ce83b303f2079c44583af03a60b041138203074a03741d3888b075e074c1cf81db021e1d6437d420380a2076c0b341e7876607e411183b100a2222c1d781d3073e076c0d2820304c2079c3e983a283cf014414281e68447222c1d788c90765079e0b383a4837304a40ef814d0541064e0c9823e834f07ec3e3418183420b9200cc1e70031010600a8145008103b625481b904e6134c06f812d01da219c26d40ed89ce06e413984d301be04b410a808705ea138425e80ed099e07540a181a70446060406384cc84e70ea417a84e101da133c043805d0092139a076c3a9025a04bc25e80ed099a02bc04381d5037204b443d84e109ce2344392827309a60854432818309b503b6043812d050a134c1b480e109ce0dac07684e086d704b41b484e701c212f40dc80dd010e075410982090336219426d87cb09bd0da6096828509a606e442f84df004a021c17a876909c106e60dc81d5097906e617a84e10482134c215805b09ce021c46881df028a21ec1b582030e5e206c13f81b885eb04bc0964241897a139c215812d025e0ea42708087002a1cdc17a82a3099a09641428241099d0bd609683a9025e0074270412d825a222c45f8072825b12f409684e509b60da4269886d00e6139c0eb82f509510da6096807d09c904b61b4812c86d706842544369897a139c27287f109510d9630080ab0a750d8e0d0853a85b7068429e42b580b60122133c0dd01a908ae09388f6840b037c3a841bf911601ca096c81500e502f60d0850e80e718e405e86490c96075c03985c303d60b0c38082c7040a17f421a80870f52) (q (ReplayFast.packedGroup 6 0x26604c8095035614ba04cc2bd01d9025643d80ed11560b74076806f033602fc43582b703820444352406f81da01bc047c1a900e501be0d5808f00d6002c037852f012a14d409386b2812b04bc005406f811e0754005819b10f602a44428243056e1bc4037812f115608440d780950f72061c472409590f618a41158646811f002c103819b0a02219c0d480a9086a1604005887b045604bc0fb4089825e191a005c00b001e07c4165821f00e60674044811f01da1abc280807d00760842044c0fb001f05ac0df400b8b1a002c1b2853b011e003c23c8363001618040ea887b0112059c3b187090bce0384040826681130224313813f0c79023e033812c8113205400580fc801f14ec005860110f600dc03980ed011e002c30080ab10f60642005c53b0342163400785e7012a002c10e80728017205400785e70a76002c23c858d0c4e03b43748229011102560058479011f050431e400f801611e406d800f028a051c3228627042e0b22007c53b0342163443d874d044e003c04785c6801f14ec2c6875701020b64076400b801e179c07785c7111601cc005864506c6163431e853b03aa1f4c3918098801f03b42c6800b0c8a14ec04a813d0c79002e1b1802f0b1a054c00585e7077a01cc32780ed02ea01ac11f825d044e087c29d80a9023202740e081b3001d002e2c6853b009a002c07080ef0b8e02bc1de807302de1f4a005c00b10fd023e0e7812c80ff096402fc88301d900e6047803909b21aaa029c0cd0d1a014c247404b8b3e017c306854d00fe19c435d804b0cee07e404d82130cde0236442808d012d026e03f86710a9a01b402f860d015619dc13c85e903f200dc2468865012e194409f866880ff1534276859f00ce017c30680a700fe090c124824f057e0bca02fc4ed0a9a017c174859e80bf167c02f80af0162173c14285e880bf167c05a86710136012c05a867100be07c41628259014102d6072804a814308fc07785e8813701ac276409983f60b5a04bc06d03cd02560d0806702cd00460d081f1058a0744143874703f60102002c0050021024e03580ec8117075409480828113019c0a4408381521862038c07100b2015c307407187ea016c207406383ea1b9a030c10902e60a0a02ac28b0da5010e41488230a51010631f80410d1607c4162888b0d0a16a444285568083015427a804100c2223c02185a880c3185c0208055031213d420b817d025e196c33f86c900ba0aac13f82910aad015627a868500c21a1427a84170b5204bc42c8497093600540e440438bb202bc02a404180821a1427a8689031a010c34287a100c3185c16a85a8808717642d48071049601ac4444041835213d402085a900860a142f780b100ab0ba42ab40438d1213d42ec80c50aad01062d48041024a205432d40418c2e13d405680410402070415c824500fe019c2ab4041882e185c27a80ad007e19fc0ea804300ae125c020874b1022011606e82088087185c27a80ad043201060d08556807f04a402e8819043209f410087ac8013068402d80088073023c044808b0d9d004e0fb85bb0169002e07780c880030004445841e8003109400281f9033a01440ea82ff00160e6c01f80390082018c0c5839904c20adc17382a90176010c009881b041e015402681010eea1c5c0de812102d20284000404180160e6c0a08414807f002c01f8409035606bc0ca810b073610540a0819d00a20754440870c801700fc20481f9033a01040c582e70015010e3ef8050801701040d5800b07ee01440ea88d908321054112870d081a042c06087d8808306ac00583f711b2106409e8414807f05ac1e1842903fa02a41018402807303a4028400b91da01440ea884b082a07ec204819f050e0adc0fe80ad0d42100a004c7a5106d001e03481a5014e09fc12a86cd01ea02543ac810c800b00e400282c500810016002804100710016003824f007e001400481810649001e4768039058e0a6412781d1000a0024445800705120cb4458832e800f001c005836f06fe04fc09c403f807200fc020c1eb0072075c0ec837a807f010401f803900be010c44583328087010c0d0803900be0b14135828d008a222c1bf404580720b1416381d103f6216c143813d008a222c1b7404591160d640418382808700e402f888b068900fe02082c5049e00140048043063200fc1924043858a03bc135828d049e0c6c19381a100ce0014004809680830cec19481a1000a002402082c5049e02e404d4041807207ac0ec835c80730104030803905f2010c00a833a808700e40208043008a04bc1af404580c2001c0028145008a08e4113804100720c741948005001200fe0d080a9013100e601c832500720184003800505e2015c00a803f047609f43cf831680730184002800901560604113827b01f2015c177809300720142049c06700a100e60ea80ab000a00240c0822704f603e4128872310fa02ec0e5803901250186030831500c20c34002804106120c0c0048181049a0a5c003800b02760c2a031c1d30715010e030831300820d84003800507020504031804300ae0c02031c06106260504003800b04660a5c09c406180c6002c0038061049a0a5c068838080c3018c19a804100c20d82068c37902760e32049c0050012024a031c041025e018a049c1a10f89018e43b80d3000e0024049806301a2) (ReplayFast.packedGroup 6 0x3c009861500ae005c00a87ab090a19640cf8237008e00342aa400f8026005c00a866b003e008402b81eb001e0b32010c0031116184200fc013002e005400181f1058a0b3444282210046015c29440178022169c00980030af2015c33580030af21cfc2604013885a004424a866b03d60b14228888b003a124a008c12f00130024248843f085a11440018465000a03cc4044009800600440048529002200242a880110012010402d8145002603e413e82a7000a04a410d815e8027000c02140098082000c00485a703ee15e402d87b304fa0a9c0028161024500260d081f900060754004801308ce046c0a280370cf206b4381867b00de03cc051401383f2004a004c615001219f2009c1a103aa0a1c1518277000601c43d9860f00260fd2008c1f1058e0b1400181d1008207e400880170032007c23380cf006e063a00fc18b1122154a00bc4510386124a008c0410022154421f81330a91004602081f1059e09fc165821f0006005c23284911082004200bc01703f207c416281d103421e9200bc16b003d002e3c685208007222c00180ef0042005c00581f1058a0964012855311aa17aa012c021002e002c14588688043005c00581f10082075c0fc82c7113a114428282950b260084260803b0ec100860778002803f222c33c401d80d621aa00cc505007a169200bc003025e0a140208017081e04342058027072d005e0978003000a031c00b8053092204a4377401780060a140028017025e006427782e101620ba42a84019802a01640b082a5045e008a00bc12f00060a14228856f03ee166c01380408017010400584850aaa13cc05481a10b4e000c07785ed0dd209740d5821f101a06f2005c4f30aaa068444e83990e46169c00186e901de17b2001c00b0006169c2eb80af0aaa0ba4279401382c20012001c88b0006174c2d2849303de0054208400b825e004c00580408027166c2e68665090e102c3c08059002a08b2007c2210045002e007800b08a2159c02880590e6e005c152822f0041002e00781f90016004c00a845b1132118406d842d0032219c08d401982b610fa009c1f9072e0f7c0a2810f02b60efa005c00b072e0f7c0a281f90efe1c9c12b819b0e0222943e7810c8017004c22d801700161dfa009c1f9028a016400e8737054608d402380910a25003e0fb84910ba2103c00a8781002e002e12f8221003d0016005812f0032003c0098575010e013402e8025009200142b64025801e163a002c00f000a00943c980130b0e006402680ed010e15d40a6815c800b021c00c800f000a004c2ba800b0b1e077c0a6804d00ba07cc06180e11125004e002800f003200940058215050a013c2c7400f801e004c002800b00be17fc14285e50162021c0268215003200943878477002a02dc326806504bd004e02f802f00e601a400c887b033a01fc00580ed005e01cc012887b042a004a03fc8bd0bf1017e03f801901da02b4044808f04ee017a047c00f03aa21ec31d82868113003c0d0853880ff0094005870300d203b400c887b00e601ee0ce80ad10d622ac13b82b702b20702034c02500161c0c03f405f9032013200cc00b001e190c012801901da07dc02f85fb033a003c321806b015a21ac12182b700f60a4c41d405f801607dc012887b042a03b4009c8ab0e1e023a002c00b00d2009400c800b000a03b402f806b02d6013410a8025010e022438780930c8e170400982df04ae03ac45b40938126172422c85b903261cda049c01d002e11ec059845e8113002c00280250f9d017e0268005001600942c781f70ac6021c44c87cf0ad90016034800b004a006400285750b7a17ec2fc813d03aa21ec29287d50fa50016002858f0b9202bc323887b05b6017c354813d0081017e002858f00be01fe049807280bf01a4017c0250e06002a002c0950112001423981f704b60132002c095001602240fb80af00be00bc1b38069004a021c002807f00331c0c039400581ce099417387190462006419f87c3014a0544002407f812a022403f81f680bf022404a80e700d2002c07b827704b207dc02f822281130254044806901da0784073800b10f6213c05682d3025609dc13d81af043e02640398189030902660c58155038102562e0887b0a1e06fc0468562811302f4034841b03c2039c005818901da02b440081af030901a600786430b8a19340128087012a0134034889901110256007864d0c86021c0a6800b0b8a08542ff858b013e03b2044c7930bc901a6007858b0b8a190c00e8476809f1c3c2b6844d004e021a007c00f00d221ec03980ed009e1404034807302da03b2037c1b1103901a6034806f00160854012870f08f60514044406f80d2180c034853d0b1e03b40798067014e0af403982f301b20942034c06f00d21402037c06900de149421d8025040a002a047c637028a11c2037c0ed0362080405681bd056e0ab43a981be80d303b43dc81be804b01a40d5802480d3023c2c74025811e1404037857510f606a421a8099004a038404a4025835201cc0478069040e21ec06b80250b0a238409a4099835210d4037808f0aea21ec04c820b11c20aea04cc1a9086a023c037857510f60256470876280d3023c28081a9012a03b4039806f017e023c43d80690ada163c36681ab04ee044c2c0409580de15d4047c08f00de025404c81ab0be9))) (q (ReplayFast.packedGroup 5 0x3c0bf80090d4d004603c817f001f1b6c36f80050db9002609e8008801b222c07d81630261002e0fa812f042a0a0407f870f01b600a40428035007211043db81568013000c3ae40078d72006c3634005820e0012001c1290009000600188590001000e0058009000e001430980030c16041402180628017001c001800b000e001400486130c16041402088030dd9002600380030012184400284d5031215e40be812f1142181c3078697011614a2004c00700060024005c12f0c1d00260028129000e13542bc800500c2040c4768604800f001c004888b0b49002600384c1015a000c004828b0f0d002600384c1015a0152003c00f001a002c00380090082000c05780e70e4a0abc333400f801a222c007400d801a0024008804080170104004800d001600460fc808c8017001c004805d0082002c05780e70f1e1c9413a87010e7a012a005c0070016002402e800d008217540d8882c8013000c008800b001204bc2e84009801a01040018009025e079433d40098022000c00482af0cf10046004800d00da010400080ab04f20b8406e84ef039a007404082770dc20352007c00b0ba50036004800c800f010400983bf001e1014000806d021e029c13c810d01ba001c15988430009003e1df8003000206ac00780450021003e207800f0027222c2084011821a038c424810e801f0efc03681f900f6043a005c00900160036002855101e20efc021803e8017002400580ab09e2019c21886d0801705dc02080030312001400580e10006062403b400b834202ac4198831025206c433d4009825e000e001888b01f5000e00180090082002c25787f10981002e001800902d60104000811f00fa06ac46c803d00160062004c88b001217ac07785d30aa613c4001804103ae07ac16282590fea1692004c5a509e2000c020855300ce1de2001c555001a175c00185a700121a0c32c87d304ba0ac400281030f45003600680ef001203ea006c5ed0b4e000c32c80090d06068c00281030f5e13ca004c555113a000c32c8005024a06a447780010012038427980830cbe236406580c30fd500262aa8005035222740018659024a23bc00084f31066020c30a88d90cbd000e00188150d05000e00480030bda0b9c15b819d008207e400085550b4e01b4007823f012e09740d582b1001a05c40dd889f038a1854106815511b219f2007c5550102169c0e684f28007045c001400d835e065a004c5a7003a13ca001c8650003000c004800d025e0002006c00d03e20b140f48003001e00740fe400f80060142006c88b0822000e008800f001a1a0c00980030c2a015c00b80150fae1552006c0030022) (q (ReplayFast.packedGroup 2 0x1437a4003801200b40088007005600d4476800303d900260fa800c800f002400386b48013002417686e280270034004812f023a098c35f81f50d810046097800c801f00c4019400b829e052c2444009801a0024005817b001a00240fa821501fd002600687a110b204bc000807502f207ec008814311e2) (ReplayFast.packedGroup 0 0x600b401581790002004400780050016004a002c6f70de6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13577 : (runProg 6 (evenMask 217) (s13577,get4 s13577 0) p13577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h64 h68 h76 h84 h86 h90 h100 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u75 := (R (R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have u105 := (R (R (R u106 (R (R Z2187 u74 74) u98 98) 106) u110 110) u122 122)
  have u108 := (R (R (R u106 (R (R Z2188 u74 74) u98 98) 106) u110 110) u122 122)
  have u44 := (R u108 Z2242 108)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u41 := (R u105 Z2083 105)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
  have good : Claims4 f s13577 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u62 Z3191 62),(R (R Z4844 u76 76) u100 100),(R Z5596 u100 100)⟩,⟨Z1023,Z3620,Z5006,(R Z5823 u109 109)⟩,⟨Z1715,(R Z4043 u76 76),(R (R (R Z5196 u86 86) u90 90) u100 100),Z1715⟩,⟨(R (R (R Z2660 u99 99) u113 113) u123 123),(R Z4643 u109 109),(R (R Z5352 u90 90) u100 100),(R (R (R Z2660 u99 99) u113 113) u123 123)⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),Z3337,(R (R Z4893 u76 76) u127 127),(R (R Z5655 u100 100) u109 109)⟩,⟨(R u7 Z1137 7),Z3756,(R (R (R Z5057 u84 84) u86 86) u90 90),(R (R (R Z6936 u28 28) u70 70) u80 80)⟩,⟨(R u56 Z2036 56),(R Z4183 u84 84),(R (R Z5227 u86 86) u109 109),(R u56 Z2036 56)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R Z675 u30 30),Z3505,(R Z4930 u86 86),(R Z5687 u100 100)⟩,⟨(R Z1364 u28 28),Z3833,(R (R (R Z5080 u84 84) u90 90) u109 109),(R (R (R Z7409 u52 52) u80 80) u82 82)⟩,⟨(R u62 Z2358 62),(R (R Z4279 u90 90) u107 107),(R (R Z5260 u86 86) u109 109),(R u62 Z2358 62)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z4778 u76 76) u86 86),(R Z5447 u100 100),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z780 u8 8),Z3570,(R Z4971 u109 109),(R Z5742 u127 127)⟩,⟨Z1553,Z3879,(R (R Z5131 u84 84) u100 100),(R (R Z7633 u28 28) u88 88)⟩,⟨(R (R Z2480 u44 44) u64 64),Z4463,(R Z5305 u86 86),(R (R Z2480 u44 44) u64 64)⟩,⟨(R u57 Z3031 57),(R Z4813 u76 76),(R (R Z5523 u100 100) u107 107),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4857 u76 76),Z5602⟩,⟨Z1079,Z3674,(R Z5022 u107 107),(R (R Z5831 u109 109) u127 127)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z4071,(R (R Z5202 u86 86) u90 90),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨Z2694,Z4687,(R (R Z5357 u90 90) u100 100),Z2694⟩⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z3384,(R (R Z4905 u84 84) u90 90),(R (R Z5662 u100 100) u127 127)⟩,⟨(R u56 Z1195 56),Z3763,(R (R (R Z5061 u84 84) u86 86) u100 100),(R (R Z6972 u28 28) u70 70)⟩,⟨(R u56 Z2047 56),(R Z4203 u86 86),(R (R Z5239 u86 86) u109 109),(R u56 Z2047 56)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R (R (R (R Z700 u70 70) u74 74) u80 80) u110 110),Z3515,(R Z4938 u90 90),(R Z5696 u100 100)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z3861,(R (R Z5086 u84 84) u90 90),(R (R (R Z7486 u52 52) u80 80) u111 111)⟩,⟨Z2402,(R (R Z4311 u90 90) u127 127),(R (R (R Z5277 u86 86) u107 107) u109 109),Z2402⟩,⟨(R u57 Z2942 57),(R (R Z4786 u76 76) u90 90),(R (R Z5453 u100 100) u127 127),(R u57 Z2942 57)⟩⟩,⟨⟨Z877,Z3589,Z4985,(R (R Z5791 u107 107) u109 109)⟩,⟨Z1563,Z3883,(R Z5142 u84 84),(R (R (R Z7730 u52 52) u88 88) u111 111)⟩,⟨(R u57 Z2516 57),(R Z4491 u100 100),(R Z5320 u90 90),(R u57 Z2516 57)⟩,⟨Z3071,(R (R Z4818 u76 76) u109 109),(R Z5554 u107 107),Z3071⟩⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z3234 u64 64),(R (R Z4877 u76 76) u109 109),(R Z5626 u109 109)⟩,⟨Z1095,Z3696,(R Z5029 u109 109),Z5855⟩,⟨Z1939,Z4099,(R Z5211 u86 86),Z1939⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z4735 u76 76) u90 90),(R (R Z5364 u90 90) u107 107),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z653,Z3437,(R Z4915 u84 84),(R (R Z5675 u100 100) u107 107)⟩,⟨(R u57 Z1242 57),Z3780,(R (R Z5066 u84 84) u86 86),(R (R (R Z7072 u28 28) u74 74) u80 80)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R Z4227 u86 86),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨(R u56 Z2830 56),(R (R Z4766 u76 76) u84 84),(R (R Z5402 u90 90) u127 127),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z714 7),Z3530,(R (R Z4944 u90 90) u109 109),(R Z5720 u107 107)⟩,⟨(R Z1471 u30 30),Z3866,(R Z5108 u84 84),(R (R (R Z7519 u82 82) u88 88) u111 111)⟩,⟨Z2418,Z4363,(R (R Z5285 u86 86) u109 109),Z2418⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z4791 u76 76) u90 90) u109 109),(R Z5481 u109 109),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z926,Z3596,(R (R Z4994 u100 100) u109 109),(R Z5802 u107 107)⟩,⟨Z1606,(R (R Z3983 u76 76) u86 86),(R (R Z5166 u84 84) u109 109),(R (R Z7794 u52 52) u111 111)⟩,⟨(R Z2582 u52 52),Z4547,(R Z5333 u90 90),(R Z2582 u52 52)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z4825 u76 76) u127 127),Z5566,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨Z512,Z3319,(R Z4887 u76 76),(R Z5637 u127 127)⟩,⟨(R Z1100 u30 30),Z3735,Z5036,(R (R (R Z6891 u28 28) u70 70) u74 74)⟩,⟨(R u7 Z1986 7),(R (R Z4127 u84 84) u90 90),(R (R Z5221 u86 86) u127 127),(R u7 Z1986 7)⟩,⟨(R (R u117 (R Z2770 u113 113) 117) u125 125),(R Z4745 u76 76),(R (R Z5372 u90 90) u127 127),(R (R u117 (R Z2770 u113 113) 117) u125 125)⟩⟩,⟨⟨Z665,Z3455,(R Z4924 u86 86),(R (R Z5681 u100 100) u109 109)⟩,⟨(R Z1312 u28 28),Z3828,(R (R (R Z5072 u84 84) u86 86) u127 127),(R (R (R Z7252 u28 28) u75 75) u104 104)⟩,⟨(R Z2320 u41 41),(R Z4259 u90 90),(R (R Z5253 u86 86) u100 100),(R Z2320 u41 41)⟩,⟨(R u56 Z2888 56),(R (R Z4771 u76 76) u86 86),(R Z5419 u100 100),(R u56 Z2888 56)⟩⟩,⟨⟨Z771,Z3564,(R Z4954 u100 100),(R Z5730 u109 109)⟩,⟨(R (R Z1498 u89 89) u125 125),Z3875,(R Z5125 u84 84),(R (R (R Z7529 u28 28) u52 52) u82 82)⟩,⟨Z2469,Z4399,(R Z5292 u86 86),Z2469⟩,⟨(R u57 Z3021 57),(R (R Z4797 u76 76) u90 90),(R (R Z5487 u109 109) u127 127),(R u57 Z3021 57)⟩⟩,⟨⟨Z971,Z3616,(R Z5000 u100 100),(R Z5817 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3999 u76 76),(R Z5181 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2610 u82 82) u98 98) u113 113) u122 122),(R Z4615 u107 107),(R (R Z5344 u90 90) u109 109),(R (R (R (R Z2610 u82 82) u98 98) u113 113) u122 122)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z4837 u76 76) u127 127),(R (R Z5590 u100 100) u109 109),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4847 u76 76) u100 100),(R (R Z5597 u100 100) u127 127)⟩,⟨(R Z1049 u53 53),Z3653,Z5007,(R Z5826 u109 109)⟩,⟨Z1724,(R Z4055 u86 86),(R (R Z5197 u86 86) u90 90),Z1724⟩,⟨(R (R Z2661 u113 113) u123 123),Z4651,(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z3341,(R Z4896 u76 76),(R Z5657 u100 100)⟩,⟨(R u7 Z1139 7),Z3759,(R (R Z5058 u84 84) u86 86),(R (R (R Z6944 u52 52) u70 70) u80 80)⟩,⟨Z2041,(R (R Z4187 u84 84) u127 127),(R Z5228 u86 86),Z2041⟩,⟨(R u62 Z2789 62),(R (R Z4753 u76 76) u84 84),(R (R Z5390 u90 90) u109 109),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z676 u30 30),Z3509,(R Z4931 u86 86),(R Z5688 u100 100)⟩,⟨(R (R (R Z1390 u75 75) u89 89) u123 123),Z3858,(R (R Z5081 u84 84) u90 90),(R (R Z7421 u52 52) u80 80)⟩,⟨(R u62 Z2362 62),(R (R Z4283 u90 90) u109 109),(R Z5261 u86 86),(R u62 Z2362 62)⟩,⟨(R u57 Z2938 57),(R (R Z4782 u76 76) u86 86),(R Z5448 u100 100),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z814 1),Z3572,Z4973,Z5745⟩,⟨Z1557,Z3880,(R (R Z5132 u84 84) u100 100),(R (R (R Z7692 u28 28) u88 88) u104 104)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u111 111),(R (R Z4477 u100 100) u107 107),(R (R Z5315 u90 90) u100 100),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u111 111)⟩,⟨(R u57 Z3032 57),(R (R Z4814 u76 76) u100 100),(R Z5526 u100 100),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3231,(R (R (R Z4868 u76 76) u107 107) u109 109),(R (R Z5617 u107 107) u109 109)⟩,⟨Z1082,Z3675,(R Z5023 u107 107),(R (R Z5837 u109 109) u127 127)⟩,⟨Z1871,(R Z4087 u107 107),(R (R Z5206 u86 86) u90 90),Z1871⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z4691 u127 127),(R (R Z5358 u90 90) u100 100),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R (R (R (R Z647 u69 69) u73 73) u79 79) u109 109),Z3388,(R (R Z4909 u84 84) u100 100),(R (R (R Z5672 u100 100) u107 107) u109 109)⟩,⟨(R u56 Z1197 56),Z3764,(R (R Z5062 u84 84) u86 86),(R (R (R Z6982 u28 28) u70 70) u88 88)⟩,⟨(R Z2052 u8 8),(R (R Z4207 u86 86) u100 100),(R Z5241 u86 86),(R Z2052 u8 8)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R (R Z4760 u76 76) u84 84) u109 109),(R Z5397 u90 90),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u110 110),Z3524,(R Z4939 u90 90),(R (R Z5697 u100 100) u127 127)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3862,(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z7490 u82 82) u88 88)⟩,⟨Z2404,Z4315,(R (R Z5279 u86 86) u107 107),Z2404⟩,⟨(R u57 Z2944 57),(R (R (R Z4787 u76 76) u90 90) u100 100),Z5458,(R u57 Z2944 57)⟩⟩,⟨⟨Z879,Z3591,(R Z4990 u127 127),(R (R (R Z5795 u107 107) u109 109) u127 127)⟩,⟨Z1566,Z3885,(R (R Z5147 u84 84) u127 127),(R (R (R Z7746 u28 28) u52 52) u98 98)⟩,⟨Z2560,(R Z4507 u100 100),(R (R Z5326 u90 90) u127 127),Z2560⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4820 u76 76),(R Z5560 u109 109),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨Z446,(R u126 Z3302 126),(R (R Z4878 u76 76) u109 109),(R Z5627 u109 109)⟩,⟨(R Z1097 u30 30),Z3716,(R Z5030 u109 109),(R Z5868 u127 127)⟩,⟨Z1942,Z4115,(R (R Z5214 u86 86) u109 109),Z1942⟩,⟨(R u117 Z2761 117),(R Z4737 u76 76),(R (R Z5365 u90 90) u109 109),(R u117 Z2761 117)⟩⟩,⟨⟨Z654,Z3451,(R (R Z4921 u86 86) u90 90),(R (R Z5678 u100 100) u107 107)⟩,⟨(R u57 Z1248 57),Z3783,(R (R Z5067 u84 84) u86 86),(R (R (R Z7080 u52 52) u74 74) u80 80)⟩,⟨(R Z2316 u41 41),(R Z4231 u86 86),(R (R (R Z5250 u86 86) u100 100) u109 109),(R Z2316 u41 41)⟩,⟨(R u56 Z2833 56),(R (R (R Z4767 u76 76) u84 84) u127 127),(R Z5406 u90 90),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z723 7),Z3531,(R Z4945 u90 90),(R Z5725 u109 109)⟩,⟨(R Z1472 u30 30),Z3868,(R (R Z5115 u84 84) u100 100),(R (R (R Z7520 u52 52) u82 82) u88 88)⟩,⟨Z2454,Z4371,(R (R Z5286 u86 86) u109 109),Z2454⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z4792 u76 76) u90 90),(R Z5482 u109 109),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z940,Z3613,(R Z4995 u100 100),(R (R Z5806 u107 107) u127 127)⟩,⟨Z1614,(R (R Z3985 u76 76) u90 90),(R (R Z5170 u84 84) u109 109),(R (R (R Z7815 u52 52) u98 98) u111 111)⟩,⟨(R Z2584 u52 52),(R (R Z4591 u107 107) u109 109),(R (R Z5339 u90 90) u127 127),(R Z2584 u52 52)⟩,⟨(R u108 Z3116 108),(R (R Z4826 u76 76) u100 100),Z5579,(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨Z547,Z3326,(R (R Z4888 u76 76) u127 127),(R Z5642 u127 127)⟩,⟨(R Z1101 u30 30),Z3737,(R Z5041 u127 127),(R (R (R Z6899 u52 52) u70 70) u74 74)⟩,⟨(R u7 Z1987 7),(R Z4135 u84 84),(R (R Z5223 u86 86) u100 100),(R u7 Z1987 7)⟩,⟨Z2772,(R Z4749 u76 76),(R (R (R Z5382 u90 90) u107 107) u109 109),Z2772⟩⟩,⟨⟨Z667,Z3456,(R (R Z4925 u86 86) u100 100),(R (R Z5682 u100 100) u109 109)⟩,⟨(R (R Z1314 u28 28) u30 30),Z3829,(R (R Z5075 u84 84) u90 90),(R (R Z7297 u28 28) u80 80)⟩,⟨(R Z2321 u41 41),(R Z4263 u90 90),(R (R Z5256 u86 86) u100 100),(R Z2321 u41 41)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R (R Z4772 u76 76) u86 86) u100 100),Z5424,(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z774,Z3566,(R Z4958 u109 109),(R (R Z5731 u109 109) u127 127)⟩,⟨(R u126 Z1530 126),Z3876,(R (R Z5127 u84 84) u100 100),(R (R (R Z7544 u52 52) u82 82) u98 98)⟩,⟨(R (R Z2475 u44 44) u64 64),Z4415,(R (R Z5297 u86 86) u127 127),(R (R Z2475 u44 44) u64 64)⟩,⟨(R u57 Z3022 57),(R (R (R Z4798 u76 76) u90 90) u127 127),Z5488,(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z3617,(R (R Z5001 u100 100) u127 127),(R Z5818 u109 109)⟩,⟨(R Z1655 u80 80),(R (R Z4015 u76 76) u107 107),(R (R Z5182 u84 84) u127 127),(R Z1655 u80 80)⟩,⟨(R (R (R (R Z2611 u82 82) u98 98) u113 113) u122 122),(R (R Z4619 u107 107) u127 127),(R Z5345 u90 90),(R (R (R (R Z2611 u82 82) u98 98) u113 113) u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z4838 u76 76) u100 100),(R Z5591 u100 100),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u126 Z3201 126),(R (R Z4851 u76 76) u109 109),(R Z5600 u109 109)⟩,⟨(R (R (R (R Z1070 u69 69) u81 81) u86 86) u87 87),Z3656,Z5010,(R (R Z5827 u109 109) u127 127)⟩,⟨Z1773,Z4063,(R (R (R Z5200 u86 86) u90 90) u109 109),Z1773⟩,⟨(R (R Z2664 u99 99) u123 123),Z4667,(R (R (R Z5355 u90 90) u100 100) u109 109),(R (R Z2664 u99 99) u123 123)⟩⟩,⟨⟨Z599,Z3380,(R (R Z4903 u76 76) u127 127),(R Z5658 u100 100)⟩,⟨(R u7 Z1148 7),Z3760,(R (R Z5059 u84 84) u86 86),(R (R (R Z6948 u70 70) u82 82) u88 88)⟩,⟨(R u56 Z2042 56),(R (R Z4191 u86 86) u90 90),(R (R Z5235 u86 86) u100 100),(R u56 Z2042 56)⟩,⟨(R u62 Z2790 62),(R (R Z4754 u76 76) u84 84),(R (R Z5391 u90 90) u109 109),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z677 u30 30),Z3510,(R (R Z4936 u86 86) u127 127),(R Z5691 u100 100)⟩,⟨(R (R (R Z1393 u75 75) u89 89) u123 123),Z3859,(R (R Z5082 u84 84) u90 90),(R (R (R Z7442 u52 52) u80 80) u88 88)⟩,⟨(R u62 Z2364 62),(R Z4291 u90 90),(R Z5262 u86 86),(R u62 Z2364 62)⟩,⟨(R u57 Z2939 57),(R (R (R Z4783 u76 76) u86 86) u127 127),(R Z5449 u100 100),(R u57 Z2939 57)⟩⟩,⟨⟨Z869,Z3574,(R Z4983 u109 109),(R (R Z5789 u107 107) u109 109)⟩,⟨Z1559,Z3881,(R (R Z5136 u84 84) u100 100),(R (R (R Z7695 u28 28) u52 52) u88 88)⟩,⟨(R u57 Z2509 57),(R (R Z4479 u100 100) u107 107),(R Z5316 u90 90),(R u57 Z2509 57)⟩,⟨(R u57 Z3033 57),(R Z4815 u76 76),(R Z5527 u100 100),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨Z267,(R Z3232 u64 64),(R (R Z4874 u76 76) u107 107),(R Z5620 u107 107)⟩,⟨Z1083,Z3679,(R Z5024 u107 107),(R Z5842 u127 127)⟩,⟨Z1935,(R Z4091 u109 109),(R (R (R Z5207 u86 86) u90 90) u127 127),Z1935⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4731 u127 127),(R (R Z5361 u90 90) u100 100),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u109 109),Z3433,(R (R Z4913 u84 84) u109 109),(R (R Z5673 u100 100) u107 107)⟩,⟨(R u56 Z1200 56),Z3776,(R (R (R Z5064 u84 84) u86 86) u107 107),(R (R Z7058 u28 28) u74 74)⟩,⟨(R (R Z2212 u41 41) u44 44),(R Z4211 u86 86),(R Z5245 u86 86),(R (R Z2212 u41 41) u44 44)⟩,⟨(R u126 Z2815 126),(R (R Z4761 u76 76) u84 84),(R Z5398 u90 90),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u80 80) u110 110),Z3527,(R (R Z4940 u90 90) u100 100),(R (R Z5701 u100 100) u127 127)⟩,⟨Z1447,Z3863,(R (R Z5090 u84 84) u100 100),(R (R Z7502 u28 28) u82 82)⟩,⟨Z2407,(R Z4339 u109 109),(R (R Z5280 u86 86) u107 107),Z2407⟩,⟨(R u57 Z2946 57),(R (R Z4788 u76 76) u90 90),(R (R Z5473 u107 107) u109 109),(R u57 Z2946 57)⟩⟩,⟨⟨Z882,Z3594,(R Z4991 u100 100),(R Z5796 u107 107)⟩,⟨Z1571,Z3886,(R (R Z5160 u84 84) u107 107),(R (R (R Z7751 u28 28) u99 99) u111 111)⟩,⟨Z2570,(R Z4523 u109 109),(R (R Z5328 u90 90) u100 100),Z2570⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4821 u76 76),(R Z5564 u109 109),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨Z452,(R u126 Z3303 126),(R (R Z4881 u76 76) u109 109),(R Z5630 u109 109)⟩,⟨(R Z1098 u30 30),Z3719,(R Z5034 u109 109),(R (R Z6677 u104 104) u111 111)⟩,⟨Z1948,(R Z4119 u127 127),(R Z5215 u86 86),Z1948⟩,⟨(R (R u117 (R Z2766 u113 113) 117) u125 125),(R (R Z4739 u76 76) u100 100),(R Z5366 u90 90),(R (R u117 (R Z2766 u113 113) 117) u125 125)⟩⟩,⟨⟨Z657,Z3452,(R Z4922 u86 86),(R (R (R Z5679 u100 100) u107 107) u127 127)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3826,(R (R Z5068 u84 84) u86 86),(R (R (R Z7132 u28 28) u74 74) u104 104)⟩,⟨(R Z2318 u41 41),(R Z4247 u86 86),(R (R Z5251 u86 86) u100 100),(R Z2318 u41 41)⟩,⟨(R u56 Z2834 56),(R (R (R Z4768 u76 76) u86 86) u90 90),(R (R Z5407 u90 90) u127 127),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z725 7),Z3534,(R Z4946 u90 90),(R Z5726 u109 109)⟩,⟨(R (R Z1495 u89 89) u125 125),Z3873,(R (R Z5119 u84 84) u109 109),(R (R (R Z7526 u28 28) u82 82) u104 104)⟩,⟨Z2456,(R Z4387 u107 107),(R (R Z5290 u86 86) u109 109),Z2456⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z4793 u76 76) u90 90),(R Z5483 u109 109),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z3614,(R Z4996 u100 100),(R Z5809 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z3987 u76 76) u90 90),(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R (R Z7830 u52 52) u99 99) u111 111)⟩,⟨(R Z2586 u52 52),(R Z4595 u107 107),(R (R Z5340 u90 90) u100 100),(R Z2586 u52 52)⟩,⟨(R u108 Z3117 108),(R (R Z4830 u76 76) u109 109),(R Z5587 u100 100),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R (R Z569 u28 28) u44 44),Z3333,(R Z4889 u76 76),Z5645⟩,⟨(R Z1102 u30 30),Z3739,(R Z5046 u127 127),(R (R Z6922 u28 28) u70 70)⟩,⟨(R u7 Z1997 7),(R Z4139 u84 84),(R Z5224 u86 86),(R u7 Z1997 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z4750 u76 76) u127 127),(R (R Z5383 u90 90) u107 107),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z670,Z3458,(R Z4926 u86 86),(R (R Z5685 u100 100) u109 109)⟩,⟨Z1341,Z3830,(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z7305 u52 52) u80 80)⟩,⟨(R u62 Z2351 62),(R (R Z4267 u90 90) u100 100),(R (R (R Z5257 u86 86) u100 100) u127 127),(R u62 Z2351 62)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z4773 u76 76) u86 86),(R Z5431 u100 100),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z777,Z3568,Z4960,Z5732⟩,⟨(R u126 Z1536 126),Z3877,(R (R (R Z5129 u84 84) u100 100) u107 107),(R (R (R Z7550 u52 52) u82 82) u99 99)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z4435 u107 107),(R Z5301 u86 86),(R (R Z2477 u44 44) u64 64)⟩,⟨(R u57 Z3029 57),(R (R Z4801 u76 76) u100 100),(R Z5498 u127 127),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z3618,(R Z5004 u109 109),(R Z5821 u109 109)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z4019 u76 76) u109 109),(R Z5185 u84 84),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2612 u82 82) u98 98) u122 122),(R Z4623 u109 109),(R Z5346 u90 90),(R (R (R Z2612 u82 82) u98 98) u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z4841 u76 76) u100 100) u109 109),(R Z5592 u100 100),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u126 Z3208 126),(R Z4853 u76 76),Z5601⟩,⟨Z1077,Z3672,(R (R Z5021 u107 107) u109 109),(R Z5830 u109 109)⟩,⟨Z1819,Z4067,(R (R Z5201 u86 86) u90 90),Z1819⟩,⟨(R (R (R Z2665 u99 99) u113 113) u123 123),(R Z4671 u127 127),(R (R Z5356 u90 90) u100 100),(R (R (R Z2665 u99 99) u113 113) u123 123)⟩⟩,⟨⟨Z609,Z3382,(R (R Z4904 u84 84) u86 86),(R Z5661 u100 100)⟩,⟨Z1193,Z3762,(R (R Z5060 u84 84) u86 86),(R (R (R Z6949 u28 28) u70 70) u82 82)⟩,⟨(R u56 Z2044 56),(R Z4199 u86 86),(R Z5236 u86 86),(R u56 Z2044 56)⟩,⟨(R u62 Z2792 62),(R (R Z4755 u76 76) u84 84),(R (R Z5395 u90 90) u109 109),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z678 u30 30),Z3512,(R Z4937 u90 90),(R (R Z5692 u100 100) u127 127)⟩,⟨Z1427,Z3860,(R (R Z5083 u84 84) u90 90),(R (R (R Z7448 u28 28) u80 80) u104 104)⟩,⟨(R u62 Z2368 62),(R Z4307 u90 90),(R (R Z5267 u86 86) u127 127),(R u62 Z2368 62)⟩,⟨(R u57 Z2941 57),(R (R Z4785 u76 76) u90 90),(R Z5452 u100 100),(R u57 Z2941 57)⟩⟩,⟨⟨Z875,Z3575,Z4984,(R (R Z5790 u107 107) u109 109)⟩,⟨Z1560,Z3882,(R (R (R Z5137 u84 84) u100 100) u127 127),(R (R (R Z7716 u52 52) u88 88) u99 99)⟩,⟨(R u57 Z2515 57),(R Z4485 u100 100),(R (R Z5319 u90 90) u109 109),(R u57 Z2515 57)⟩,⟨(R u57 Z3034 57),(R (R Z4817 u76 76) u107 107),(R Z5530 u100 100),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R Z3233 u64 64),(R (R Z4876 u76 76) u109 109),(R Z5625 u109 109)⟩,⟨Z1088,Z3689,(R (R Z5028 u107 107) u127 127),Z5845⟩,⟨Z1937,Z4097,(R (R Z5210 u86 86) u100 100),Z1937⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z4733 u76 76) u84 84),(R (R (R Z5362 u90 90) u100 100) u127 127),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z652,Z3434,(R Z4914 u84 84),(R (R Z5674 u100 100) u107 107)⟩,⟨(R u57 Z1239 57),Z3778,(R (R (R Z5065 u84 84) u86 86) u109 109),(R (R Z7066 u52 52) u74 74)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z4223 u86 86) u109 109),(R (R Z5247 u86 86) u100 100),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z2825,(R (R Z4762 u76 76) u84 84),(R Z5401 u90 90),Z2825⟩⟩,⟨⟨(R u7 Z713 7),Z3528,(R Z4941 u90 90),(R (R Z5707 u100 100) u127 127)⟩,⟨(R Z1469 u30 30),Z3864,(R (R Z5103 u84 84) u100 100),(R (R (R Z7512 u28 28) u82 82) u88 88)⟩,⟨Z2413,Z4343,(R (R (R Z5284 u86 86) u107 107) u127 127),Z2413⟩,⟨(R u57 (R Z2948 u41 41) 57),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z5476 u107 107),(R u57 (R Z2948 u41 41) 57)⟩⟩,⟨⟨Z917,Z3595,(R (R Z4993 u100 100) u107 107),(R Z5797 u107 107)⟩,⟨Z1580,(R (R Z3979 u76 76) u84 84),(R (R Z5165 u84 84) u109 109),(R (R (R Z7760 u28 28) u104 104) u111 111)⟩,⟨(R Z2581 u52 52),Z4531,(R (R Z5332 u90 90) u109 109),(R Z2581 u52 52)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4824 u76 76),(R (R Z5565 u109 109) u127 127),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨Z503,(R u126 Z3306 126),(R (R (R Z4882 u76 76) u109 109) u127 127),(R (R Z5631 u109 109) u127 127)⟩,⟨Z1099,Z3733,(R (R Z5035 u109 109) u127 127),(R (R Z6683 u52 52) u104 104)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u110 110),(R (R Z4123 u84 84) u86 86),(R Z5216 u86 86),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u110 110)⟩,⟨(R (R u117 (R Z2767 u113 113) 117) u125 125),(R (R Z4743 u76 76) u109 109),(R Z5367 u90 90),(R (R u117 (R Z2767 u113 113) 117) u125 125)⟩⟩,⟨⟨Z663,Z3454,(R Z4923 u86 86),(R (R Z5680 u100 100) u109 109)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3827,(R (R Z5071 u84 84) u86 86),(R (R (R Z7213 u52 52) u75 75) u82 82)⟩,⟨Z2319,(R (R Z4251 u86 86) u127 127),(R (R Z5252 u86 86) u100 100),Z2319⟩,⟨(R u56 Z2881 56),(R (R Z4770 u76 76) u86 86),(R Z5410 u90 90),(R u56 Z2881 56)⟩⟩,⟨⟨Z770,Z3563,(R (R Z4951 u90 90) u127 127),(R Z5727 u109 109)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3874,(R Z5121 u84 84),(R (R (R Z7528 u28 28) u82 82) u111 111)⟩,⟨Z2463,(R Z4391 u109 109),(R (R (R Z5291 u86 86) u109 109) u127 127),Z2463⟩,⟨(R u57 Z3019 57),(R (R Z4794 u76 76) u90 90),(R Z5486 u109 109),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z3615,(R Z4997 u100 100),(R (R Z5810 u107 107) u127 127)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3995 u76 76),(R Z5172 u84 84),(R (R (R Z7846 u52 52) u104 104) u111 111)⟩,⟨(R (R (R Z2608 u82 82) u113 113) u122 122),(R Z4599 u107 107),(R Z5341 u90 90),(R (R (R Z2608 u82 82) u113 113) u122 122)⟩,⟨(R (R Z3119 u122 122) u123 123),(R Z4836 u76 76),(R (R Z5589 u100 100) u107 107),(R (R Z3119 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),Z3335,(R Z4892 u76 76),(R (R Z5654 u100 100) u107 107)⟩,⟨(R u7 Z1135 7),Z3741,Z5049,(R (R Z6930 u52 52) u70 70)⟩,⟨(R u56 Z2033 56),(R Z4163 u84 84),(R (R Z5226 u86 86) u107 107),(R u56 Z2033 56)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R (R Z4751 u76 76) u84 84) u86 86),(R (R Z5385 u90 90) u107 107),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R Z673 u30 30),Z3469,(R (R Z4929 u86 86) u109 109),(R (R (R Z5686 u100 100) u109 109) u127 127)⟩,⟨(R Z1363 u28 28),Z3832,(R (R Z5077 u84 84) u90 90),(R (R (R Z7401 u28 28) u80 80) u82 82)⟩,⟨(R u62 Z2356 62),(R Z4271 u90 90),(R (R Z5259 u86 86) u107 107),(R u62 Z2356 62)⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R (R Z4776 u76 76) u86 86) u109 109),(R (R Z5445 u100 100) u107 107),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R Z779 u8 8),Z3569,(R Z4967 u100 100),Z5736⟩,⟨(R u126 Z1542 126),Z3878,(R (R (R Z5130 u84 84) u100 100) u109 109),(R (R (R Z7559 u52 52) u82 82) u104 104)⟩,⟨(R Z2478 u64 64),Z4443,(R (R Z5302 u86 86) u127 127),(R Z2478 u64 64)⟩,⟨(R u57 Z3030 57),(R (R Z4805 u76 76) u109 109),Z5501,(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z3619,Z5005,(R (R Z5822 u109 109) u127 127)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z4041 u76 76),(R (R Z5195 u86 86) u90 90),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2646,(R Z4627 u109 109),(R (R Z5351 u90 90) u127 127),Z2646⟩,⟨(R u62 Z3181 62),(R (R Z4843 u76 76) u100 100),(R Z5593 u100 100),(R u62 Z3181 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13577 ok13577)
