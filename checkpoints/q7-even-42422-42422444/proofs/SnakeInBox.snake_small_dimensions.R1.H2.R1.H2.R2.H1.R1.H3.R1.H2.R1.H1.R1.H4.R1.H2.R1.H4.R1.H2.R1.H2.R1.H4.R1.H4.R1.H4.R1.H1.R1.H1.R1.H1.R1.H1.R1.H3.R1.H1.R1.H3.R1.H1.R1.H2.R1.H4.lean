import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s24558 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 85769021210652) (lf 155655) (lf 155655)) (node (lf 105015777091735) (lf 16644866168) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644776136) (lf 828750301761896460) (lf 16644776136) (lf 16644776136)) (lf 3309863)) (node (node (lf 12013707411) (lf 126459139424358) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 1130511268676403222) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 7453205266386399789082) (lf 131407143526567) (lf 131407143526567)) (lf 3178841)) (node (node (lf 1286173) (lf 12482871354) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 138000521297968) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 972885284000301124) (lf 2023603) (lf 2023603)) (lf 622603)) (node (node (lf 860199) (lf 1144039663100477512) (lf 860199) (lf 860199)) (node (lf 7449862223) (lf 6125039683181291503624) (lf 7449862223) (lf 7449862223)) (lf 14093884496544902529118) (lf 119853881704472))) (node (node (node (lf 13221666949) (lf 864791195556511798) (lf 13221666949) (lf 13221666949)) (node (lf 16644513974) (lf 1130491476527284232) (lf 16644513974) (lf 16644513974)) (node (lf 122610245001371) (lf 828744804740546580) (lf 122610245001371) (lf 122610245001371)) (lf 3359031)) (node (node (lf 85771907383428) (lf 105565330604086) (lf 85771907383428) (lf 85771907383428)) (node (lf 1597507) (lf 1130514567479771162) (lf 1597507) (lf 1597507)) (node (lf 61030211084331) (lf 999900283084193824) (lf 61030211084331) (lf 61030211084331)) (lf 3285391)) (node (node (lf 103914654638229) (lf 15302344762) (lf 103914654638229) (lf 103914654638229)) (node (lf 57730333745161) (lf 1130512370872401982) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523800663) (lf 122058139566174) (lf 8523800663) (lf 8523800663)) (lf 17046683659)) (node (node (lf 12483657899) (lf 136354743648332) (lf 12483657899) (lf 12483657899)) (node (lf 14295916691) (lf 7969786148149640167432) (lf 14295916691) (lf 14295916691)) (lf 3449251) (lf 954857689472204828))) (node (node (node (lf 352267) (lf 125357211877440) (lf 352267) (lf 352267)) (node (lf 9224218816401005428890) (lf 1130484879725854732) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832803997) (lf 828753600833699860) (lf 14832803997) (lf 14832803997)) (lf 3440961)) (node (node (lf 13745439023113) (lf 9150539923744552026166) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 1130525562998865952) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 855785095410728998) (lf 69826438324327) (lf 69826438324327)) (lf 3187075)) (node (node (lf 1269911) (lf 105560230428736) (lf 1269911) (lf 1269911)) (node (lf 972891882211819656) (lf 1130534361910591562) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 206716307046488) (lf 999907975907491910) (lf 206716307046488) (lf 206716307046488)) (lf 11543429144)) (node (node (lf 3154468903) (lf 125358553514068) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 8191246156226359771144) (lf 121510599237781) (lf 121510599237781)) (lf 3244303) (lf 819740901202378780))) (node (node (node (lf 2214731789) (lf 981901278542774356) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705583) (lf 1130494775867523092) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007363) (lf 828750302432985110) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 50031738724379) (lf 1144039661892517942) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687899719) (lf 138001058709546) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007735) (lf 855785095679164458) (lf 1007735) (lf 1007735)) (lf 10469212171)) (node (node (lf 11476983971) (lf 1144039662563606592) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 6493920521460625080328) (lf 44535388921925) (lf 44535388921925)) (lf 208915397443676) (lf 109956263641112)) (node (node (lf 12550856883) (lf 136354743648342) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 7305577262904345001996) (lf 48934106603593) (lf 48934106603593)) (lf 3522841) (lf 9150449837458353291292)))) (node (node (node (node (lf 1204357) (lf 15302098972) (lf 1204357) (lf 1204357)) (node (lf 105015642841239) (lf 139653412798566) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 7010528436916257636364) (lf 52233044189211) (lf 52233044189211)) (lf 3260715)) (node (node (lf 14161207443) (lf 126455380787302) (lf 14161207443) (lf 14161207443)) (node (lf 175926222913568) (lf 1130522263792844822) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143297191) (lf 7453250302382673575962) (lf 131407143297191) (lf 131407143297191)) (lf 3440987)) (node (node (lf 18143888187405) (lf 954865382698156090) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745223) (lf 138001998348358) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859795) (lf 936857586492899398) (lf 1859795) (lf 1859795)) (lf 1144030862041055243)) (node (node (lf 401417) (lf 704588) (lf 401417) (lf 401417)) (node (lf 12396576851988690042896) (lf 7305631303900850290696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1148555360443678942) (lf 868376))) (node (node (node (lf 319495) (lf 100067101556790) (lf 319495) (lf 319495)) (node (lf 34638576115755) (lf 134702523547656) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029609626) (lf 6125012668180596998164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440955)) (node (node (lf 954848892909928580) (lf 9150449851752004452406) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5570650179) (lf 1130534358689366042) (lf 5570650179) (lf 5570650179)) (node (lf 61030076604459) (lf 7453376406470775062560) (lf 61030076604459) (lf 61030076604459)) (lf 3359091)) (node (node (lf 103914386137229) (lf 139650460008506) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502125765) (lf 1130525565012131902) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986667575) (lf 999903577860980798) (lf 7986667575) (lf 7986667575)) (lf 819740897712504856)) (node (node (lf 130303739125901) (lf 981901273039814740) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 936849886690279432) (lf 1744981) (lf 1744981)) (lf 3211529) (lf 125355869569052))) (node (node (node (lf 9887797112474236461066) (lf 981894681473007688) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12685107357) (lf 1130494775330652172) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451415) (lf 7969759133148945661972) (lf 69825364451415) (lf 69825364451415)) (lf 3195205)) (node (node (lf 48929945346057) (lf 100062672371766) (lf 48929945346057) (lf 48929945346057)) (node (lf 1459212463588810818) (lf 1130500274633703462) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 13503584176538449985582) (lf 936849888703545382) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3416479)) (node (node (lf 1826967) (lf 9150539929242110165056) (lf 1826967) (lf 1826967)) (node (lf 50032947060803) (lf 134704670769240) (lf 50032947060803) (lf 50032947060803)) (lf 1121531563521802424) (lf 100060658843672)) (node (node (lf 7449468967) (lf 9372062998708729348180) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 936823496263729160) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178773) (lf 837755298369716252))) (node (node (node (lf 3288473609) (lf 119858310889558) (lf 3288473609) (lf 3288473609)) (node (lf 11732696719070832541742) (lf 1130507970007253012) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1099008066820260036) (lf 6494001593950499291158) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211601)) (node (node (lf 10404369013426366930954) (lf 1144014369366818870) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 98531217821735768226848774) (lf 1130514568553513002) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007667) (lf 855785096081817648) (lf 1007667) (lf 1007667)) (lf 12214255627)) (node (node (lf 15235113123) (lf 981894675969966152) (lf 15235113123) (lf 15235113123)) (node (lf 51132458688525) (lf 7969660047360073564168) (lf 51132458688525) (lf 51132458688525)) (lf 2007277) (lf 15301443608)) (node (node (lf 12550824083) (lf 126458467762266) (lf 12550824083) (lf 12550824083)) (node (lf 48934106505241) (lf 8191020978444014092300) (lf 48934106505241) (lf 48934106505241)) (lf 3277083) (lf 109961632350236)))) (node (node (node (node (lf 1597587) (lf 139648446742556) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925158) (lf 136354743648362) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 972878683977744396) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 1220629) (lf 7084387493895012302902) (lf 1220629) (lf 1220629)) (node (lf 106115557171377) (lf 1130491477735243802) (lf 106115557171377) (lf 106115557171377)) (node (lf 1071983720075411622) (lf 7453340374375221149722) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277151)) (node (node (lf 88521223397525) (lf 102261695627322) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729796874309) (lf 138002669437008) (lf 57729796874309) (lf 57729796874309)) (node (lf 2040053) (lf 1071965575314260038) (lf 2040053) (lf 2040053)) (lf 125358956036107)) (node (node (lf 1400875) (lf 1035947767908483148) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 720650714149552136) (lf 1728595) (lf 1728595)) (lf 9408965512754617893054) (lf 15301689368))) (node (node (node (lf 4899151881) (lf 1035927981396901942) (lf 4899151881) (lf 4899151881)) (node (lf 11585104751532957909034) (lf 1130512367248523272) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869909) (lf 6125039689778361270292) (lf 6241869909) (lf 6241869909)) (lf 3162431)) (node (node (lf 47832447000599) (lf 981884780365316150) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161584323) (lf 134702523744288) (lf 14161584323) (lf 14161584323)) (node (lf 109412288167125515646877738) (lf 936836690403262496) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 9371981919621785370682) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 119310502125705) (lf 1130517868967493702) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114783975) (lf 8191291225207982391364) (lf 17114783975) (lf 17114783975)) (lf 10469212184)) (node (node (lf 1062952877965025450) (lf 119860995244116) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 12544200349672429731860) (lf 8191210127429340741640) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3178765) (lf 1144008873822109724))) (node (node (node (lf 10470137988) (lf 11543429196) (lf 10470137988) (lf 10470137988)) (node (lf 1564735) (lf 101164466003980) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 891813891221798932) (lf 17114587355) (lf 17114587355)) (lf 3162439)) (node (node (lf 48930482233353) (lf 9150566945342316298294) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377215173) (lf 1130511269750145062) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040960209) (lf 1071957877524906022) (lf 16040960209) (lf 16040960209)) (lf 3539325)) (node (node (lf 35736342732825) (lf 119859653066816) (lf 35736342732825) (lf 35736342732825)) (node (lf 99739700883462732043010058) (lf 5460866824533992112136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007723) (lf 100062672109592)) (node (node (lf 4362477585) (lf 1117012562409111638) (lf 4362477585) (lf 4362477585)) (node (lf 52232775721031) (lf 5534689831825006821388) (lf 52232775721031) (lf 52232775721031)) (lf 3326229) (lf 837755299711893532))) (node (node (node (lf 5436219409) (lf 14631141466) (lf 5436219409) (lf 5436219409)) (node (lf 12953575607) (lf 1130534358286712852) (lf 12953575607) (lf 12953575607)) (node (lf 134156258156740) (lf 7969786155846221561878) (lf 134156258156740) (lf 134156258156740)) (lf 3391829)) (node (node (lf 102814874558611) (lf 8043645209526441345082) (lf 102814874558611) (lf 102814874558611)) (node (lf 126457260597442) (lf 138000118644778) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023669) (lf 882809992917844030) (lf 2023669) (lf 2023669)) (lf 125356808290311)) (node (node (lf 127005875298467) (lf 13422477384) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 6124994647185017716744) (lf 5436465223) (lf 5436465223)) (lf 1941693) (lf 125358553333784)) (node (node (lf 34638307680279) (lf 125358956167258) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865689) (lf 7453160222693544607756) (lf 66526426865689) (lf 66526426865689)) (lf 3490077) (lf 8043735265026314502172)))) (node (node (node (node (lf 10000343173) (lf 9371981903129110954012) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 1130480481410842632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 7453376395475658784780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424565)) (node (node (lf 5704491029) (lf 8486340043499488362550) (lf 5704491029) (lf 5704491029)) (node (lf 869299194305118368) (lf 138001058578458) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121032807) (lf 8191102054232423186464) (lf 8121032807) (lf 8121032807)) (lf 3457383)) (node (node (lf 103914386186389) (lf 8486484160886587736122) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259970569) (lf 138003608961118) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147495) (lf 114361558171728) (lf 8121147495) (lf 8121147495)) (lf 15435874315)) (node (node (lf 10994736881380318601226) (lf 15435874380) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 6107586627) (lf 7969741112153366380552) (lf 6107586627) (lf 6107586627)) (lf 3227907) (lf 139646433312792))) (node (node (node (lf 13422895236) (lf 102266124976186) (lf 13422895236) (lf 13422895236)) (node (lf 105015911276699) (lf 1130522262853320712) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 7674566191972782178324) (lf 6241820701) (lf 6241820701)) (lf 3309887)) (node (node (lf 10256777044238822162438) (lf 1144014369366573110) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15235342531) (lf 1130512368859136032) (lf 15235342531) (lf 15235342531)) (node (lf 1941733) (lf 828759099599880230) (lf 1941733) (lf 1941733)) (lf 3449251)) (node (node (lf 1319067) (lf 109964048269376) (lf 1319067) (lf 1319067)) (node (lf 119311039013001) (lf 1130517869235929162) (lf 119311039013001) (lf 119311039013001)) (node (lf 2039929) (lf 7969930297422576746566) (lf 2039929) (lf 2039929)) (lf 1144000075715018776)) (node (node (lf 1062952877965025420) (lf 126458065109076) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 119311307530437) (lf 8191237149027105013768) (lf 119311307530437) (lf 119311307530437)) (lf 3293453) (lf 7822239228152575868956))) (node (node (node (lf 139275) (lf 126455380754508) (lf 139275) (lf 139275)) (node (lf 35738356211759) (lf 1130534357749841932) (lf 35738356211759) (lf 35738356211759)) (node (lf 1594332549051342914) (lf 1071957876316946452) (lf 1594332549051342914) (lf 1594332549051342914)) (lf 3293511)) (node (node (lf 10330573015638421438472) (lf 12214681654) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 954873085387358340) (lf 1130525563401519142) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15973843152) (lf 891803992664358950) (lf 15973843152) (lf 15973843152)) (lf 3473791)) (node (node (lf 1297071879269613584) (lf 126456722931776) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1663170) (lf 5534689829625983565832) (lf 1663170) (lf 1663170)) (lf 2056411) (lf 12885426200)) (node (node (lf 1466419) (lf 868438) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 6493920523659648335884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079) (lf 105563585773596))) (node (node (node (lf 1812127763) (lf 1867948) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866551) (lf 1130496975025029142) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731273252903) (lf 972859989864153110) (lf 57731273252903) (lf 57731273252903)) (lf 3359063)) (node (node (lf 14698111123) (lf 9150449853951027707962) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 1130512369932877872) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 972881985465417790) (lf 2007219) (lf 2007219)) (lf 105558888153099)) (node (node (lf 15436529831) (lf 126457259802696) (lf 15436529831) (lf 15436529831)) (node (lf 6375989323) (lf 7674521149379438624776) (lf 6375989323) (lf 6375989323)) (lf 69826975227999) (lf 7114244120)) (node (node (lf 11437512780695877238806) (lf 1117012562409242714) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026697) (lf 7305604284502109274124) (lf 136903762026697) (lf 136903762026697)) (lf 3244321) (lf 954848890023739420))))) (node (node (node (node (node (lf 155659) (lf 119857237147676) (lf 155659) (lf 155659)) (node (lf 101717107859607) (lf 17047519358) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006204616) (lf 7305631306099873546252) (lf 136354006204616) (lf 136354006204616)) (lf 3326247)) (node (node (lf 14161191059) (lf 15302230122) (lf 14161191059) (lf 14161191059)) (node (lf 35738356162593) (lf 1130512368188047382) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 7969714100451206758426) (lf 127008828350631) (lf 127008828350631)) (lf 3277145)) (node (node (lf 18143888236565) (lf 102261695545402) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852103) (lf 1130534360165761072) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056419) (lf 999906881764573252) (lf 2056419) (lf 2056419)) (lf 15301443595)) (node (node (lf 3288653833) (lf 116554004594764) (lf 3288653833) (lf 3288653833)) (node (lf 1712209) (lf 6493974564656153624584) (lf 1712209) (lf 1712209)) (lf 14093884496544902529086) (lf 1144034160575987736))) (node (node (node (lf 882786900221427845) (lf 900819992575541302) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 136352328261814) (lf 1130494775062216712) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 7674521155976508391444) (lf 120410684874907) (lf 120410684874907)) (lf 3408183)) (node (node (lf 954848892909928580) (lf 1026926280371077174) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 1130517866014703642) (lf 4765294659) (lf 4765294659)) (node (lf 59930564976683) (lf 101165808025632) (lf 59930564976683) (lf 59930564976683)) (lf 3309935)) (node (node (lf 121506840682645) (lf 126456320278586) (lf 121506840682645) (lf 121506840682645)) (node (lf 99135754527523827993837576) (lf 1130514569895690302) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8523800631) (lf 1071978769453793374) (lf 8523800631) (lf 8523800631)) (lf 139653278580747)) (node (node (lf 102266125508770) (lf 139653278580812) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698569923) (lf 792708308187611144) (lf 14698569923) (lf 14698569923)) (lf 3514795) (lf 94568469676060))) (node (node (node (lf 614411) (lf 105564659859520) (lf 614411) (lf 614411)) (node (lf 9224227823600260169882) (lf 1130485979237498892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510666338460) (lf 7969741118750436147220) (lf 121510666338460) (lf 121510666338460)) (lf 3522881)) (node (node (lf 48929945346069) (lf 12214517814) (lf 48929945346069) (lf 48929945346069)) (node (lf 42336097181763) (lf 137999447556128) (lf 42336097181763) (lf 42336097181763)) (node (lf 69826438324303) (lf 882806693175001126) (lf 69826438324303) (lf 69826438324303)) (lf 3219847)) (node (node (lf 1564827) (lf 1144019866924712000) (lf 1564827) (lf 1564827)) (node (lf 972891882211803272) (lf 1130525566220091472) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 136905775325369) (lf 972891875701358672) (lf 136905775325369) (lf 136905775325369)) (lf 119858310889496)) (node (node (lf 4228243499) (lf 1117018066141511764) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 891787499989942280) (lf 119311307415701) (lf 119311307415701)) (lf 3260687) (lf 9150404801462079504412))) (node (node (node (lf 3288473613) (lf 14228488276) (lf 3288473613) (lf 3288473613)) (node (lf 11732417495893935570990) (lf 1130496974890811412) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504007331) (lf 7674566193072293806102) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 50031738707987) (lf 1035927976967716918) (lf 50031738707987) (lf 50031738707987)) (node (lf 98530627489893313900199942) (lf 1130507971483648042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974931) (lf 972878685991010346) (lf 974931) (lf 974931)) (lf 102266124582919)) (node (node (lf 12013854883) (lf 9371981922920320254016) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 828743704423596040) (lf 44535388921869) (lf 44535388921869)) (lf 2056429) (lf 13422362648)) (node (node (lf 12282388643) (lf 139653278580822) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 7453151215494289850380) (lf 66526426882133) (lf 66526426882133)) (lf 3162395) (lf 9371810766343270563868)))) (node (node (node (node (lf 1335429) (lf 126454307012636) (lf 1335429) (lf 1335429)) (node (lf 100617327796375) (lf 16643981418) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 7305676342096147333132) (lf 51133398212635) (lf 51133398212635)) (lf 3309867)) (node (node (lf 12013756563) (lf 1117019162968784998) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 1130525562327777302) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 7453277323980437848090) (lf 135805189808295) (lf 135805189808295)) (lf 3473755)) (node (node (lf 10478164982626875818004) (lf 981886979388653626) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 48933166964745) (lf 111063023444042) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859763) (lf 972886383511928902) (lf 1859763) (lf 1859763)) (lf 704523)) (node (node (lf 860209) (lf 7114244172) (lf 860209) (lf 860209)) (node (lf 1513254010252525584) (lf 7674566185375712411656) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 1148555360443678910) (lf 16643981336))) (node (node (node (lf 581639) (lf 981884785868357686) (lf 581639) (lf 581639)) (node (lf 34638576115739) (lf 138001058430984) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224362949183415074970) (lf 828747003763834900) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473723)) (node (node (lf 116558702747780) (lf 9371810780636921724982) (lf 116558702747780) (lf 116558702747780)) (node (lf 6644392003) (lf 1130494776672829472) (lf 6644392003) (lf 6644392003)) (node (lf 58830516477995) (lf 7674737335355692335136) (lf 58830516477995) (lf 58830516477995)) (lf 3391859)) (node (node (lf 121506572181645) (lf 125356808683578) (lf 121506572181645) (lf 121506572181645)) (node (lf 110514274869385) (lf 138001460822078) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114800375) (lf 7674737355146901635140) (lf 17114800375) (lf 17114800375)) (lf 837755296490422296)) (node (node (lf 103915728511117) (lf 14227783764) (lf 103915728511117) (lf 103915728511117)) (node (lf 51133264076821) (lf 972878683709308936) (lf 51133264076821) (lf 51133264076821)) (lf 3227913) (lf 1035922482765021212))) (node (node (node (lf 1207006482650996746) (lf 109962706370632) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12953559213) (lf 1130496974353940492) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 7969786154746709934100) (lf 69825364451407) (lf 69825364451407)) (lf 3227973)) (node (node (lf 18143619751945) (lf 1144014369366655030) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111478853827) (lf 134702523793446) (lf 117111478853827) (lf 117111478853827)) (node (lf 13503584176538181550126) (lf 972878685722574886) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3441021)) (node (node (lf 1827007) (lf 12885606464) (lf 1827007) (lf 1827007)) (node (lf 58829979623499) (lf 138003608305758) (lf 58829979623499) (lf 58829979623499)) (lf 136905573990584) (lf 954863182198259736)) (node (node (lf 7449600047) (lf 14630469718) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 8191327221019652587528) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195157) (lf 8043618171436002656284))) (node (node (node (lf 5435957257) (lf 1409110) (lf 5435957257) (lf 5435957257)) (node (lf 106115691405495) (lf 1130514567077117972) (lf 106115691405495) (lf 106115691405495)) (node (lf 134156258156770) (lf 828753600967917590) (lf 134156258156770) (lf 134156258156770)) (lf 3244369)) (node (node (lf 10404369013426299748362) (lf 9372062982216054931510) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 98531217821735768159698950) (lf 1130517867088445482) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 972878686393663536) (lf 811091) (lf 811091)) (lf 102259682131979)) (node (node (lf 1017911383730471075) (lf 13422395464) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 59928551710733) (lf 8191020976244990836744) (lf 59928551710733) (lf 59928551710733)) (lf 2007261) (lf 136347495530520)) (node (node (lf 837769598262853778) (lf 14630600794) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882073) (lf 666609717644263436) (lf 66526426882073) (lf 66526426882073)) (lf 3293467) (lf 981870486714155036)))) (node (node (node (node (lf 1597603) (lf 125354795417628) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651925142) (lf 139653278580842) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 999900281742016524) (lf 50033349713947) (lf 50033349713947)) (lf 3309873)) (node (node (lf 1946361877) (lf 837769591349788726) (lf 1946361877) (lf 1946361877)) (node (lf 106115557171361) (lf 1130494776270176282) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108012517094375590) (lf 972862188887408666) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3318163)) (node (node (lf 88521223397517) (lf 1144016568389910586) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120437257) (lf 134704671424600) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007269) (lf 972888582535184458) (lf 2007269) (lf 2007269)) (lf 119853881704455)) (node (node (lf 58827831894059) (lf 119853881704524) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839167571) (lf 6494001586253917896712) (lf 5839167571) (lf 5839167571)) (lf 3187075) (lf 139653278580760))) (node (node (node (lf 9740205143287027277830) (lf 864793394579767354) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11585104751532957909018) (lf 1130514566271811592) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869901) (lf 6493974571253223391252) (lf 6241869901) (lf 6241869901)) (lf 3211583)) (node (node (lf 10256632912558071889926) (lf 12214435894) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 15235326147) (lf 101165808181280) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176132714901618730) (lf 972865487422292000) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375481)) (node (node (lf 8117414157133615939724) (lf 1144016568390074426) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119311039013061) (lf 1130525565549002822) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114783927) (lf 936856481612562500) (lf 17114783927) (lf 17114783927)) (lf 125354794778648)) (node (node (lf 1062946280693907596) (lf 9150566961834990714964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544200348022960848916) (lf 7305793433487435923464) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3195149) (lf 6863008536317934354460))) (node (node (node (lf 11543879812) (lf 119858310889548) (lf 11543879812) (lf 11543879812)) (node (lf 35738356244535) (lf 1130507969470382092) (lf 35738356244535) (lf 35738356244535)) (node (lf 17047478490) (lf 972878684514615316) (lf 17047478490) (lf 17047478490)) (lf 3211591)) (node (node (lf 10330573015638421454868) (lf 9371927874227233570870) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 117111478853765) (lf 1130512369261789222) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960177) (lf 8191210143922015158310) (lf 16040960177) (lf 16040960177)) (lf 3359103)) (node (node (lf 35736342700049) (lf 981890278997311552) (lf 35736342700049) (lf 35736342700049)) (node (lf 99740291179273090748661770) (lf 5682227753418909384712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1007707) (lf 12482723864)) (node (node (lf 1369129474381430800) (lf 1144034160575987798) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232775720983) (lf 5682263784414951669772) (lf 52232775720983) (lf 52232775720983)) (lf 3162391) (lf 7379562406379015110684))) (node (node (node (lf 1204243) (lf 125358956707930) (lf 1204243) (lf 1204243)) (node (lf 140200686117047) (lf 1130488178931875862) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 972878684648833046) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 120407060603027) (lf 1026926280639512634) (lf 120407060603027) (lf 120407060603027)) (node (lf 126457260597442) (lf 1130534359763107882) (lf 126457260597442) (lf 126457260597442)) (node (lf 2056437) (lf 891817192172601406) (lf 2056437) (lf 2056437)) (lf 125356808290315)) (node (node (lf 12215181474) (lf 119860189937736) (lf 12215181474) (lf 12215181474)) (node (lf 6376005711) (lf 6493929528659879837704) (lf 6376005711) (lf 6376005711)) (lf 1810621) (lf 1035944469373550616)) (node (node (lf 34638307581975) (lf 1117018066544164954) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 6125012663782550487052) (lf 66526426767385) (lf 66526426767385)) (lf 3522845) (lf 116558702215196)))) (node (node (node (node (lf 13221568645) (lf 1144000075715657756) (lf 13221568645) (lf 13221568645)) (node (lf 136902151184567) (lf 1130484879457419272) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584816600607743361050) (lf 7969903243938975268876) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473717)) (node (node (lf 10182981046451145187346) (lf 837769593363054646) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 869299194305052832) (lf 1130507970409906202) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047274569) (lf 747685506053357600) (lf 7047274569) (lf 7047274569)) (lf 3391851)) (node (node (lf 121506572230805) (lf 981886980462428218) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333810761) (lf 16443179112) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121147479) (lf 999917876880851032) (lf 8121147479) (lf 8121147479)) (lf 868363)) (node (node (lf 102815948431523) (lf 868428) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107586579) (lf 747672311913824264) (lf 6107586579) (lf 6107586579)) (lf 3293443) (lf 819749700650844188))) (node (node (node (lf 1638537) (lf 1144016571477246010) (lf 1638537) (lf 1638537)) (node (lf 9224227824150620029098) (lf 1130525561388253192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241755165) (lf 7969714097152671875092) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 12282159251) (lf 8043735279319965663286) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 1130514567882424352) (lf 14161633475) (lf 14161633475)) (node (lf 1941677) (lf 7305703377987562766374) (lf 1941677) (lf 1941677)) (lf 3473785)) (node (node (lf 1319063) (lf 105558888251456) (lf 1319063) (lf 1319063)) (node (lf 972891882211819716) (lf 1130522267282505802) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1693419988264484952) (lf 8191291226307494019142) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 100067101294616)) (node (node (lf 3288719403) (lf 14227947604) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 882780300735184904) (lf 119311307530389) (lf 119311307530389)) (lf 3326221) (lf 8043600157037493141532))) (node (node (node (lf 385041) (lf 136350985551948) (lf 385041) (lf 385041)) (node (lf 69823350956087) (lf 1130485979774369812) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 891794097059708948) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 137999850209318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15973843120) (lf 8191327237512327004198) (lf 15973843120) (lf 15973843120)) (lf 3539327)) (node (node (lf 1297071879269580816) (lf 12885770304) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1786059) (lf 5682263782215928414216) (lf 1786059) (lf 1786059)) (lf 2056379) (lf 125357210992664)) (node (node (lf 450611) (lf 16643981398) (lf 450611) (lf 450611)) (node (lf 103367511432038939215151126) (lf 828743704692031500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231) (lf 1026926278626246684))) (node (node (node (lf 5570224147) (lf 15436447846) (lf 5570224147) (lf 5570224147)) (node (lf 17114325179) (lf 1130500273559961622) (lf 17114325179) (lf 17114325179)) (node (lf 61029808136231) (lf 6125039693076896153626) (lf 61029808136231) (lf 61029808136231)) (lf 3408215)) (node (node (lf 14698373275) (lf 9371810782835944980538) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453701) (lf 1130514568956166192) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056439) (lf 999903583229689918) (lf 2056439) (lf 2056439)) (lf 12885426183)) (node (node (lf 126456052375714) (lf 13422641224) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (lf 69826975227967) (lf 139646433148952)) (node (node (lf 101717107957927) (lf 1144034160576118874) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006204616) (lf 7453178237092054122508) (lf 136354006204616) (lf 136354006204616)) (lf 3277089) (lf 981870486714236956))))) (node (node (node (node (node (lf 548883) (lf 8486484144393913319452) (lf 548883) (lf 548883)) (node (lf 135802102669479) (lf 15435907174) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 7969714092754625363980) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 10403111059) (lf 136354744074360) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 1130514567211335702) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 720660609754202138) (lf 135805726941383) (lf 135805726941383)) (lf 3359067)) (node (node (lf 18143888236557) (lf 116560715481146) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729796874311) (lf 138001461477438) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056403) (lf 107764488405060) (lf 2056403) (lf 2056403)) (lf 139646433067019)) (node (node (lf 7046832167) (lf 14227767372) (lf 7046832167) (lf 7046832167)) (node (lf 44535388905489) (lf 828750301493461000) (lf 44535388905489) (lf 44535388905489)) (lf 14093884496544902398014) (lf 1867800))) (node (node (node (lf 73735) (lf 100067101474870) (lf 73735) (lf 73735)) (node (lf 16644571321) (lf 1130496974085505032) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029675210) (lf 7969669061156398088212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359035)) (node (node (lf 116558702747794) (lf 8486367065097252634678) (lf 116558702747794) (lf 116558702747794)) (node (lf 5033730115) (lf 1130525562596212762) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801099) (lf 7305793446681575456800) (lf 61030076801099) (lf 61030076801099)) (lf 3342703)) (node (node (lf 103914654638221) (lf 12483117114) (lf 103914654638221) (lf 103914654638221)) (node (lf 99135754527527676485877768) (lf 1130517868430622782) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986798679) (lf 130854232637544) (lf 7986798679) (lf 7986798679)) (lf 139646433312779)) (node (node (lf 12483649698) (lf 126450951569484) (lf 12483649698) (lf 12483649698)) (node (lf 14698569875) (lf 855785093397463048) (lf 14698569875) (lf 14698569875)) (lf 3383707) (lf 981879287236476956))) (node (node (node (lf 42333143965709) (lf 1144019870012129344) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953559227) (lf 1130488178260787212) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 8191102047635353419796) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 18143619768329) (lf 125356540084278) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953868503918762827842) (lf 1130534359092019232) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 69826438324271) (lf 891813892429758502) (lf 69826438324271) (lf 69826438324271)) (lf 3375485)) (node (node (lf 1826971) (lf 116561118134336) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 138002668781648) (lf 1663051) (lf 1663051)) (node (lf 136905708437720) (lf 999913473465630800) (lf 136905708437720) (lf 136905708437720)) (lf 15302230040)) (node (node (lf 7449468971) (lf 1035944469642133588) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 7969930263337716285448) (lf 121510330671253) (lf 121510330671253)) (lf 3293455) (lf 9371765730346996776988))) (node (node (node (lf 5435957261) (lf 125358554054740) (lf 5435957261) (lf 5435957261)) (node (lf 11732696719620923932718) (lf 134702523645972) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1035953273856082082) (lf 7969714098252183502870) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3293515)) (node (node (lf 10404224881745549475850) (lf 9371981917422762115126) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 98531217785703672605851654) (lf 1130511270018580522) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 999900283755282474) (lf 974899) (lf 974899)) (lf 1409035)) (node (node (lf 15235080355) (lf 1144019866924957760) (lf 15235080355) (lf 15235080355)) (node (lf 59928551710789) (lf 7305577260705321746440) (lf 59928551710789) (lf 59928551710789)) (lf 2056413) (lf 1117002666804314136)) (node (node (lf 12282388627) (lf 139646433312854) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 7674512144379207122956) (lf 48934106603545) (lf 48934106603545)) (lf 3195163) (lf 900805692481929244)))) (node (node (node (node (lf 1597573) (lf 10469851164) (lf 1597573) (lf 1597573)) (node (lf 105015642742935) (lf 17046683754) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905995) (lf 8191120057635816423436) (lf 52232909905995) (lf 52232909905995)) (lf 3326251)) (node (node (lf 14161240211) (lf 136350985551978) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389089) (lf 137998776467478) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846534) (lf 972878684917268506) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490139)) (node (node (lf 10478164982626875817996) (lf 12482953274) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729259986953) (lf 138002266783818) (lf 57729259986953) (lf 57729259986953)) (node (lf 1728691) (lf 999907981276201030) (lf 1728691) (lf 1728691)) (lf 139646433148939)) (node (node (lf 860169) (lf 14630469708) (lf 860169) (lf 860169)) (node (lf 1513254010252492816) (lf 7969714090555602108424) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1148555360443547838) (lf 17046683672))) (node (node (node (lf 1122313) (lf 12215222326) (lf 1122313) (lf 1122313)) (node (lf 34638576050203) (lf 1130507969201946632) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 7305604288900155785236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506491)) (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 1130496975696117792) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133265261609034) (lf 891800694129475616) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506547)) (node (node (lf 6936696433977169445004) (lf 1144039662160953402) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 119311039013063) (lf 1130534361105285182) (lf 119311039013063) (lf 119311039013063)) (node (lf 16712130791) (lf 891820485338775620) (lf 16712130791) (lf 16712130791)) (lf 85767007469592)) (node (node (lf 130304007577741) (lf 1035944469373567060) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 999900281473581064) (lf 48933972254741) (lf 48933972254741)) (lf 3260681) (lf 94568469839900))) (node (node (node (lf 95118293049477) (lf 1117002670294368328) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953559197) (lf 1130500272888872972) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 792714905257377812) (lf 69825364418639) (lf 69825364418639)) (lf 3260741)) (node (node (lf 48930482233365) (lf 119858981978166) (lf 48930482233365) (lf 48930482233365)) (node (lf 125907571876035) (lf 138001058676774) (lf 125907571876035) (lf 125907571876035)) (node (lf 17114718439) (lf 999900283486847014) (lf 17114718439) (lf 17114718439)) (lf 3473789)) (node (node (lf 999903581619568790) (lf 125357211172928) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 58829979639883) (lf 1130534363252768862) (lf 58829979639883) (lf 58829979639883)) (lf 2056315) (lf 12214255640)) (node (node (lf 1450033) (lf 125358956036182) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 972852293282758664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227925) (lf 102265050841116))) (node (node (node (lf 3288604689) (lf 15302230102) (lf 3288604689) (lf 3288604689)) (node (lf 12953575611) (lf 972858891627593748) (lf 12953575611) (lf 12953575611)) (node (lf 134155788370116) (lf 7453232285785140805654) (lf 134155788370116) (lf 134155788370116)) (lf 3260753)) (node (node (lf 12550643867) (lf 864793388137316410) (lf 12550643867) (lf 12550643867)) (node (lf 127007083520195) (lf 1130522265135022122) (lf 127007083520195) (lf 127007083520195)) (node (lf 679987) (lf 101166881767472) (lf 679987) (lf 679987)) (lf 102260353220619)) (node (node (lf 6912663591) (lf 109958276939848) (lf 6912663591) (lf 6912663591)) (node (lf 44535388872717) (lf 666607518621007880) (lf 44535388872717) (lf 44535388872717)) (lf 2007229) (lf 981901273039798296)) (node (node (lf 20669939732) (lf 136354072559706) (lf 20669939732) (lf 20669939732)) (node (lf 66526426865737) (lf 8781316788803793485836) (lf 66526426865737) (lf 66526426865737)) (lf 3375389) (lf 10469605404)))) (node (node (node (node (lf 106663500726404) (lf 1144039660147687452) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076626847213796245654) (lf 1144040757645885542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961290) (lf 101164465848332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375413)) (node (node (lf 46731190542357) (lf 8043618185729653817398) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288670369) (lf 1130496975293464602) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720617126) (lf 6494001599448057430048) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795)) (node (node (lf 103914654638235) (lf 119859250413626) (lf 103914654638235) (lf 103914654638235)) (node (lf 57730333745221) (lf 118759604838488) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007253) (lf 999910180299456586) (lf 2007253) (lf 2007253)) (lf 1144034160575987723)) (node (node (lf 1342104577880973322) (lf 1144034160575987788) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 6107603027) (lf 828753600028393480) (lf 6107603027) (lf 6107603027)) (lf 3195139) (lf 1144040757645852696))) (node (node (node (lf 1122436) (lf 102266124730426) (lf 1122436) (lf 1122436)) (node (lf 11585104751532957843482) (lf 1130517864806744072) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869853) (lf 828750302298767380) (lf 6241869853) (lf 6241869853)) (lf 3244351)) (node (node (lf 10256777027746147745798) (lf 125356540002358) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13624729795) (lf 138001058627616) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 999887085186564128) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 8117414155484147122316) (lf 9372062984415078187066) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455598217) (lf 138001997692998) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781943) (lf 972885278631592004) (lf 16577781943) (lf 16577781943)) (lf 1035913683047514136)) (node (node (lf 8707709976289488486540) (lf 9371927890719907987540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544200349672429617172) (lf 7674728314962298044424) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3244301) (lf 7084369465202851627036))) (node (node (node (lf 11544002701) (lf 1409100) (lf 11544002701) (lf 11544002701)) (node (lf 35738356244527) (lf 1130514566540247052) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 999900282278887444) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 10330573011789929414664) (lf 15302311990) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125907571875973) (lf 1130514568285077542) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040730801) (lf 7969885243834116915238) (lf 16040730801) (lf 16040730801)) (lf 3383707)) (node (node (lf 10625612834976674545680) (lf 9371927879724791709760) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 99740291233317385788735498) (lf 5903588682303826657288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1007675) (lf 125356808290328)) (node (node (lf 12953460909) (lf 1867862) (lf 12953460909) (lf 12953460909)) (node (lf 48934106488855) (lf 5903624713299868942348) (lf 48934106488855) (lf 48934106488855)) (lf 3211543) (lf 864776896133988380))) (node (node (node (lf 1543675923) (lf 119858311020634) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 1130491477466808342) (lf 17114341567) (lf 17114341567)) (node (lf 61029942616135) (lf 999900282413105174) (lf 61029942616135) (lf 61029942616135)) (lf 3490133)) (node (node (lf 120409073885339) (lf 8486367067296275890234) (lf 120409073885339) (lf 120409073885339)) (node (lf 15436677319) (lf 138001058758704) (lf 15436677319) (lf 15436677319)) (node (lf 2007267) (lf 909831590682116158) (lf 2007267) (lf 2007267)) (lf 102261695397899)) (node (node (lf 15436406946) (lf 9371927884122838220872) (lf 15436406946) (lf 15436406946)) (node (lf 7449747535) (lf 828744803935240200) (lf 7449747535) (lf 7449747535)) (lf 1126034063100707004) (lf 116555346771992)) (node (node (lf 65425170161687) (lf 1035947768177016922) (lf 65425170161687) (lf 65425170161687)) (node (lf 12691760790363645214744) (lf 6272586616372495335436) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178785) (lf 1026937273742688284)))) (node (node (node (node (lf 10000375941) (lf 9372062967922403770396) (lf 10000375941) (lf 10000375941)) (node (lf 12886417590) (lf 1130485978969063432) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825607806998102042) (lf 8191264172823892541452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3506485)) (node (node (lf 117108525670547) (lf 9150422830154240180278) (lf 117108525670547) (lf 117108525670547)) (node (lf 869299194036617376) (lf 1130511268944838682) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8121032777) (lf 792721502327144480) (lf 8121032777) (lf 8121032777)) (lf 3441003)) (node (node (lf 121506572230797) (lf 9150566947541339553850) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933703852041) (lf 138004682702958) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147447) (lf 118759604682840) (lf 8121147447) (lf 8121147447)) (lf 16643981323)) (node (node (lf 102266125508770) (lf 16643981388) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698586323) (lf 828759097586614280) (lf 14698586323) (lf 14698586323)) (lf 3318163) (lf 837764099160358940))) (node (node (node (lf 106507) (lf 105564659695680) (lf 106507) (lf 106507)) (node (lf 9224227824150620029082) (lf 137997836943368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 720657311219318804) (lf 14832853205) (lf 14832853205)) (lf 3375425)) (node (node (lf 12215050386) (lf 116560447045686) (lf 12215050386) (lf 12215050386)) (node (lf 15235375299) (lf 1130517866417356832) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 7969786164642314584102) (lf 15906676909) (lf 15906676909)) (lf 3506553)) (node (node (lf 1564833) (lf 12885524544) (lf 1564833) (lf 1564833)) (node (lf 936859236700815496) (lf 1130525565817438282) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 206716307161192) (lf 936857581124190278) (lf 206716307161192) (lf 206716307161192)) (lf 11543347224)) (node (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 7674737322161552801800) (lf 117112149942421) (lf 117112149942421)) (lf 3162383) (lf 100066027552796))) (node (node (node (lf 9961593105863934033926) (lf 139649520484428) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 34638576148527) (lf 1130488178797658132) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 7674755343157132083220) (lf 15369789635) (lf 15369789635)) (lf 3424585)) (node (node (lf 32437539397651) (lf 139650191573046) (lf 32437539397651) (lf 32437539397651)) (node (lf 1026937276495052932) (lf 1130534359494672422) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973613744) (lf 972868785957175334) (lf 15973613744) (lf 15973613744)) (lf 196619)) (node (node (lf 12953329821) (lf 136352327729216) (lf 12953329821) (lf 12953329821)) (node (lf 14631395522) (lf 5903624711100845686792) (lf 14631395522) (lf 14631395522)) (lf 1007709) (lf 105560230330392)) (node (node (lf 483379) (lf 17046683734) (lf 483379) (lf 483379)) (node (lf 103367511405016791359471638) (lf 7010429357724455305228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3408153) (lf 8486367050803601473564))) (node (node (node (lf 10134659219) (lf 1409130) (lf 10134659219) (lf 10134659219)) (node (lf 17114325175) (lf 138001058545686) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118798918) (lf 828750302701420570) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424599)) (node (node (lf 120409073868947) (lf 109963645616186) (lf 120409073868947) (lf 120409073868947)) (node (lf 48933166964805) (lf 1103500667773452336) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 104465953521726) (lf 2023651) (lf 2023651)) (lf 12885426187)) (node (node (lf 401447) (lf 136352864600136) (lf 401447) (lf 401447)) (node (lf 6375989319) (lf 675614717875765256) (lf 6375989319) (lf 6375989319)) (lf 69826975096895) (lf 14630469656)) (node (node (lf 101717107957911) (lf 15436906598) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564360392) (lf 7969687071156861091852) (lf 14564360392) (lf 14564360392)) (lf 3293473) (lf 10469687324))))) (node (node (node (node (node (lf 1161964988953346054) (lf 9371927859933582409756) (lf 1161964988953346054) (lf 1161964988953346054)) (node (lf 105015642841255) (lf 136354877866086) (lf 105015642841255) (lf 105015642841255)) (node (lf 52233044189259) (lf 828753600296828940) (lf 52233044189259) (lf 52233044189259)) (lf 3244331)) (node (node (lf 12013723795) (lf 139653278957694) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028256) (lf 1130517865746268182) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941351) (lf 828753601236353050) (lf 135805726941351) (lf 135805726941351)) (lf 3391835)) (node (node (lf 15944730714125) (lf 1026937275755954234) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453641) (lf 134703329247300) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056371) (lf 1071964475802632260) (lf 2056371) (lf 2056371)) (lf 125358553333771)) (node (node (lf 7046750217) (lf 125358553333836) (lf 7046750217) (lf 7046750217)) (node (lf 12396576851988690042896) (lf 7231844327605877866504) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140204310388959) (lf 15435874328))) (node (node (node (lf 188423) (lf 954863188104085558) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 1130500272620437512) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 675621314945531924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391803)) (node (node (lf 116558232961156) (lf 864791191127326774) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033746499) (lf 137999044902938) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801067) (lf 882793494874718240) (lf 61030076801067) (lf 61030076801067)) (lf 3482023)) (node (node (lf 121506840682637) (lf 136351925076026) (lf 121506840682637) (lf 121506840682637)) (node (lf 114912455614661) (lf 1130522266477199422) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798647) (lf 972881980096708670) (lf 7986798647) (lf 7986798647)) (lf 94568469200920)) (node (node (lf 97318390292621) (lf 1144050653250650188) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 891813890416492552) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178761) (lf 11544002588))) (node (node (node (lf 1206980094371930122) (lf 109962706124872) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12685107373) (lf 1130491476795719692) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 747678908983590932) (lf 52232909938767) (lf 52232909938767)) (lf 3178821)) (node (node (lf 48930482233367) (lf 1035927976699150390) (lf 48930482233367) (lf 48930482233367)) (node (lf 1459208065542299714) (lf 1130496976098770982) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 13503516619794991923246) (lf 909828290939273254) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3391869)) (node (node (lf 1564823) (lf 1026937276158607424) (lf 1564823) (lf 1564823)) (node (lf 50033081294923) (lf 1130525566756962392) (lf 50033081294923) (lf 50033081294923)) (lf 136905708437688) (lf 11543592984)) (node (node (lf 4228243495) (lf 1144030862041235540) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 8191291192222633558024) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326223) (lf 837755297698627612))) (node (node (node (lf 2214731785) (lf 116559776137300) (lf 2214731785) (lf 2214731785)) (node (lf 11732696719620923899950) (lf 138001058529300) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 130307497681093) (lf 720658410730946582) (lf 130307497681093) (lf 130307497681093)) (lf 3178833)) (node (node (lf 10404368996933625331722) (lf 1116992771199942710) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 98531217821732469624815622) (lf 1130512369530224682) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007699) (lf 972870984980430890) (lf 1007699) (lf 1007699)) (lf 15302230027)) (node (node (lf 12013887651) (lf 9372062987713613070400) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 7674512142180183867400) (lf 42336231399437) (lf 42336231399437)) (lf 2056381) (lf 622616)) (node (node (lf 12550824099) (lf 15302606938) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 7969660049559096819724) (lf 66526426882121) (lf 66526426882121)) (lf 3244315) (lf 8043681221830785957916)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (node (lf 7010591510958326464662) (lf 139654620758136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 855785093665898508) (lf 52232909905947) (lf 52232909905947)) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 139649520484458) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691323553) (lf 1130534358420930582) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 999900282681540634) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539291)) (node (node (lf 10478164980977407000588) (lf 125356808519738) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852101) (lf 134704134553680) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224480056518695862450) (lf 108864000032838) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14630469643)) (node (node (lf 7046832137) (lf 125358956036172) (lf 7046832137) (lf 7046832137)) (node (lf 1712328) (lf 8191075019440519381000) (lf 1712328) (lf 1712328)) (lf 1148555359906676926) (lf 126459138850840))) (node (node (node (lf 1677860873) (lf 125356540788790) (lf 1677860873) (lf 1677860873)) (node (lf 32439015923739) (lf 1130511267736879112) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 7969687075554907602964) (lf 1810525) (lf 1810525)) (lf 3522875)) (node (node (lf 47830433718291) (lf 954863182198439990) (lf 47830433718291) (lf 47830433718291)) (node (lf 13624713411) (lf 1130500274231050272) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261609002) (lf 909815092638990368) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539315)) (node (node (lf 8117288054694580748428) (lf 1035930175990972474) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 114912455614601) (lf 1130514570432561222) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712130743) (lf 7969930296323065118788) (lf 16712130743) (lf 16712130743)) (lf 981870486713761816)) (node (node (lf 846773498580123788) (lf 116555346788436) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12544200349672429731908) (lf 101164197412872) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3326217) (lf 1116987276057837596))) (node (node (node (lf 94568470126724) (lf 116559775957068) (lf 94568470126724) (lf 94568470126724)) (node (lf 12684992669) (lf 134702523580428) (lf 12684992669) (lf 12684992669)) (node (lf 1576329145188302926) (lf 855785094202769428) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3342661)) (node (node (lf 48929945329673) (lf 8486484158687564480566) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182403) (lf 1130507971215212582) (lf 125908377182403) (lf 125908377182403)) (node (lf 17047609574) (lf 101166210678822) (lf 17047609574) (lf 17047609574)) (lf 3506557)) (node (node (lf 1318945) (lf 105560230510656) (lf 1318945) (lf 1318945)) (node (lf 58829979607107) (lf 138004682096744) (lf 58829979607107) (lf 58829979607107)) (lf 1040507) (lf 125356539822104)) (node (node (lf 4362477615) (lf 119853881704534) (lf 4362477615) (lf 4362477615)) (node (lf 9003002018649834291348) (lf 999873891047030792) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277077) (lf 1026922980091314204))) (node (node (node (lf 5436088337) (lf 11543593046) (lf 5436088337) (lf 5436088337)) (node (lf 140200686117051) (lf 1130525562193559572) (lf 140200686117051) (lf 140200686117051)) (node (lf 1099008066820260036) (lf 7969741119849947774998) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342673)) (node (node (lf 14698127515) (lf 864793388808405050) (lf 14698127515) (lf 14698127515)) (node (lf 13423403202) (lf 1130525563669954602) (lf 13423403202) (lf 13423403202)) (node (lf 13651140118577370775602) (lf 972874283515314224) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 12482723847)) (node (node (lf 10847144912193109417990) (lf 116561655005256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 5903633718300100444168) (lf 5436465227) (lf 5436465227)) (lf 1941725) (lf 14227767320)) (node (node (lf 1499191) (lf 139652607492186) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 6272568601973985820684) (lf 48933972287513) (lf 48933972287513)) (lf 3440925) (lf 125354795171868)))) (node (node (node (node (lf 9463472261) (lf 1035913683316555804) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651826838) (lf 1144050653250650218) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 7453340366678639755276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391797)) (node (node (lf 5704458261) (lf 1026922981836144694) (lf 5704458261) (lf 5704458261)) (node (lf 869299194305118384) (lf 1130500273828397082) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870067985174806694) (lf 828753601639006240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3228003)) (node (node (lf 86322065875085) (lf 1026940574290886714) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166948361) (lf 138003206307928) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523817079) (lf 972891881070067792) (lf 8523817079) (lf 8523817079)) (lf 1867787)) (node (node (lf 1342130966160039946) (lf 1867852) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 6107619411) (lf 7305658325498614562824) (lf 6107619411) (lf 6107619411)) (lf 3219847) (lf 136347495776280))) (node (node (node (lf 13422895236) (lf 981886984891613242) (lf 13422895236) (lf 13422895236)) (node (lf 11585104749883086422042) (lf 1103500665089097736) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820749) (lf 7305631310497920057364) (lf 6241820749) (lf 6241820749)) (lf 3277119)) (node (node (lf 10256777044238889312262) (lf 1116992771199696950) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 14161600707) (lf 1130507970812559392) (lf 14161600707) (lf 14161600707)) (node (lf 7315742797) (lf 828755801064947750) (lf 7315742797) (lf 7315742797)) (lf 3424633)) (node (node (lf 8117414157133615890572) (lf 900825483691229248) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 119310502109321) (lf 1130534361642156102) (lf 119310502109321) (lf 119310502109321)) (node (lf 1144050661371723958) (lf 999906876395864132) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 85769020735512)) (node (node (lf 1062952877763674252) (lf 15302557780) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510599237843) (lf 7969876220142187741192) (lf 121510599237843) (lf 121510599237843)) (lf 3260685) (lf 819740899189112860))) (node (node (node (lf 94568470126724) (lf 15302230092) (lf 94568470126724) (lf 94568470126724)) (node (lf 69823350956091) (lf 1130525561656688652) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 101165002719252) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 10330573015638421454856) (lf 126456051843126) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 125908377182341) (lf 1130517866820010022) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906513073) (lf 8191246172719034187814) (lf 15906513073) (lf 15906513073)) (lf 3408255)) (node (node (lf 1297054836503805968) (lf 15302393920) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14631395522) (lf 7453115184498247565320) (lf 14631395522) (lf 14631395522)) (lf 2089211) (lf 102261695397912)) (node (node (lf 12886352044) (lf 15435874390) (lf 12886352044) (lf 12886352044)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (lf 3227927) (lf 8043645193033766928412))) (node (node (node (lf 1812111379) (lf 1117012565899018330) (lf 1812111379) (lf 1812111379)) (node (lf 12819325111) (lf 1130494776001740822) (lf 12819325111) (lf 12819325111)) (node (lf 61029942616103) (lf 101165136936982) (lf 61029942616103) (lf 61029942616103)) (lf 3539285)) (node (node (lf 12550627475) (lf 864793390150582330) (lf 12550627475) (lf 12550627475)) (node (lf 15436669122) (lf 1130507971886301232) (lf 15436669122) (lf 15436669122)) (node (lf 2007251) (lf 936853188446388286) (lf 2007251) (lf 2007251)) (lf 1144016568389681163)) (node (node (lf 126456052375714) (lf 15302459464) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302214727) (lf 7305586267904576503816) (lf 5302214727) (lf 5302214727)) (lf 2089087) (lf 704536)) (node (node (lf 11437512784544503578646) (lf 9371981937213971415130) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900403601361141784) (lf 828747003226963980) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3211553) (lf 8486457122796149047324)))) (node (node (node (node (lf 13221601413) (lf 837769597792239670) (lf 13221601413) (lf 13221601413)) (node (lf 136352328261814) (lf 1130488177992351752) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350171) (lf 5903633724897170210836) (lf 122610379350171) (lf 122610379350171)) (lf 3522869)) (node (node (lf 117108525670533) (lf 8043645207327418089526) (lf 117108525670533) (lf 117108525670533)) (node (lf 869298094524989600) (lf 1130512368456482842) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61030211084363) (lf 972878685319921696) (lf 61030211084363) (lf 61030211084363)) (lf 3457387)) (node (node (lf 88521223348365) (lf 9371927876426256826426) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874249) (lf 1130511271360757822) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523800679) (lf 1071975470918910040) (lf 8523800679) (lf 8523800679)) (lf 17046683655)) (node (node (lf 11544125602) (lf 17046683724) (lf 11544125602) (lf 11544125602)) (node (lf 14295916739) (lf 7305703361494888349704) (lf 14295916739) (lf 14295916739)) (lf 3350935) (lf 94568469594140))) (node (node (node (lf 221195) (lf 981890283426496576) (lf 221195) (lf 221195)) (node (lf 9224227824150619963546) (lf 1130534357481406472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 6494001592850987663380) (lf 14832853149) (lf 14832853149)) (lf 3408193)) (node (node (lf 18143619768341) (lf 8486457137089800208438) (lf 18143619768341) (lf 18143619768341)) (node (lf 8338874188302428700867) (lf 1130522264463933472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 792724800862027814) (lf 1957999) (lf 1957999)) (lf 3539321)) (node (node (lf 1826977) (lf 1035933474257207360) (lf 1826977) (lf 1826977)) (node (lf 972888033719779464) (lf 138002266128458) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 206716307161176) (lf 972886378143219782) (lf 206716307161176) (lf 206716307161176)) (lf 116559775957016)) (node (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 7969885227341442498568) (lf 121510599237829) (lf 121510599237829)) (lf 3211535) (lf 8486322014807327686684))) (node (node (node (lf 1140957193) (lf 116559775973460) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705591) (lf 1130491477332590612) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 972858890352525332) (lf 15369789603) (lf 15369789603)) (lf 3490121)) (node (node (lf 50029725442067) (lf 125356540248118) (lf 50029725442067) (lf 50029725442067)) (node (lf 1630279) (lf 1130500274902138922) (lf 1630279) (lf 1630279)) (node (lf 15839396016) (lf 8781623047872106397734) (lf 15839396016) (lf 15839396016)) (lf 7113736203)) (node (node (lf 12886220956) (lf 139650862661696) (lf 12886220956) (lf 12886220956)) (node (lf 14631395522) (lf 6124985639985762959368) (lf 14631395522) (lf 14631395522)) (lf 893021) (lf 1116998268757737496)) (node (node (lf 3959873587) (lf 15301689430) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (lf 3490073) (lf 864776897476165660))) (node (node (node (lf 10403094675) (lf 16644407416) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287689398) (lf 1130507970141470742) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 131407143526599) (lf 7305631313796454940698) (lf 131407143526599) (lf 131407143526599)) (lf 3490135)) (node (node (lf 981886983818403986) (lf 981886979388571706) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 57729259987013) (lf 1130525564072607792) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 1071961177267748926) (lf 2023635) (lf 2023635)) (lf 954873077803057159)) (node (node (lf 319497) (lf 139651399532616) (lf 319497) (lf 319497)) (node (lf 7449731143) (lf 5903651732698609958920) (lf 7449731143) (lf 7449731143)) (lf 69826438225983) (lf 125358956036120)) (node (node (lf 105015777091751) (lf 1867882) (lf 105015777091751) (lf 105015777091751)) (node (lf 16644776148) (lf 6125039685380314759180) (lf 16644776148) (lf 16644776148)) (lf 3227943) (lf 1035913683047989276))))))
set_option maxRecDepth 524288 in
private def p24558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156c31e8dbb1ac925962ad89649c0b155c2ad8839111e095c42149658c7a23da474ca931536141c27d855b14e608640f9863d1135229e1458a988c7b155c31e825304be259231ec55711d2095c45346258c7a18926ddc25b1135358619984de95eb15642ad807f022e03fa369c6d50da6367a2e5c5cb0d8616a241eca9509522a820e8c1cd03a206fc027817d15991e8e6b08a1e83a3013c6dd81cd0ace155c2ad8143028e052c09e84cf1bba0a7c57a848904fe07bc3d18b0916320df40e781d114fa2a641eb80791bc11e8e2ac8557108a20fc41e84491631013e0be8143009e1e8c0ff8dd31446063c56d47a382fa050c0a38dbb1bba15642ab855b04fe0a040a587a314ee2b1c7028ad9004e06ec2ce87b186fa0de470347a382e6002c01a818b031228f2027c147027a159c2b285590aae04c470981ff02e6052c005804f14821c9c3d887a50f361e8c0588e1588922a2a709c5670aca04c453b8aab1526298405f81030e4d29067098e151482040c5224e158212041452e4e1394be2a440838a469c2302cc03c807514b9383e2ac8ae91afa2b9a706c5f91c171ac42d54e098ab228cc6be8a309c0f2b546be8ad29bc3009c02e8de1017138160348063144636e45244e038daa1892700c47708f62cd26ffc06d00d228826cdcd9b0a7937f62b184da9bf70f4c4e74df98202039a01bc019006d37de56a847b165d37d636185b29aab13bc2b08d550d5137ce36186049be30cbc01b4def820a01740248ded8b7a1b042d84deb802e013a6f4c5670aca005c00c81349bcf0dec1bf8b2e8b3f196c02e859f0b8d37962e0805c9bc7017417285c11bbf1ac432a4dcf805200ac5694dc58ab20d6a57ac5670ab6155c28384fb042a0a7c13f42eb854e0f5c1754a678ab20dec1bf8afb1afa2be22cbc4a9054e10441aa41bf9b9e37146dd85930b2e2b842c98dcf0b2e159c2ad855700822bd409e829f04fe07bc106814b028629f455a81bf1bbe02fc01a801914cd2bd62c98dcf0b2e2bd26e9c0190069165e6e28dbb0ace15942ac81ff027a05cc0a581430016004c099835f1ba6165c5578a97149a2bfc6f18afa8b2f379401385969bcb159c2b281330ab2292c54a8aad15d22bbc6f1c10508221e926e9c1471b76374c53c46138c2601726ebc6b10bad06fe0df8a7d156a2a64013807900da02cc6eb8de18bae1ac42e04ddf9456009c0df8069156a2a646eb80c500f2184e2e18d750165167602e85c503a616743094ddd807e010454a4dd58d82174a6e7cdcf02e607fc6dc8dd49bb7005c0294dd9804e36fa6dac05d1b6a169a6ebca7d1632009c1c0805c8bd31a842f445978312165c01a8a328b2f0714020855906f612a443a81970c0a165c2df805d00da2a442088ac09bab2bd40c48a2a9ba7050c00985590296051c1af8a73150a2a2c254841110e9373e2b3856314e206c4005805294e3156c6e845938ace158c2ad8a710b26373c0d88dd182c206926e7c5931b962c726e6c47305d5372e2ad8557051607fc13f45938b262b740bf8db9147d372614081ef04fd164e53885670ac6164c0db4dc78d8617922c9ca59027a2b14030803d0ab615640d2801302862aa408280470b62164c2f1814b028e0d7c5a68a8f168201e420880e69b8b159c2b181b88ca31b043284dc38d8616fa6e0cdb50be936fe02e85bd0b2617d40ab4dbd8ba61b042d34db78bee1b0c2e54a719b6e15640a58147028604f45a68a8f14e22d046be8b3707ae21a26ddc55b034136de2ac814b02862d3455484111b6d36e600b80348d371b2434d4db786b62d02300c60100ba16742e24db58d8216f2538caa9158a29c42b385650ab210443d28db3826604c400e805294e30404081810514e2296400e804e9b6315641be83791b5f2cdc6be8b409b5b158c28184f3003611ba6d5c01b007136a628b85831a9a14ea6aec01b1ab916962c186d30b4a1b1636285609b4f13342c5416582c605942874da58a220fe42a24da3876219d429f85a38b461af26d0c5150ae9367e28b8d729b3b07b46cdc6b50c2f1b2430b45a18d6e168432082849b3314bc288821b0a8d0f6629282e107b1152629785110436152231ec5a50c79365e29185848c431b543104d738a9e161230cc619050e1684320468583da15846b986188ce71ae433945ed8d0a1b542f64d958aae14ac2c54d938c3a03642efc5a30bbd364634686950c59363e36a86849b1b14442a246798daa19e26c5c55b047a08fc0f3819e8bdf17bc6c4c6b90c311196007801108c9361e05883da9b0b09342ba44698a2611a42b783c69b070e4c1d74d818012004416c4d7f84de08f26bec2b506bd18c63188bc5060a2efa318cd7917920c245de42418ab6091c120460f8ab60902132c1bd03a6099430786c10c6135ee2ab824b0ae935e618d8303178535de32b8d758d4217626b9c6b90d9535c629584529adf0ce401b4d6d86de0e2a6b5c337006d35a609f8d609acf01f4051454b8a22152a6b2c5570ab624ca6b1c6c10ccd3586519841114750d5e157835685e30ab41784d5f865e0bc26aec335006d356e19782ee9ab3158414286c70d9218fa6abc4330aa60d2c25b84150ac21a146aac6d50d89354e28684ff028235460a182129a9f154c219834b083535363598d4b8daa1b4a6a4c51b07d614fa6a3c51d0a7d0e861cf83a10029) (q (ReplayFast.packedGroup 6 0x1ac42d3865515a22b542548add15b600cc0c7831f1592135456b4e3f804a0c640194ad182fe1ec471980250ab235f41af8ad305420abc1eb82e306022b423d8c5590f6138de2ac85571c6e36c61bc838106fa36c426784891c730d6c5974e37828638dc0c68b2a9c6f29c471b8e389c77072c5794e379c6e195435885c101b600bc09c8025005a01040e1805d00ce37fc0358aaf157a38ec71ec4a909aa2b1271bce371c7537362ac8b231afa0d7c590801305420f5c6e6817a9c7707bc2ac817300260d7c0c68b3e9c6f29c406d802f1c6e12a471cc18d15e138de0f78e33004a05e423982eb1c6e06345a74e378912063459a4e3588e605d2719c141031a2a32718c0671bfe2aba717c3811b61389e2ac85570ab6234c12b88949c4b17ec2ec80250ab2156c06280b300e603fc08081569b83170c350863682b701746e0815a9c330de470bcdc51645384e57b81f314f5370e003805d1b861652708c5c5032a1a4c3054201840238826f6caa9045a2bca6b1c35f15f52afe01f8abe8c971ac4325465b8c76196a6a8c55b034e068255fc26301ca18e434985ea951337b402e4a5d8b7e017252dc05d071a358c2de49e580ce04e4555479980ee01d4549814114ed1e5e56f822d15ed1e063fc82888b0b03042c2477981c21dfa3aec53904411c96012805f008e00cc357ce0b0b691a5e03c80b28bfb08b40ca45d38082065222cc139026d00be22c802e8a0b095c14244598272000a133c5670ac6156c03dc1a5036d00be0018141009e07bc2ac850709f6155c2ad850505021d7410d8143028a0864538807b005e116439285d30196031452d8e1714f201fc0e180ff04ce040431c86930bfa05622e9c025156e2b0455681c304ce18e434985c500ba0de46e28aba88b305040168abf1512159c0a1829b028a155c2e98a75156e2b04060857f14be116456245d3828200b455f8a890ace050c14d81450aae032c0628a5b1c2e2a2c2bf8a8f08b3133c26a848907fe10041e1833c80f7000c0a2804f0a0a1d7410d8281028215642ab87990f021e5c4f2807b0ef22a2a03dc0670aae1e6428b855b0eae077400185590a9a174c039800500f601d407f8e070202187c0aa86450bf21afc35786b11c3a13bc34b849908b1174e0338025009e07bc05985d30d8217d40ad49e58ab21e042ab87990ef22b02313c6c90c4d1dd6012806702aa02cc6eb85f88ebb000c0a0804f0a0e13ec6a84585819629d2282c003009e14143ba875d0b0a062414245858ab61d5c2ab87990a9a18fc32186c90c8a189c36d823309ca38642c245058282159c28384fb0ac6141452e80cb018a296c70989e514f529760a085670a0e13ec2b18aaf14ea030452f814313cb2bd410c8a7111d306dc0eb4505831e2b0c0628a8c8007141452e8e270006389454b48a79c3a1b7e0ee8d9c8007141452e8dd3143e000c45380030a0a013c28384fb0aae156c36f8a730426086c14a8a91018a1e643ab879703ba07b430f86450d7e3842001c0030dbf1b7c02782031531000e0018e2f005e2a6c0128a7311d203144f28a90954b19bc31d85ba93cb29cc2ab855b027e29c45528a951bba070c7188a9f07ae253c488825713c938c62ac8d7d15420de402e85bf0d8618140cb40039c62009402781ef0ab2155c09e8a9100ce051c0a58a73154a031401985a70d82174c33080b701660f5c0018005153e35f4550837906aa11243cc4e31806238bc0a58e19154938be54d87758aae156c3ba4e2d855a0bba2dcc60b0d2616e23fcc6b70c811b7e5498187154d141636f804f0aae156c54c82250a0a287c0c4817f152e2a4c6e58203153629cc06087758f321d5c12b875c8a0b02442b284f30a0a1dd439b83c9079a0fe46d547759bd200d236fc6df143e2a64048877501261fe454b818b154d1fe62b38565052a04c401a8dad10251dd636f8a1f0f2236b401a46df809e2a6410d80910aae156c3ba87990eae1b7c3cb87f90d921ad4708c18d1c391fe60ee8025009e07bc2a68627046608dc0bf8261032e2a4c30382030d6229cc2eb8e108eeb03040658a731522080c14a8a9303062a5a39bc7370126025c3fc47378eea026439b48c98ab2155c229459b8c16001c349859a8ea314f40efc5610d6a1b24363404f809e077c31e896504a2159c2ab88d904be1d4414d81d5111d1d4609c81df009e1d4446480b1027629ca715c009002e04dc07f48c98aae232412f89e49c531a842e14abf957e29d40688a1c957f03240638a2095132a2455f80c51471389e6e98a1e9c4b063c55347518aae1d4412f87989c3f01f405e41df83be38945398e1f02922a9270fc5590ab6246c70f8d649c4b077c0a085590ab6246c6b285571222114c70a4e23872a0fc42188da28b47168c33a41df8ab6226c3ab80b11221013e0ef804f153615642ad891b1aca051470f8b28809f159c2b181431532388454b817d009e2a4c53881b09c43155c2ad828b04fd387e224891083bf077c27985030ac611ac46f4e1d8a2e14f270dc1390535365e1e989d88d0f1b2434341df9c36077c2a682330c5e191436d854d1b2e13cc281856308d615644f8844913bd386e27985030aae158c2358a129c3315642ab87990f021de622487788d6f1ae435b4e179536050453f4e13828629ca338c6c90ce1381e0ee81ec9b770d7c591463d8502) (ReplayFast.packedGroup 6 0x36ec1578b1e81bb38d42c282590e4a29c46ee80250ab2038406e8e5f029e04ec09e8db114fe2b8c59683d7038a273c2548dcc9cbf396c0a585851cb6164c0a3872514e215642ab8e5d098b071453c8aef07ae273c26289d29cbb396c0a381bf0e4a372c5a2825914e23774012805d0b821ac42eb8ab514fa38ec1eb8b189cb738d45a2858504b21c945388ddd004a2b8c59681c500ba16fc36185950c0a396a726c2590e4a29c46ee8194894f2d142c2872504b21564017835f1b760abc54e44a18942129c0f84e3b804a031405a4e3584b21c945388ddd168a00942c28df900ba170c35086911b8a00bc71a8af315d223247238aee9c6b16146e2802f04b21c945388ddd168a00946fc8e4c84c705e40eb81ef0502098a537ca8b14de295c03c810701c9389e2ac85570ab6247c489841107ae2a12017c72514e20964017883d907a2aa270cc4a906a9201e2ac85570afe10444034df9838638ea6ddc5c10d6219541508013004a0c0471a82e4968b16141bf837d11922d322c2c1bf0ab213542c2837706e22b0e1ad8b388b0b06fc2ab84d5099e11cc392825914e2377401285590b0a06345788b4503860c1c02e85c10d6219541ad82e5054e2cfa2c2c1bf0e4a09642c28a9b1b962a622c2c1bf0aae135426784731b762cac5a2813d028e052c1838ac3151a16145a54dbb837e155c267847304b21c945388ddd004a15641868dbb1b62386455b813b14fe01e41eb82e90ca61b0c2f2835b160a2c8c14a84111bf2057a70cc1bf0e4a372c09e8ab49b63389c6d84dbb8aae156422981bf0e4a36ec5948dcb163136ee18681bf0aae13542678473004a36ec0a38e190b0b01e42c24dbb8ab22c941c6866b0d62195417282a1054e36ea70cc14f037e1c9412c814d1603372c53e4a7b9c1619aa2c2c025018a38620dfc72504b200942ab8189152e161457b813d028e052c0df8aaf14f62bfc26787b1018a01e42398b0115f20c341be8e1987ae02d46bb82e88b0b1c940c485590b0a299c58187b115f20ddc1ad8afa8b0b1c94538818915be070c12c8a97045a3774012855900ba16fc36186050b0a2be46be8afb0f622c0c6b1c4a903311ec62ab87b0869f070c116800501d60d3c0cc458584b21c945388ddd03122b7c0e1802500ba170435886550ab22c04186858505ca0a841538d628b0b155c23984750b0907d6009817283e307d40f88d549bc335f459e4dcd9c3201742e086b10caa15645918dcd1afa07bc59083d71bc1396e3928a7115c609646ee80250ab2001c0cb82a1095236ea6f3cde7166e0ddc5a04e599652052453f4e578b7a017272ac283045a20ca729ce45037a2b8a728c31f07192af6034806b155e135455e4e4f845a24520e4ce4f0392072c5674e4f95ba071c5964e4d80ba16fc36186050bf9392e00982f69c93104457d4e478afe10442274e438ab2155c5718ae90afe10444fb4e41964612a40cb4e338ab2156c7198ab69c7b12a448d4e33957608b42548411123538c6034806b14f613545434dc19b820172713c13f02962ada712c6c90d5613ba6d8cb29027a2b02568c5590aae156c713825304b6247a44fc5590aae156c44f895504be23c2477c44911dd298614a8acc94bf075414d4a47845a098a4f2c103020a29a43ba8a528f3315642294775803a0142392c17f031a2b6a2dbc473099d16162678b0284b315642ad8143028a04e40bf8e3304b216144f28acf15b22aac5688ac7034a003c00980ff06be040456a80430e4a0a0c5648e251aa21a8452485b7008d1c9606289e502aa1dd42fd87990d4229842db8af5008e29222c2ce330ab2155c5388e410b6636c42c245b38082010c70783d70e1516167208a711c6604e40a180250b0a2b8c55680670e4a16cc02e472594e2155c2ad81cb15e6133c2448ae707ae2774130890c8b6738cc09c8a71155a03140338259004a15642ad85bd0b821b0435885b10bae02cc03980ff0202011c72145859c6604e40a18141004a15642ad87250b6616140628ab7148e297c0e1807f00ba03fc2de81010d8216c402345b38e4a390412c8e33028600942ac855b0b6603fc007801100e60d7c05985d90d42170c32b805d038607140ba8b23165a11cc24482eb16411c9609c802d00ce37fc71e8aae8b6704e401687251c62050c3928e450202009402e85b31c8539160e181bb15ed1c960808e411c66036c0178143004a155c2ad87251c7a390c02e81c3038a064c59684cf09122c841eb890c9c8709647198139004a16f42e086c10d6217d42eb80b300ea055c523ca4715ea297a71ec0db005e04e4033806b157a371471e8aba8e4b04042d9c05f1c8209647198143004a011c39285b50b660be435886c30bae16fc05b805d07ae070c0e28b21165a122417a4e4194e209647198139028a050c01285590ab62ca45608aef00ce031402081c31c8201742de85c10d821ac42d885d7016601cc03a80ff14de040457a804714ad39060a28e371b8a2cf271bc55706ee0dec5998b4d0f631224267425984b205140c68b4a84b338cc0bf8139028600942ac855b1c6e27945678aab018a1ec45688ac7034a003c00980ff06be040456a804304b21b0c2d98047149235440c48ac884b316fc2fb805d04b20552568c17f0f6238cc09c8aab018a050c56789e501b600bc0128041038601742de85c10d82))) (q (ReplayFast.packedGroup 6 0x12860df813d01ba01ac0cc840f045a2c942e38b20881f1c9406e806900d606641a481f5037e04fc09e813b14e215642ab8ae315ce29e45778af315d615fc4e983d315da0cb44ba82ef055a2b9418c8af086931ec457c84d5166107d606e806b033237140df813f027a04ec034872514e2155c2ad80e301be128411681f5098a0d2459e857f081e2cec1e98912881f066406e806b1b8a0d2459c85c7165d0d260cc81bf027e1c9406e806900d607d42628a7101be04f4071822d027612842ad841109522ccc1a48b4701921d5a1a4c0dd00d604fc2e38b4283eb1ec42078b30833306fc09f813d02761c9453885590ab607d40cc83490b2e08b448d890b0b3612a46e285d88b372d341eb8a8e8b2f15645948a7f165a0f5c6e28597139d0d262ac855715c629e45778af307ae15fc4e9419983ea06fc09f813b027a1c9453883490b3608b46e281990bb32d0459e857f1c4d06663928a7101ba06fc09f8349027a166c116813b094201e40fa805b04b237741538411169a12a40cc459b9652104470b44a19b8a2cd21a4caef0822371457441f5837e04fc09d813d01ba01ac034872514e215642ad8e3103ea0d242cd84d50f2e128457f459b8ab2156c5928b43045a12861eb890a8693037403481bf027e0d24207c4d515fe37147244349837e037409f806b0ab22d0c2088ac283eb2b7c26a8aea837f037403480670e4a2abc0df8dcb156906fe06e80671b8a2aec3928a71155a06fc56284a90ab2156c55b81f5045a246c1a4890283eb03740338dc515761c945388aad037e2b14254805b04b2377455b8e33045a2b040a48a7500f20666012859b033106fe06e80671579037639282590ab203740df8a9f1afa1ec401741bf81ba06fc12c872514e2377401281f5081e04ec09e813f1552176402e85bf0b861b0c35085e50c0a198c34885d70f6215642eb8d7d13ca129c250807901d608b472044a7951e129c59649e595c6383c5778e4715e5175e5418ae71642129e03c822d01d5128653f8a85069e3862207c8c90e4a29c4250840f01ba2aa42c981c5037e372c57044a1881e1c940df80dd0bb207d412c8a711bba009402e84a11b96051c2c985d7094e2ad42ac8d7d04b21c945388ddd004a01742df86c30cc616f436085a703ea29f406289e51c322c324f2c02505420bbc17c80328baf037458444a78e4a29c457044a18b861a8434885bf0d86198c30285e51bba156425380e901ce0014250822d16422cb46be8e19164512862e186a10d2212822e3c32d071d129e08084a10bfa279455b44a195c62bbc579857f089d103e39281bf01ba176412c8a711bba00942538b010cde051c31d8aa90b8e01720fac0dd037e09643928a711bba00942ac85d7027604f409f80e31552037c2ec822d00ba16fc2e186c30d4217943028637157207d46be84c5166a103c03c80e4881f08b42a68435168a2cf4207857f1aca12841344b45845a358a59aca8b08222a12262cb4d082213120faca7101be08b42ac8b37166610442bf8b2f04d20d7c0f781f495731c9406e85d7027e15643d88b33082238e2554caa90386071459087b116592aa65388ae315ce1ec46fc45998d62166234bcdf91b91175e46480dd037e09643928a711bba00942ab855b01be1764554814d1602164c0e2805d0b7a170436086b10bea175c59a8ab915161a5c5604ab9966a1c9453880dd01be0964554814d1602164c0e281bf0bb237742ac8411157235f455d8b4515092ae606e82590e4a29c46ee8ab915062d160628dd8966b038412c872514e237740df80dd0bb2009406f8aa9029a2c042c981c500ba16fc36186051c992c060df872504b205346e580dd0f622c22554c725037e03742ec8a7101be09646ee8025028e038c11681c31503384402e45d98ab216147178b331c6e37822c2c7b109aa2ccc1b98b30898b15646d744a781ba06fc39287b109aa2cd47288b3081c715645908b291afa104459140df9c1e104457740dd84b21c945388ddd004a16145a280dd15522a5425381c500b9037671a85850e4a29c42ac855b01c6037406f891b098a052c5718b2d1b9a165e2548b22898b156407180dd0ab6037c48d8557123e165c2c282df04b2140c27d814d0b261304246891881bf23240718597168a161412c872514e23774012814d0b26037c02e81c50bb201e453c40df81be038c54040df81c6165c5a2858501be396c0a585d91cb9038e2cb8e350b0a1c945388559029e04f46d88ae3165a373453f83d7164612a420889ce81bb03742cb8e35168a161412c872514e2377401280e31602017472f85590aae053426285929603165c71a81bf04b21c945388ddd0b7e1b0c2f280e700f22c0453f40e381ba165c71a8b450b0a09643928a711bba00940718dbb00ba176472fc14b1b932b8c0e28b2c8bb31c945388259004a15640a68593038a2ab453c8aef07ae104471d8ae90bb20d7c35082a1055e195c171830115c936ee2ac855708a62a062e086b10bae16f436085f50b2e06fc3928259004a155c2ad814d1b962ad45408697818a05546e486969503165c5a287250ab22a2c2088a8506be36ec1578a808b2f38d45a2858504b21c945388ddd004a02b40a38e5915c62cb40e2805d0b7e1b0c3318dcd0b2e2c8a6e6c2590e4a29c46ee8b45004a38d42c28b2d15c6071402e855906be) (q (ReplayFast.packedGroup 6 0x1f422e2c5590ab6226c44a84a90989166e5798a4b155a201c5774597805e159c2b28a3f0f4628ec5108b2d144a35440998807143115ee0a480df01ba15ec01785590aae28fc3d18a3b0afe27ba2bdc50309f600d4006848f05ed037e06f840f95aa060459f40df805e159c2b2850709f6156c207821901be35440d081a503aa002c44f857b027e04cc2cb859b006a288a2cbc89f0b2e03843da457b88222b640c08b4a81bf141c27d840f0432135401f802f168e037c09f857b0b3208b42e28a7714462b5c555802700f2005c1b7806f00ba16fc36185e5165e03922e2c02f0b2e07cc6dc8a1c8b3300bc6dc8a248af7159c2b2855b026615ec11685970b3207cc56b8aab0b8a29222ccc55b14ea2a1c2e28a428af72bac5568ac7149629e41b1810503e61eda06fc50709f6103c10c84d501ba0b7c0a6857b0b32227c06f8a83045a165a2ccc15d03aa01522bdc8ff0af608b42cb8a8303e629822bdc55915d62b1c52580df06c607cc458440f89aa156c09d8149081e35440d2800b006a00fc0178a23143228ec51a8a211bb200a40e3837906c637ba207c14901ba0b7c2bd840f0bb208b42cc80171bf2052470745d98ab2155c2ad80df119a27bc12f8914881f052426a856502760b7c2b38133081e08b46fc855b14ae2b045a185c5820a0d8c3e34599805e15642ad87a31229165e2ac855b167115ee5a3814909aa155c267847301ba0b7c0f785971b7215ec2078dfb15b1165e01787a3157228922bdc029007e103c116816f092f17fc35886070329103e2ac8aeb1496037c4e740dd807e373c06e8de70392103c5918acf09962c84153847b0af629fc03c84970952274c00385950d8616fc329805d05d601846d8449789f62b3c06e84cb164211ec0178a2d0a06125c2b385650ab627d4497841101c22ca440b813f1ba604c22bdcacf01ba132c590847b09f6140c24b85670aca1564056813b1cb22adc20889f509522b8c4e98d51020a04cc402440f89f6037428184970a0e155c2ad857b15aa2d046fb891301ba2d046fb84fb0a06125c2b385650ab2155c09d8149167a15fc20789f7045a038457488191aa204ca2bdc0dd09f6140c24b8dcf007e159c2b28507132a08642e2813f15c215ec0c88d510266165c2cd8ad314ee2aac55e82a700f2041403080070b32011a2cdc1f303022a322cbc59b0bb2165c56945d99c02166e2ac855b1132233c07087be8af713ec28184970ab615ec2cd8ad3158e2b6c11684a90bb12b8627d8503092e159c2b285590ab62b745478b3703e62d3c23c8899119e37b40708d5102661efa2e2c0dd0ab61712489c219150a07cc44c88e5045a095c5748ae11149166e0f9859b045a29e22bdc55b0af608b44894975805e289411689749673226c708889494c3298444f499581ba156c0a485c5932a171459c8dcd15dd2ce654481a48f2f0e5c6ab422b84561e5a3dac5570ab61f143d982570f69265627d8503092e00bc2ac8557144628fc51887a3167228ea2ccc5990b6923fe2ac85570ab62cd45438a4306c623fc4ca825f11612a26005803492332a2402540e385be038c48c4b1d95062c9c44f8b2d052a2c72541c411166a07cc56c459b8ab607cc5418a8f081a166a4bac02f0ab6288c50e8975147d358e00b803891c715642ab8aef01be15f62bf88d28af72bcc2ac850309f615342ab855b15ce125c6b18899119e239447184078456104c205857b094a127c6aa42298afa08a42034e118696224a59dc50709f6086401785590ab6288c50e8a2d0f462cea48cc55913d520f60828a588b8b08b42ab855b107a12a4499857f0b8920f627d8503092e2cdc5a684111231000e41e8002957315642ad8e4e923315642ad822d165a2ae448c4e0f805e00d451d4dfb845a37e62088af89bc32c940378ab69bb300bc510806f14693736579850309f62b9c24b8d631c852d1e5a381c303822b3a5a3cb4715c5372e2088b189b930c141c645cf8d42173a6ddc3770f622c826b2c28302a910366b28a8e880f10342038d549b5f39147298ade9acb12a453c4d6395e611ec5634b47838e2b1a5a2c6510b4d27d656784cb0ab2140c27d8497164211ec4fa4ad1850623c244fcad1113d299e5338b02967708b40f98894967315fc23d89f6965f04040284b2d8ab2155c2ad822d0afe247a593c5590ab62ccc5778b4d1afa08b471e8b3c96030a9c70c4af98ab2156c48a4aed8ab229e41eb89ca84c315642ab855b122a27bc4f5819304c22b8a570c1d50341201e082880695871b0c3314abd958e35445244ab995ba11e45a74aa986e20e324f2c6670719274e5298d5115c5273e1b1898c92eb07cc489c4a91135037628184fb0aae0372481c313070d1e5e2bd8d548e4b06f40e38ac88bb311d449745c595b22d3428184fb0ab62ccc24b859b88f624ba2cbc47515b5132e2c98b2c894301742e286930d46132a207cb410a0613ec2ab855b092e37dc49843498aae156c49442598ac613620fac56309bd06fe2ad81a5002606662ac835e81bb124c267402f84b20374034806b03322a5c5518dc509aa00ba0ccc0dd00d601a439285590ab606fc09e813f033237140fa8349081e12845948b3d169a08b471e44a183ea156c2ac8915081e1c9406e806900d606641a481f51b8a06fc09e813b0ab208b453f8b2d164612a42508dfb164d) (ReplayFast.packedGroup 6 0x19540fa84cf08e62cac17282ff1aba2c7a130c56701be0a6c06e8a7104c22bec55d8ae9050608b4464834c84c3037406f8567053609844648567053629c4203426194e200bc2ac855b144a289c2bd8a2081bf155c3cc80de84b30ddc1b78b308457156c3784159805e28946ec8a35146228f40e1836f00560a9c071c3051bc5037e06e8a711bba00bc2ac8159145a2c8c5718ab716520de4208822b09961a5c254871301c62c8458086630d8616fc02e806101bd08ae5948379005e28b453884d50f622c946f08b2104c200ac153805d0b7e1b0c331835106c22c7c0f8c01b0069056606e8a7102b22ba41168b3d0ab2156c1a48915089224320acc0dd02b2165c53885670aca140c27d8db90266131416f848d03932a240ba415981ba29c46ee84d50f620724115825902b207c4588826300de2ad2131c05d0b7e1b0c30285bd0d82199c2fe8ae71b922bc20f8ca7104b207240f8805d0b7e1b0c2f2860514e2098c2fe8aee84c729c4208889f0406175c57c822d15d9056653884d504b208ac3d881c903e2056212cc1c315de1044130422b86ee16120f8ca7103e22d0c6fd8aea83e329c40378aad1bf62b020e4c55b00562b9c11686ee82b313545388ddd09e6156428185630ab60754235815916862bac208822d122d056628184f30ac611ac02e85c30d4218dc2e086b10caa16fc36186050bca05645388aef169608b41a7826308e61224599830505c90566208855913cd03760ac8a9301ba2a5c0c28aa682b3056406e8acf15ee0614595415982b204fc22580dd005e07245198b41167a15fc11581f0839307240ac802f04b2102c51d822b8ab608ac01a4259889605640e484130a0e13ec24b8aef045a12a434882590c79125e0ac81c90817141c27d840a889f00bc51287a3165a28ea209c50709f62d34205c411113e096609d8218839303740e4849683e3159c2ab85630ab62ba40d8822d1075072606e802f039207c45118db90b3107c60be802f0ab6289c0f8822b8016005c13381a283e300bc01a8a26839303742b381590896141c27d85630276057410c81c90afa06c46f5415988960374392803f0ace141c27d8557053607c456a8afb16822aec014828300da056459e814904322a144b281f31156130c2ce41f18ace037414d844b04b211140a481f1155605f455741f18a0e13ec10c889f0816104c2a6844f050625942ec84a5093e05f453b81f1045517660be8adc889f141c27d8219113e104c2ad8ac91606384c115863d1aae224c2ab8257117108ae44f840b082615342ab855b0456259212cc56701ba0a6c22582590bb22b245578a6716062bfc014844e8d2315642ad88f111ee10442548b4c82b32aec5a0803f0ab2155c2ad8e2f0afe01744aa88fb0b7a038436085f502b108ae252849f112208ac45545d98ace037414d844b0b3236e401785590aae28fc51087a314760a0c2bf89548b33159c2b1855b03720682227c725007e15642ab84110afe25543c18153089e01747148690889703742b1844b0ab60694005850309f6155c26785990dc61716017817d14451666009802f0a0613ec2b18a2709be356c249444b81ba112c24bcad515f6061459f444b8aae133c06e850309f6158c24b813b027e072422587b31675072606e8599039217122ccc5670ac606d428384fb043215645638aef14f210440f9882a892f155c26780dd0ace141c28184fb0ac60a6c12c81490432125c2cc822d0bb21ece00b86e389be37c424945d9805e156c5118a271442287414181f31121125e2b380dd0536155c2678259029211cc392803f0aca158c2ad81b50266112c11685d9092e395455544978052125c0b7818503e62a322ecc50709f608642ad8ac9155e384c2ec8a4c88972b7c563818515e106565748afb0ace15642ab85630ab606d452a8063106e065441d86050d8616fc02e844b027e2cf21a6c5590ab623c42ab88fb11de2cf20e4c22d01ba1c9401f85670ab2158c2ad81b50392018c41b86e310720d3454045c5845a156409f85670ac6156c57f84110b3706c441b457b845a0a0c47b88f1069623b2207c5c300b909662b380dd05360964203cdb90ace15942b1855b036a04cc203822d081e15ec2088e55158115ee2ac855b106d103e2ac855b155e293457f810508221f2a203c55915be292c5568aef020a0a0c20887d684b300bc2ac855b144a289c51087a3045a2b420e4c5670ac606d42ac855b14ae104441b40dd81ba2a9c0c08a9281bb03745958181159d037e6dc8a5281bb103c06f81c901ba159c2b285070a0613ec2ad857b0432166c09f84071aa20694099801304b2171401f802f0ab2288c50e8a3f1442286401481f306f6041403087c11bde0d2c3dd425981be0962203c59b027e141c27d857b0432037c06e897504b20cbc6b1850709f608644ba85670aca156c0998407045a1ecc25487d11ba629023d9c55b15ba2b1452c8a8f03e6176608287b2880f15642a685570ab62bcc5638a4b14f22ab40f981050f761ecc3e084070f89166e28384fb0af6086406f80dd05be140c2ad814d0b36069400982590afa17162478d5e8afb00bc2ac85571446287451f87a3147607cc2be459b8b3608b458e85c48b372bcc5638a7903e6238a262c5590ab6166c11684c5164e2cb43e5883d158913162ad8411098a2b0452b84a9020a)))) (q (q (ReplayFast.packedGroup 6 0x65a073c03f01cd03ae01f80ea85cf00ac17342e580560b92023c03d008d0ba6021835285c700ac171416f80560ba2074c03f01d100a6014816e8173009c05c40b5804e02d205bc027016d0d460218350809300f402445818a9e1602118c5550461106e2a9841a882f154c20b42378aaa08da11ac555046908ce2aa82328b07153c2c145d78d7219f22e6c6b90cb913be36484ee8b871ac42e645c18d82395a2dfc6c10cc116f632286428b6f191431745ab8c8a187a2cec6450be5166e32285e08b331a5434645978d2a19fa2cac6950ce9164634a865e8b1f1a542f8458d8d4e1a7a2c5c6a70d31130e36a84c28b1318ec35245858c7619ba2bec63b0c9d15ee34986a28ac31a84341454d8d4217ea003c6c3000d151e36186488a8b1b442b044f38d9e1582277c6c70ac1132e366856089931b2c2b044c58d5a13ba261c6a909dd001e2ca80068167009c05944ab8a5a3692253c5571b4d11ae289846a893f155c2c844978aae163a238c5570b1508f62ad823c88df155c2c4446d8aae16321e4c5150791109e2ac842688531564214442b8ab210aa212c5590849113e28984708897144c236442d8a2611ba1e7c515079d0f2e28a83ca878f14541e343cd8a2a0f32209c5110a8d090e2ad8242847f156c11f423b8ab608ea206c5590859013e1a2804e881700bc70444078a5a36321b5c2b505dd0da600d8d6a86ab00bc51d434f805e28e21a6c02f14690d260178a32855700bc51842a9805e28ba142c02f144d098e0178a2484c300bc50e4259805e28f2117c0d102ad08a601f807702060392097c24b036104b60978573025908062d586b10bf2055a0adc449088e370413440df8ae60a5a027c0030286000c0278e211532013c00180df0aae156c13f81d50ab221c206fc003029638846e5404f8006141c27d804f00bb051c10a404f83de000c09e80430296013c06f815b1b72000c145805d03ad056e0178a23005e060451e40df9aa209640058035005e287c51087a3143201e40828061008e039c2d880dd8d82178a02ec5670ac606da027c0030ab6155c145814b027a080402e81cd008609442ac854d14ee29cc53a8a8b166a0de406e8a79009e07044a9819713f6246c303860b045e0a1435886930c7e17fc33286c902de0d54355851f05520aac27740dd80060804145814b14e62cd409e8a75039a09442b385650ab215346a88133148604143eb87eb06d60da46ac404f8086155c53c840d038213542678a8708e601bc300816e8007000c09c8003009e0374115404f800604e4001802f01be000c0178263009e09845388daf0ace0a6c00180dd008605040178a271bfe28745108027050608a450d80bf028a28ec1bc815a845300bc51285670ab215342ab85630ab62bd40da8e05107e05144228833094612ac1148a3a84c7037451942618006050428384fb0432159c027829b0439065603a80bf0165013e00181390006065400180dd009d056600882dc809f013c5388003005e28cc51280430386056451f837b0952051451d857f09921a9431d860d032d05660218a710aae1ec426a85b702b109662ad81a4809f000c09c804e845700bc515404f8006013c0cac02f01bf0374516404f8006050428384fb0432013c06ec0350032159c2b285590ab638aa02ec027005229da027c0db009e050401785590aae288c5198a21143a00a40e3804303e6017451f837b095228946a88a1900c224641a5814511a615fc51d405d808600a401784d5146a37641b7805d0b821ac42ff816f0aae16da001c0dd14e2037c55080030f622a7c0158377032a2a5c54d802f143e29c454a81c31bba00d400b801b148a2a7403183671231065606f8aa101ba29c400187b1153e0ddc54d8a95038600bc50f8ddd09aa2a8c5538305032a0d245484195805601bc52d40df832a037406f822b005e28b45388b230ace158c01a81b10032005c6f4801b14d2294c1308b1e845700bc1a48a2c832b037c1a68195006a37a40af419581be0d34131822d01ba29c412c8daf1bba159c2b1855b05020a5c01d80350362002c00c80171bd2065409d834f03de291c31c86930bd608ac5358a55020e1e72115c13f04550d3e279850309f608840bb854506621232115c22d14de104459684a6832b0d3406e80df04b2159c14b80351b5a005c00c800b00760be4538828104c608b46d78ddd0f6205d40b9822b08e607bc101813f148e18d431c86370d621a4c35086550bd618245378195069e0de420882e50bad0d36131822d04b2037c06e8a710ace15642b1855b0b3600bc6b4426381ba29c412c802f144a2ba42b38563006a06c400c80171bd2006c5318a4b15ca098608383670f3d096606f80dd14e2159c2b1825904c2098c6dc81b684c7141c27d81d7006a0a54131426194e200bc51f813f089d096606f80dd005e09641a48a3284b3037406f826104b20d266dc8a710ace158c1a4829511d10d2628384fb006a098e00581730276084a12cc7b109aa09640178a31054e1ec40178a3109aa28d451e83050056070c5388ddd0aae17f430386b10caa16dc172426189aa0374538802f144a2bac1308019002e37a46d68a6314960d8c08387ee84c300bc53880351449037e06e8a711bba037c1308b231bfa2bdc55b806d005e28b45388daf0aae1ec46dd8b2100560a9c02e85c10d62) (q (ReplayFast.packedGroup 6 0x70c2f545e380de178a54ec43d15552a560b18a9c86a30dbc1a84195804e0652259c245096506fe01f8043154201040df8a94957b15642ad80ff00220d7c0a180028c130074304405789762aec1ad8359155e003402b4abb956a014a55cc35b06b20e7455bc2af07991a9e1ad835900260aec35381a2956b002c0cf46e7897612e43734aaf8ae215bc07a84270a1a183a556c01306b117be2f781ec955703d45494aa783c20842415c09710552a8e27f8d8c953f09cc47d4a9d83f605da54dc535042a2a5e28584929507143410a42e785460b9a3f5ca830fd6320a529c30714cd291e29a845b091918c652386308bb3291c5e485d91799291e5298a4695270e742134a9188c600521a8c2a506c20d42547c161033d28ae0bf8a2a951b12ec0eb4a8b87ca0fac4de4a8983b63552543c431072a0eba542c5811a9a14fa53aca7514b92a0e084810317f92a066918d150952339253fc3d7016929de537835694cf299c18983191a7929ce0848a7294eb01040034a7380c20122537c6d105b129ae2e185e68c3f018430f4a698a120f3224ac53b092a0c8a521c3051485299e695831f1a59298e25c88c8871716141c54a618226014252dcd9d0a7929661838d1694af0c746844a5386160c341838d42949b1b4c70e43499b3620da027c04f069120f641e8e06949713940f64a498d6a185c41b4a47948e0c7418f8d3e948f34e41908d3c948b10841ab4a4385fe2ed250dc45b08d5164650d8b9a892b164435e4491892a13f4248461f8212187a520ca4118fe041c6014a418212040c5fc4a3f8a261c4a51ec2571b3d28ee15383508dbf1b7c2a04a3994722d745a8810516b528e651c8b55020e2dfa51cc10902062d4a30fc0490c3e026a30cc6191c0d28d6018849b05c22f0a519c24b03aa0a7a518c4bd1af528be25e8574945b14bc6c646638546198a515c1891975289e0be817f174128962a382c494472eac0638b74944302fc5ba4a1f943e03140658c20943f30d40608c60943b2de405f8b668db716f436d4a1b82fa2e8a50cc61703d927de06280cb184527d664c8b8f030e32d24e9c26f139f091414d4995887e15d24bacc4d16c2061c61f49658d26381a4aac4bd089d254e01a800b02e524662d683070065245e0d2819f03c2244e123823c92070a8c17e82e291ff11041e348fb8a6611c2332c16502e50ba617484c70af61992306c2bd0a1d07062108d7c805307040144589832e18342c484c691ef0af41ac479d8b1a1a2a3b8c2450f3917b62f68733012e1fd22f6c09301321dc2086c5ed021923c62958d8c91df156c12285748a631334298846e91db0bdc19f48e989c6139440c48e38a6609cc23648d38a2e14ea467c5710ade36ca464c45b085922e616682d50029056600481589163007c02b48ab972a330c1808cc4894f14c4253489f8a56104a44dc52d0825224e2628595075d22460538134908b30d4615810517b520fe0f6883d8b561afc29f483b83b6024c0f6483783b607b22cec59d0a8920ce1a5835290570e4c1f283b090330ec440bc1ed0d2716ac33b44ad8d2612b2403c55509dd20160ee86848d5f00cc357804a8b47168c1d847f98daa0eba3f5c1071809167e2cf82e28faf05840ba47cb9c7e36f4059416782ce05a428747c5803a1f060d380528f77147c2c146d38da61aca330c66105c51ede1b180488f6b10441a840e580f203922e5c317075a00cc2e5809a8f6711843d8c5350a1d1e8e1bf847505c919066c486408f3b09ac0f0823a8d07094434140ab8a5e104a052c0ab001202923ccc39d078d16762ce810e8e4b12e426f4713897215d2378c511049e12ec2ba46ef9b1a1b8e27e846a8dab165427946d1887a0e741e4441988921062367c39d07991b3612b82348d970b441e746c983b6096c0fb46c78996163425746c38d5a1b063148d891c0d1ae627681ec8d630f8c6d146ad807e010411b46ab84a208f2354c43f0d4f03d4213446985a211a2352c67307611a8e04f83cc8d43117c22e80148d3f0e742124699848e15d233ec4310cf91a5e3fc82868d2b0f8c34646938b1a132a348c1df0a7508de0ee82368d1b077c29f4683829e0a6233fc6b70a7d19f61ca841a8ceb010c1bd85c08cdf0ab419482ee8ccf007c0284269845a09a2175cdf50ca502e601383d705d635dc05c466386020b94330cb450065197e032836d0095197600f80528cab0ce401d448589a615d223fc47f090a143a327c4410ae90ae615c82b70a1d049e0938050835b06b40294649866200e2322c00f0141190e14885748c7b0c4c1b680330c771abc024438d863a00cc2d78585071918e608281568c6f0804019463589ae15d2317c2a305c5187e2e185b48be7382c2e18dd70be600ca118c1dd0461182e1b680488c1304ac028460780260b6a302c5110ae918062b884de8bff0eb404d45fd855a0bda0d9c01700a106be0d98571035d17ee2a681568be7026c1f080b48be31514159c5bd050d049609281270ae90ac615982b10a1d085e00e811f00a1083e1078501042d17ae02085fc8bcb01ac48145e386e60e32175c37905d500be01787a28bc3153c6d445d9863a35e2259c55b1afd00ce01280328963154425944af8aa212c2256c551095d10762a884ac8833154c20e44158aa610621a9c5530829039601f80e4809700f402541978082) (ReplayFast.packedGroup 6 0x1df23fcc4f30b322232389c43109e616643fc4695989a1a52252c0f5189a036c1f68b79184610c426484f30ce6166438987f90af22a24252488d872a353c20b8449131115e64cf8c5913dd129643884f30b3213bc36b83950cfa353c20b888d15e215e42524a898a5e36341ef8871072a353c1d880970ecd1fe64d889851a9e0e5c4d54713989a10c4611869589e616644dd89eb141a0e543fc44a5894a2a221f6c3ed087e1c4a1f6c3ed180a2de42188c2b189a2de44d88695139532ee1f88238980b3014611855316f210c443586958a361a5264cc44508d92b6e1f189888ff32b6c20b443188621fe2641c2c118ff12e42274b418972286a4fcc84f096e219a42dc05302690fb65a0885b13f213cc2cc8b79049226741f689ed1416353c06d8b2589722c9262cc3951a9d313e005801305b131362a9855113d51fe64c284331361138e34684e30ff12c96592846a8f63144c22d87b093f715444fd4c2b90ea12dc4294c2390fa12dc42a4c0596f2218a601c985096e26ea45fc51d0a3222fa592c50b08be2c921f6c9ed072a26f21f3c3e707da300a1f3c9ab137a0f9c4b74c0392fa0f844ed4bfd8a2e147428c88e4971f14ac5c7888e97f3079c11e4ba397460fac1f9897097471d8c1f38776973709240768b4c83cf079c0f48014963f2c7c44749f98aa615444fc4b8f828a2d525bfc26f1b152d3e04d8db702ad223e137846c911b15444668b4f11661b146c78d4e90bb223c25b885c90b7223425b885a96f31104389c2490a26156c3894b679a2a340c1b38c1295ef0e442768af696c312e43024b5b89fe0ee46c64af1927a2bc44594b558296362a5a9c091107d2bde57b83cc969f233421988b293f7153c2a989fa969b078413c823c9697078413c823a968f03b411e4b438bae1a22445c88b09c213a441f469989761a6202bc05706b52d064f6843313392cd622489da964b067c3074ac9933e10cc4f74abb932e10cc4f345ef83b6024c2f7810e955f008416d405780ae0e7421e80fb084d29260488836912312e457348878a2e221a445c68d0992139456448878a32282242bc93d08761f623d7c99708762022355c99f08762042353cd9f01b61aaa352c5110ab60784297850e8cb312ec26c457b8af61962318c09707611606260851f0b01165622489d4886310c421b898c85770f8c4ee4239812e2b8202bc35b00ae1a9425c84bb10c9015e35284b9097615bc2b4859504720aec02b8813164a284202bc6a50b2a15bc2b4823910ae015a15dc56f0d4e2aba02bc53109760d1402b885b0f5e222c21b8aaf032218c202bc05713be12e425d85710ade1ea407a813501222bd452442398ab614ac560835911ee0aec21382390a1d215e21c85510d4a165425c84bb096a13246c4809913be2aea2cac6a50b2a12e44ff46b9902e0ed22cac6a5097622444438551097212d43d48857086e13246c484f30b2a026459a86b91109221e1a28886967f07843b8826b0a5e086c5478210910f154425c84bb096a215c4438881086e132a448c56f11222aba23ec457098211f259ec52f07fa36321f6c3e307da25c259dcb3b09e513de2ad84f69493292446a4b3b8b2a20aa59cc81710552cd604c843915ea2b82599c52b08dd2c9604c843916492cb62a285ab157720dc417460d85761832352cae70d49132e265858d15751a9635288789577115c260841c956b075c26d4891965a2ad455d889089ef092407a842709ee15d2598c24503c209ac11e4b2f896e215a448c24901ea2242596c00f033d2b4604c8ae08d4b2b443528b2b96521fcc21d8984965310dc21c87ec8d4b091c56886a506b20034593c051036d2c965718ae191d22b824d0c4b713412c8e25b87ee8d73101c1ef86b88d4b1a94573cae706b12c861578358963f14042594b1d8c3a16ac2ca854509ce0eca4efc2790d6314cc23646a5936e064456883450d621a941ef8407132e27f44ff8631896e18c2352c9ff032220242a88099132e12dc35246b195a21ac458e8af514011ac650889df0d62204a58ec8091402154404c88e90d1a2c4625b89968f67156c0f087b296070ad41ac4b018676006c1a04ad1887e03d456849cd872a0e4c4e64aff87c61ff255bc1510f091a662ad86988cff00540508ab68c5318a428b867e95f7092c302469784b61a5a57cc011001a029a57bc09103d91e063c0853e95eb0f8c4ea4af3812e388a578c52304b6160a576c55510092bae6c8867c95d30d7c573c2bd055e10b20b4c16908d52b960d2801306bd2b8e1f189d895c314fc56fc6b50c2e19c435c4add89da0ec240cc3df10312b1e34983b08d8f153c56346a58d8e132427586a4949713bc26486b51b12292c29e4adb8892276236ac6d5076518c622b86c68bb318c42ec4ad98892275a358c3930d612b5e27885748da71b4c29f447d85c211f256ac457098212c2569c0ad07b51ac604c86b095a3109c27b85590d311ac628d86b0949329246a346978d2e351a567cc4f18b215fc62a4ac99b1207b2563c4ef0d6a3872562c09701321cc2363c5510d8d234e2a784ef0d6a234a560c52b08d92aae03f80a88d731ae41d8459d81321672550c54f0a2e1a320efc1df0a810ba61bd82e8923301ac48c422f80ce08ba134c1c304d1294e1c18a5294870c34521460b80ca182a20cc397083118f6032863c8bd7))) (q (q (ReplayFast.packedGroup 6 0xfc428a89aa9387025c28a85110a26270a5a2cb451c7539b66fa8a72905701ac4154e6b87e21e1a6a8cd510f1939a629a8218963f04fc09c8b1e9ccf1454127864e9ccb34e400a46078016181a6e5c4bd08d532fe0a28dca8b2316440bf8189197d01c6034807083a3159c2b181b103a101c603680711715398e2b785710265398628a8559087a15d2599cb33029636525a7c075169d397e2b78573036939760cc82af000533ce01083c698fb0e5c4194bf799e631f45fb408380fe020c2134d5f88820f32679c10917ed2fce084810317e5258e6798479198123d627f8d5e914b258c47a825f114933b61ea8dfc987730dc676817d199d30de0c58181197130c621c84ee985330a45f04c0198022f5a617c2ef001a00e2616cbe7185e041461d4c29986e04146164c01985204146184bf79802040c5fb4c7d820e31f2511ca2301a203146394c719cba03440628c709cbb2dcc0638ba09cb705e40ba820502c93966202835682ab03140aa4c27818a309a72bc2a706ee0b9272ac041007e2fd2729c57d0b75394625e842c9c9f01bc0ab4e4d8f7a05b4405416182c205ca724c13b0261391e00c80a692bf0ad417b457b92be20440a8878c898f15ec263412f897604ba722c6010535286604b8a1895c3026421c8ae09c870dbc1c448f78a1223dc2154e338ab238ca207c44d081d1b662c586d894bf092c52f4e4197f2021400a4aad8822321a23dc47b08ee343a02bc057155a0692249c0770206019c0738493006538f61e98db292070df44814e3b86ee0a9c1714e39864e38b271bc07701cd38d61d682c4952710f45494e33887e181264cc251193138c625e88c89c5f03d4715c249047938a634c83ec9c4f026441b423383ba08ca0aac06702aa38340194e23860234ca70cc4411b09385e168844a9c2710e41da4e11818202fc5c844c38aaa07742614e0f8c2e15540ee84c309de10bc57b45a38b4614ea704c4bb03aa136a534c4bd14d210b2702c4b91c030b444644dff891205d26fec0bf1b6537ee2ab8a3e966f12f46f5491f8a9e247a499c54f12651e6621e87988b27156459b85931afa000a2f9c0c30be5184e013861290570c4c0194661818a24641838d751c76001433044c9886613223fcc82b03ba1fe26c0c0211b02028a6fccd811a8d16fe2df84a69bef0774049883e8c8319041434df198a62eac0608c729bdf007c010812c9b6336c422744939b8e16a2243c4870a1d116629a8492826b116409a4ded86ba000a6f5c45f08d5259e0b481a491d723ac4b34de9827a04b26f3c35b0005378e22f8dbc9bc30e3c6eec4cf09b137665e6817f19b928860eb8d86943f287c5c28a2116c537260ee8dc8926715542a88932923f154c2aa891e9b9f05142154dcd922a10cc4804d07832208c2597cb2f137933c66788d030afe341a6e5c14b0479372612b823283a30a140e880029b8312644bc4dbd897211aa6d3c4b91b4d30960d281b496f72dec25c8a1b099d2dee25c838f09b12da65bd8c3b16d203146124dbb82da26e26d9c075016931960ea81b896f72e345bd80cb18c92e3605f80c1171936c616c845d08d536be0ea8dad834a06c26d4cc231541065e25481969b4f07546c34da38026050c0ccc19900052cd610a814704211b2659a89ec8a47148c36448eb926a094c475428784ae0a1a079c43f01e5367e67c8d1b0afe347a079c3a501e636761ac842a9b3703bc21348a98a6a35fc287489d913a22a26c8c305063e2e9a6c5cbfd0d1935fe0f18d8a973b35fc5ce4d8b83ca00526c4c4b91b0f0e3c26f46958a2e1a52542cce71a4e08b464948f98a2e2a12454c8f904be22a26bfc18902fa2e526bdcd8d1af3152c297821c9ad70e5c22483d89ad311041d08015013a0f226afc50d042133ae67c8ceb0506327a6aac9ab089226c26a8c77d1a9b11243bb4b9d997205fc5ce4d478042029a44ec25b04ae227269cc0810106143a571cae31972061c5ce4d2d82da281a571c185031e2e5242fcae313751d0642f83e307e21d0242fc85f07d61cfa615c529072e0d2c219844918562d0c1a94d2b86822c0401a4d15844a083a615c4491855316642d8aa0989b14d424749c78a9e15444e34c2b872e361a2d0c5a11a8d3016137829b09a611c25cdc21d08252d5612480ed16a92e3e561866887b70e5c1ed4b47849209ec5a34b25964a26da5bcc785167f0fac4ea4b3994022bd657a89b687db0fb443c4a9188c22a4215dc2bb137d105e22484168d4f0fac3c644178d6a1acc3438d4b0d4e105a369c5170da52b26564868c965f10dc4ce4b25886e265a578caa5070d16fe0a585308b6316fc2d8469387e20f8c3bb43db8a520f6a1d9c69307650fbe1f7861487b702c41ed841695bb0ff44784a89843a227a446c0db026119ce26486850ce62b72441c0c118e1190632081ec87b72d0c1ed460d8c1a0d7a3cec79d0839216e5978882902f0ae417b47f9812e205a389c13307cb007405343e187c225c41f287628d2b14fc6a685828113022405e43ef9b1e105a1f0c3e107de1dda279c5530aa2264a252c85b003e04d21d3c1ff0475003e0078013074d0fb61f68249094a2e3c2794579812e2ce2279c4a507da227c5cd821c894b12941248b24894b0fb45bc80db01ea31342528b3f184610c434a871301b613cc2cc85790ff223340ed8685012e) (ReplayFast.packedGroup 6 0x1fde048888c812b02542d147b58a2628ba3cec49b02da33623cbc24b17b91e5604c8e128f0706e40d7824703490f861f0896f0ede0fa44d542b983d60ae23bdc16504291dce13f8cf88e3f325c63580c51729175e2eb846c8d4b14743a8438986e20e22345c2c51ca60122344cbd3091d1a061c9851b0b4519861b886608cf703342ff44938196124a307c50b03ca078c45c844a8baf04fc14c45cd81fe051421245cb85720bba2cbc7f70132024c3b943f586fa0f44171868107e9131618b822f845e38341724447819a393c6db85fe87b301dc2e5438586f21ed2192c4b714250c8e1258bd4815f27744cf877b015e283c1fc897e815f2834408843d076e10bc2b9856507be145417c87970f0610044f782f9096e27ec1a5839707b2111c504845705c21494057841b01b60384494832311ba02c41ee867b0b2e1a6c25781910c1e076426243238a5e078459886a50af6057c15e8ca905870ae417940af8a4a0b8422b87210e3e12dc344868b0b9a175c2c683dd083a12bc05781c50062126c191832505860e1453a43d9872e31f434485d707b228223c1c3df0f0635443ca839718fa2d0c1ec4797877e15bc4648a028ef7283421e88110f3a267c6a887830f2e1dea3cec99f096e10bc1ef879c970715ec0af8c9e8d931b2450748cf919e2e0c0bf8c94919f06240be8b8086bb12ec46742bd857a0d725fbcb310ee209ac04287d704312fb625d81d509bd2fae1278130951f05045478e6897d312ec26f4be38022003405047f1812e024c3f84a8b95162f8c1f889aa97cf39ac4dc4be58ae20a5a5f1ca8b13b51a4e349878a97c3019c3e54b759be22f8461080cf16e92f8606480c316c51a4e349876e97bf13fc286821297bb075414b4a238a5e25960a0821291d7288c47543b592ca0ed220bc397082d170e2e1809a8d5309243544bdb88820f241998d5e97b3014c09646a9997e1aa25ebc1db14321ad46a44bd589763982327c2490ab614543274bd38a1613f41084bd1814a287a5c2c24d0535192600c864896a3050c6f44b1b801a0d62523c2f906d516262548588945305840db416582ca05d24a9c333071d24b6210835e890f022c046848681d703ac24fc40506bd122e0d28913033d121e241848b0a1d0b9e24084868487244c547824285cb019c0688032832f07140cb420586620daa101c2fb0c5d001e003892c82cf059c0d24007800e2f441028b51006a002c1018172800f0b9c00382e482df176c32d816e85cf05cc005803505c9001e0e48171015a001a172cbeb031a2d42102c18d17d507fe196836a800f05d401a8bd1001a006c53181ff17be2fac5f28311000e00ec102833117c20dc415182e50ca6151c1638359145108165ea8be7018e1e120ffc01b17be11cc0038bd517d607bc32a8be7062a031c01d832f17c20f547448d7705cd001e5ed813b17a22c6c5f0892d03fe2f745f580350016062c0038bd917ca254c26a8655027e05d41028bed17ce2fa424f8a4707aa15fc4f14b1b925a2fac5ed803b0662062c5ec8953052a08146c68224961f0cbc1c7492d925a2f5a583c28f126304ec10741ff97b607fc4a9492d83022faa48dc331185d23ce02081c31bc90e0e15a8d5a85cb0b94239847903922f5a003c18d16a20e0c5f3836917be04fc5f482a311e60dc4015813902762f4c5e8803f00f20f5c17180070ca50e0e16f838307be07c419d803a91e70c1c18182fb16a22f9c1b48bde8407080c5ed4589838a1622472c32b1b551b063608232914b154448d484597ee2112129c8a51262094c47248a391c22584129892c912f225c451825f11e5225e12d8257112d2266452825b04ae2262558c0cd018e3082475cc9f170a0324630489d913a23aa532c0c9019e034460f4119823215d2120c247048125264a480990fc11cfe39f8093012e1e8239fc73f01321c9a527c43f1b35246e2a98555123528a65148c5d06ce2f92514c36d06c22f8a4e1c06506c60dbc2b5caf1008d13c60ea8b1b145214440ea84f1043e254c7418181159513c628881d5044a15ac558813b0ad62ac427884f9027a084a3d1c2a30f4512266ff84891c9515ae58d81d5145207546e9856b0a22089453289c3162515ae0a7856b0ada3a2c32a8db906d229945838a4f161e04dc084836d0fd93a2e28882249d130f5405b4e8780ea184a742cb130a2214541ff4b1b8a220754112818d16352c1e2888b068d5f017c3574b07844a2c1a054c0210151390e1b08e4294cb14441128a64871b01ac1c649c3938639be28985111cde0f8c5004a298a2208945144e838a22087c58d4e81800a0b8a73fce7f199e05fc5d74e7f830206345ca42418482050c11d47f78e6a025c3fb4c3f8caa16425c9c18d03022e024bac97517262db40c18c46972730fc0c28b5e8b2316440c5818d03022e4a73ec30705f62eea616c02100fa029a445c39307c60ec23f5c7eb18591e76049888a86a70d2c25b879d06a530fe0c3818f187d39ee280850b091919060ee864094cf0c345334c29896e2cea5ffc10717fd29065208c28952f140454b4a8d951a136205cc0790171038e015806501c539e6122823e83d7004c00881ea9cef12ec3024e75888209346fd4e738aa212dc21d84ee8f9b10ec3e64e71897a0b5c216474b8e96026439446818ca21a02737c5130a2a26da4e1c7771386)) (q (ReplayFast.packedGroup 6 0x714285820b03f6081c639813f028a323401f80790562345c69581fb193e01bc1038cf9041631cc0f782ed091235fc68f83750396184c47580bf0032314a158c4a70562123425f84d511f233ac4b042b1993e31cc1978327175623ac5f08d00838b14e4014853502963a920cac0290a72052c0a48d1481c7278c4a6869504ae243a014c5311d4e14e4319853f0d7e16f4359867907fe089468d81c51a2e0dcc5898ea108e600a40ca81e118ca082c1038ce318e633e402081c3004e0ac424483411602342c6dc8d7f18220a8407142b199f2346c68b837309ba347c6cf81cd094225840378288832b2c5c5898535032a122419d8b0105620b720cac535162e2c4c254850f072205c468b8d1b05f207bc24682df05da0d94106813d18e6327c2f1866b1bae06546298d391c26351c1a144a9890634aa014c53907fe08940e286331a2e2c4c68d8ea105f214d423981ef19962cd40f08c6519c600a430185850bc6327c09e89308853367c5c143a380f22f821b2c5311d4e14d41098d9f015a0f744f141c58a623a9c29c86330a7e1ad433883ff044a346c75082f90a6a3aa42638e571ba2338c0e284d109aa122468583650416081c6398cf907ae278c4a6825712190d9629c863307fe089458b8b131a36143c1c88d53191a0d941d18359085215cc217843f036231645c14365962e2c4c30684311aa2344c318841105d335544da41c5962a11cc68f848d038a2c0c1938d131a0212a415289c105d210dc1b2868c9caf14d4247845909aa0cbc5ce44c788e6142c23083591a260de47558dd1090612046718d0b1a3e071425484c71cad3aae29a8b349d5314d4754827704853aa60f08b3483eb07d4173856909bd3a9e28b8ea6848707841214ea78a36278a752c22512cb0524109424392ca090a55ac441013e0f3400f81350ae2093c55a4981893a2602751c4f103ad33ce67983c89d4312744bb4e9f90b613ba353c6a713b9304e3c28c1312411a8e220850d1afe0b4c35143ef886a0fba6b4c09f1ad130562a78551142524ae2a8892a8fa71f4c21d89368fcf15bc1e347e5982a1f943f34e9d8442347204ac3f101292d3e05f8b4e9d37036c0708a9312e53a664b9844912e1304e1f88c1284df09bc447813f028a297c5bf4e9793be3a560f08149028a090c10c4e9382820862636c34b18d93a4647181451661386613988e3027e297a690c5151c312a0e51783ec821b043420d408381062a0a60ac435087625a23f2c4330fc925ae3f4843b12d50bae6878c151a42346463b82eb1a093a3e09b801f03593a2e0a28e8a9d1b0a3c6ff4e8b828611b2724c1411c9107ae0f585ca96ab09bc0ae8a5f16a93a261378cdb82ba2e124bdc151051118660a880930c3111be0a5846e8bd714643a845b98aa225ea023c0470b7217aa175c3d705d531360b88c4c8b47138427385a29827025c41e4bcb979605fc66d4c05848a301447746af96ce1abc60949199aea2462568c3f115a13a0e0498a5a98e309cc10c46cf887a1b3a441c8831895233e4678c7101a2031c0be8b7098d305fc6344b9397262e440bf8c9a9cfb0dc41714e67897a399a735c1db0af1388e12781b09a7b12dc3a844c98aa613225e1c3c31a8d294e0c48b98947728ec5e48e231a7928ee5298a3b17852c763eb8aa68dab2c740f684e909da1b52732cd8d17f713f42254aa588820f3a234c4fd09fe0fe4234416f90061ff42248810816f0f540b780b6951700f40218bfa919732846098105191d1a4e28d88ca80970dbc1b18387154a012a319ca8b0d2509a6134822d0c66371c0744e55875a0b22729c5590a1e392e1d283a30029121e176848700292a462848a9082df0dfc0b74e3d81fa0e9404742eb84060bac32f4e37807e17022cac595140508ee122823a9c53052410c4e1380323992706c14702760a640eb4dff827e11b26f8c141025937a65d1897c9817010401e8c0a9b6f12f42278b37117136be280850b091d366e34f8d9786b22f8c55c4d49849e203a66cc18b0a092d660638b5887df03841f78e068fe31fc404c876c8c83024c3204a91811e2a4261ec55503bd30ce61e8b5d031e30ca654cc3d1c22319a570c43901322012320c1510c811f1e57087c68c5318a46e44c7d8fa2026448441c7838e070c65b477b844a1dea451c95b101a05443c4428782060a1a44bc8971145059e28084f902cd319628081678a0e14340b345cd8b9a10aa045c08b01fd232e28e8517119502be22080ae97ef07945fb4a3b860a39f227ac37714750b0e27a82c284070dc41014c5d80be00ca097c1d5025d30860618e3c92070f444814b8f820638da538c4bb171d1a7e21e869e8b270ce401b440b807a3952131c50309f612342b184d9065e123c2ab855906b6000c0a3845306aa0b7c205859314e2098c254832d069e365c1304c1f897636ba2f9c0750be52f76125807a97ab12ec03d459d887216725c6c0c317192e3e1258c6496ff09145bf44f7887e13da5a1c2ad056e0f32569c24517f118e603086389507028405280210f310d461bc836106a22e3c2f247a385fe1e8a2bfc4ff150512862bf84a0858713f4285850305852a7e04f809d152129d621f8e28945f12ec7334a0f9bd605d24b7c4cd153d24a625d8c6491bb0d0c2fe834091930e445698bde911b0b4c1e546db8a42095c28286db1ae5) (ReplayFast.packedGroup 6 0x2ee0118dd30a7202ec1ff81c502b20d0a05dc02917da09c429a80230a2a02ec1268441153e057404f8b8500a604cc077835b00061214247848d189a121a05dc029004602ec1ef81f4817709c45f1819917da374c1a18021017602846bf84a900fa39a20fac023005225bc75384c683b3173403f842a838b351c72383428047008c0148171829a035e122877104d6078425d819b01ad008e0118029038a10c406f885b0a7218cc0b841c58052008c4b780df10b607640ae81c483b300a406f81d9049a10fc077813083b3216c014896f00460716595811881bf09c40ea824b0976037c27c8c650361046629c8633023105c64b7811882d706345d2402382d6008c1c7416b80522fb40b586cf10b600a44b780231302145c2a781c5154a2e8c0b8414d83c209ac0a6416b80460e3c0b541c5804602da0b5c023174600a45f6885b004625bc4c0816b085e2a820b8c68d093a1f920b5c02912de26045f6816b049a197409a416b90b61ebc55040b78a721002011c02912de008c05b86cf08a502de011802912de02dc3688452816f008c014896f08a60efc16582d31afe008c29a805d028a23da011c02904e2008c05b83cb079e14342b7857301be21e20a6cb31151e1dc208ccaa11405037e52f80d7027605c473440b7805202dc13880230da20d6c00182cb05a60c9c06f845902e20dfa06fc0b7004600a428484290792199c2b9892910f1008e01480b704e2145429a832d06720ccc367835b00060464246845909a213540b88d2101be0edc1d085750496008a06fc515079a143c0fd80de823302dc199853107be00a41388509079a15bc2b9842f015e118c285802918b2035e0ea81b114be04e424540bb8a6a0b2c1698d7f06fe05c40b582190342050459840b98176086205bc02917da21e202ec5150ab20e742874029816e052c05b8539005201742668ea7044a14d42298149028a0e7421e8213085607645908ab905621e6205bc5391d4200a402e84cd1d4e12fc1128515016e094405c8119029a05c4103813d028607141d082d316020cf41ef83bb1b7214fc34a812d01ad07160fa82e703ae08ac6dc8266829b046429c80b7044a051c54d41198a6a3a84014853900ba02e405b8251099a3a9c25f822505da12240a382150afe1a8c6bf81c507be14fc34a80d78d7e25842bd82b2817302dc12885391d4200a402e84cd097e089428a853508e607bc26884d5027a051c754814315260d6c1d18a9b02e2120410380b90a1e0e8416980d707be038e34a8a0281af24cc75384bf067e36e46e98783079e216c21786c50d1a352c2c186a681732c3458c8b09153202e453e40b780ba00a428a8535016e05c424080d70ab20e7434f843d0a1e07945278b1b0cfd035e29a8ea1005214e402e8119044a02dc121848902e2133475384bf029a0e7c1d08bdf06ea0b4c58080ad02820cf41ef83bb005a36e429f80e3025a1acc35e86bf0cf2177c2de88c9064a35442bd80d6829b14d475080290a72017408c80b7044a090c2448481099a3a9c25f814d0426141c107851506762c0416588a8829b145410582e70aca39741158dd3079904660148119073a10f45278d9a82333a8402e84d10a6a14e40148225016e090c244848106b6000c106821317be04640a6837505960afa08cc5150116110408c8bda841b0174750835b0006135426880b702e214d429c8029044a090c24484cd1d4e12fc28a820b05ce0e84106820f87be14fc07186bf0b7a0c94501420d85a60cfc6dc878310f102de29c8ea1005201742668ea7097e089428a85350422083c47a8aa703b22a5c63280ad028224cc16f82ed152635fc16980b7038a0f7c29f80e30d6a1acc35f86170cf216f41ee8325015e2bda0e2c2d30c060d0a05bc2d309aa0cb467983cb085e182472f809110b61a1202ec05d029614e4112805d0a6a02dc73d8964816f14e4112836502e23a8401484a71d4e0174131853505da120c1bf8ea505a614340ec8453087a1e6415883cc80bb0e440e28ea1005214e4112853100ba081c10682511d4e14d40f78277027a050c54983a3091a142405b83df06720ccc23084c7812220f4490446187be287c1e68d510da602ba05bca9305f211cc2308dd311d6354463a8d0d1a4602dc68d44618a12223454844298a122a7c5ed43a3865e0cb419388eb1aa231d45d68d03191e0e8c650405d8a6a36bc02e41c5838a0e4654684dc86ff14541d088a885630f7c5a941c58a7208941b281711d4200a429882f90a6a11cc1c88e7b091a084c2848461028204ec05d824306b22a4c48b801505a62ad4263842906720dfc00e8a030a723a9c29f86bf0b7a08940e282b111962d9c3f6437f8a723a9c29f86bf0b7a08941e680af19e207145678325056234345d68ca106fe032c0338662898f02ec00a814115260f7c263860380320f2a1c8c5310a723a84112836502e200a417c853505da0cbc19683270f3235f41218dd106ea0e4421484c70426022c0a644c7828202ec00a86a7098e2b3c3018ce5175a33ec5408c8f019e08b43ab46039aa2024c0b744c7803a2cfc6a886af17590e466b48aa486eb057c09d86a304250d9629a868883eb07d426e432591f20ac6224891519b225420e2c53f0d7e16f44a68cd91219065619289a28047015401140298052111475085350a7207bc0ca863307fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2fb41ef825b015d084615e84bb01c613620b5c2bd0976137c071c2bd0b7e00a4011853901c605ac1278441042215641ad82210006083c13f4211897636820b5c0e3057a12ec0b5824b03aa36b4005805114e105ae07182b300520af425d8e010b7e11cc0118539043e129c13f816b09aa33fc0da816102e63384009835919ea0dec2c441b5830233020b5c02301c60af42df827f005212ec1598e01094e14e410f8163831633a2071c2bd07760af415980230a72087c07184d5093a058c1978e7e81c7091c25d81b480530acc15e80e31b6e0044014816b0a720ffc15f40e3823200a65a08af5057a084c0e68211097e16fc0b58bed0052129c34a84c70b422582014c2bd02d62fb42df85390052084c27880230566084453a835b01da12fc10f824104a2038a120c24f02020be429c823f034e0ffc6898d17138630420b1c16102e6058c1204213857a05ac5f4421182d6196415e416b857a008c29c83dd02d507a60a4814708d905ae15e816b166e008c29c821f168205dc63f8d5d1cfd05ae15e80230a720f7408c81e909aa2bd415e85bf0a72008c10f82b30422129c13f83af067205aa108c49d065a0cbc0c68baa83d30af401484bb049e008c29c821f004606d60d88161186d03e64fd80230d26096c07c4195962227fa07cc1950d1900a615e82b301f2084c0da85bf004614e4014821f07fe08420dac24b09b903e615e82b3004614e41098db7036a00241118035014a03e407b81e904a2051c71e853907fe18cc5c18b751aa21b4a07cc2bd04260acc0da8b4101f1084e10980230a72088c57a83ff014a17b462942138046119415e40f7848e004400480f717f103e6014821300461a4c15982bd0a7e1acc6a58539043e09fc6db801105ee2cdc0bb82531ae6258c222857f1b6e002459b8e4b002203e41ac840c84a7008c24c8252836b36dc0088009166e12ec12581d500a206d40d2826d01ee2b4a26ecdb71bf600441ac84a90885094e44c8252893b39ec248816104810ebe01184a70ee50b3613a815d06ba2e140a282cc857b0acc26e84e305790b362698496857b137416682bd004600a417483ed09321272166c2cd09ba2cac02a802900461374174853f0d6a143c29c8891043e1264283868d075e15445858a5106ce2692254c3a508a203e4206448f98022fcc5ff8c7a859b143c25483ed059a155c268843f085e008c26e82e900521264452848e89530b3428784b90a2612a45bf88ef01f6110a254c4dd00521264595802305d2127624e848f8a0e1a320ecc4a903b10ba628c848e859b0acc174850f059a15ec26e8212859b12e4158ce1705a20ac428482cd0d4115ee26e80290af515fe56c89e88af7137415e8da88a630e54419450f89ba04620ecc1d90fe90ba617484dd0566138e193811886eb154450642e989c613741748b2b10ba008c6c5849906e90ba601184dd17fa2cac550849905d1141e246885889c7137401442e98f56123417489a489bb2d0443c44d18972144c6c244cd916610dc45e44cb84420a5a263c02311c112a621c84370fdd12861c084a0894f008c44b449d8aaa1544497448f8a361474463448d896e22221d7c67109de0ebc2a889c4891710cc4f442e98a7e0ba435a448983aa3a22243c43901321ae2241c275099d118e6fd8b7a8567118c159448188b6372a232c53907b906660cc86d088c72d047504461908e12dc425425b8d2a255c12d88d488b3299c5218bb306222ef2214cd9117520c3468443af89c6139c1d743dd8442083a1ddc20f00461d721d1c51d03b6025c1f8883e872315542a888388417142c71440238046082c29c839104fa082c299814908d90e462df8dbd08be05d428585090a260e421cfc855096e210a1c8c5330aae31c43bd43758a9e154450a43258896113c28487e68563002415842e99ce62152166c09d1abd0afe17b8d2a857b0c9421b84991331084e24c8a088417084c105853900460afc30784b90a26113c23582d1059a142428184fd06ea03cc15e802908a60e443bd822507fe01f40428c53191a346c6898d510822025c174439189720dd4235845f09fa183c0ba82710171084e15f802304260c9e1688c7e8427082c29c83ff064e084a1bfc1d50496051c09d829a842700a429c8212864f008c25c846b09fa0afc22782c106ea378c105802916562fdc3338bdd064d0dd625c844f1bc622e21b2c2f706790cfe0ba8bd2864f221c29f86b50ce224cc34689f90f2a12643d54325893226e2176caff0fe50b9e40581510f0d0b7e405843b13310afe10582b3893a3702106c50b04190ac6227846b04cf0b5c35042638a1611aa121cbab18a6032c64f42159b56113a106c4fd0419084e1128211814a314c24c8596841f28cc09e8796841b283c10a420b9682008a103c4651a7107ee25b834b099507d626a8e1a83b310ec4c34023804604620b8c5551255046624c89fc81df304c4db40df8b2a279a05dc35f00260672014c49917cd008e01481710052008c4b780df10b602ec052824d02ba03bc218811881df2be4052843f01e603bc38940bb81760e3c014827103b21454126844102ba2e1426a82630c69076601480df10b6008c4b7893301222f8c1ac819903b21a9c4ea89e707d611241cb875307de1cc20eccea715922a8441e8dcc817702ec75041c586b206661ce843d03b1) (q (ReplayFast.packedGroup 6 0x2cac1ba80290d49154e04c8a4a876702641d98e2686930c9c1a480b70a7229c409781d51ac60584279c22117390d260148c2309e60f7c1a444f38052150435a87a710aa39cc43e43498f4e20b442a843b0a3a0d2435280910aa61b4443844c98d6e132435a8e7310050f6627983d909dd16e62dc896b03bd180e7498912874f1f5c1d345eb90ba077a111c2230e8d0d4e1a988388bb300d473f45cd8f9a24022d1c187197902e629980b88b2b16540ef45a18d42394a2cac5eb17cd1626299857b9c521ac205cc27d0171159e5158b9702fa2e7a2b2c9a114210ba617487508a7f00a42aa85510b462422291c2e10f390a361468dfe8a1f0b843b2450793ee2872271c0c1000d042e0a8810a89bb054440744a78ebe13743f0449d894e12745b644279c96109a270c559132913760a8895c86eb153c1ba44d98afe2822266c2f10bb106d662f81b51799097e395825f0e71123e2478a38898f32c41838cac894f32a40658c2688ff129c23f8321062a0c6c5da44ad82da1cd2253c47f094e0c5c1878bc8894f2eec18e8d3288ff11fc253831106262f32253cbc50632350a24ece1116f9125625c845f0859123e0bf848e86070c0c24a448b89162e52231cde91746118a24ccccb019231aa23bc49908ee11e46884499998a11d466844959a1629645d5448b998a0c1c66440c599662f340628c7888ff34d4697831f176d08ee145819f047511c65138a53197911be2378183110511be62180c118dd07ce67d8c7503e63332232c0291a39116674c897e8853116451d43f388520fca231c78b07d2276a181c46317520c0c5d344638616295a1f9cbaf1a320c1c68743f19a22334423c8d2487d7156421f87b48777122c4cc41b7836e1f4c1dd843b0faa11f43ee43dd87ba10cc21d880287bb1fb41ecc43513190f3e4b4847d13210eee4a1893b075f24dc23e893e87570eac21d84330f490eae3cf843510a50e8e1ce8153055e10aa143cdc9050e381a1bdcd6317290d4e25b8834851310dc42a4153873a367205bc1530f1202dc1f589d902a7054c3a680b702a60fac4614223896e1cf20a9c22302a6147405b80290a7a1ad430b82890e62389c3b742898aa20a2421786a5096e1d9a111c0b707e2054c28e802904460d4c3f94223816e054c28e8551005214f435a8617167e088c21786a5096e20ec3f6435383b63a0a0a9c029016e054c1a9851d0a7a1ad430b8551106e1d9c25b86a507561dba1a9c02908820a2628e853d0d6a185c1ef883701220f3c5d182d116f1054e01480b702a6147429e86bf0b7a1acc31086b50c2e076c41b80c3019a07e40be828884470fcc1f5897107be292436541538eb202dc1f5894a816f054c05b88d882a702dc0a9873b005202dc0a985410d6a088c3948e730e91088e05b81530aa200a43a7837b099a077c25b874882a700a41a980b702a6088c2a086bf0b7a1af42ef879b02a225ec1acc093075d0d4e0a980b71041088e0a980b706b200a41f68223104e0e8c40f4223805220bc1f685410d661ad41938b411062207c411851908ae00c4707882905820b8424a4153816e0d4c0a980290a72088c0af8ca302a21ef21d7c18901b10d4e05b88a082a7054c05b837b099a0d4c25b8cbb115d0d4e05b815300520dec266835282a702dc46a4119896e22d205bc539044602dc1d7409d813e027435040b782320c9c29c8b41044602dc0a98179199502de08c8327016d0ebe014853902d50dee127821188820c9c231415382fe00ec5d541198a72088c014811902be0af4651411982a604644db4153842200a443c851d0a761ad430b88370752040435986210596280c2918697169e054c3c242118052147429d86b50c2e08441bd875a86a715440ef42119082093c014853904461d6c4a68353088208441d7435386a625321d7c0b118ed0e8e04b86de87430c045d7437b90761f6a1acc4b710490d4e5eb89468597155c51742bf896e1e7a15ec809156e255a159c2771d290a0e033866081e70044079427f807e2a2a00cc5670aca005c00c813484cb1544256425b8436288a129c24b183d090606783d8842710cc1a942119c3e39220f3c94108761f7a0dbc7e30876250a0dac0c118f106ae49981de82d70ffc68e40958052155427084e70aa21f4448480950ead058e406843b133504661d1878481f31354025c46f08e100a61598029064e012c08c40e385060992025c2bd01c62fb401484bb056638042df8515004614e410f804b049e11041088163094e09fc58280f882c700a415e84bb0c9e012a07cc48502c502be2ad8a828097008c15e80e317da16fc057827f005212ec1598e01094e14e410f81b500460af40718bed0b7e02bc13f802909760acc70084a70a72087c07c86010356303c67b806505f205cc0098359009633d207cc023057a038c5f685bf015e09fc01484bb056638042538539043e03e40288a29036903e6005817317aa36e473f40af857a091c2ad80e30052145425d82b3042203e402881b703360e8401a80af06860d0416581e708fd03e601182b3057a091c0b582110ab600a428a8485085e12ec73084bf01c62fb470085bf00120b4c05e80af068600640af85390046087c10980f915621e12109c4531942318461a8c9f01863542057c023057a16fc159824702d6156c0148515090a12ec25f8e0101c6) (ReplayFast.packedGroup 6 0x13620cdc19f048e054c22e845f0a1600a4443853b00aa0b5c00a81e70335054e0cf80030052221c29d86b50d7e16f435d858b0c4e185c02a8327097210b473882cf0416066c0d186c7029a10bc42b85cd02a6084606d8dc88347266c0d18901050e1fb20cdc055059e00a429d86b30cf21aec2c5832709720ba40f08247164e066c00a81b707ba06ac4c48417079d082e0018029110e14ec35d858b00aa0c9c105820d0d8e16e40b182df087611f43fe420d8d7e16f435a86270c2e12dc1068925050e2032106c4b712b5082e25c842d00aa0b3c0cf8e7105d200a4443853b03c2091c593819b002a079e0db814d0377157c25b89eb082e27620dbc43d037506ae0d5896c834712dc1d781a2833f000c01488870a761aec2c58055064e14e40cf8dbd036e308c0a681d388021e620dbc53b0d6619e435d858b0d6a189c16b86a1036e1b1c0a6842f11ee06ec06d8dc90b9906de0db843d11ee06ec06d862906a506de23081d3036e06aa0e9c48d096e21bc6b58874837703f41d141b790a211f442c41ab934a264c6b5898a833f221c1cf86c7036e079a0ccc3d90fd905361ee88d2812b14cc1238279163a2d2a02acb2b03320ba40a680551bc605d40e981bb0052067c0d58094837715542a88908835706ac28d853d0d6a0bb442f8e73130906ae4c184b7135d067e174814d00aa378c0ba81d30052067c04a85550aa231f429f419f9806066659482e9029a01546f1817503a600a40cc83e3037602542aa855112210666174814d00aa378c0ba81d30052067c0cc851b0a761ad4338888b03be15542a88c7c833330f40cc419f85d2053402a8de302ea074c25e8029033e150435a86b30ce206ac28d83931b060b0421684550985074e29981e104f2180a02ac0291656015415d86c7180606ee56d83e3096e276202ac88700522cac0dd8c0300a9071625b89848377221c014853d165601540d586b50ce2320c6c141ab835612dc4c441ab8c1220020d1c94f096e24ea0cfc1990d0231f425b87c6833318243e4414d805214e459583ff0c6605342ca80a50aa21cdc536414d8abe27e40a682390c121cb20a6c4b704721d1a04ac7510a3614643ff85531359018e4438c2306ea1d4202ac69111a615444e386091035000e5a08003064e015403186130912094a031c05500060ba4031809505160a3c25c8c7f1bc6068c32e88b900fa37c2031c09500aa0ba46de8c7f1bc6018c0ba850b09fa197414a8219185a37c204ac0290a720ffc3198de302ea33bc0be8cdc80ab0ba41388003064e015429c863280ab2cac174805508b6286c6e584b5029a0254307405585d2015447185331b7a378c28581751c51015659582e9005236f43068de300c6142c538805504760a5a031cdbd1bc60cfa001cba30005001e0cc86d10f320abc0e2400380060934108800703aa0ba40018b7b000e14cc1398b411bc605d40dd8c7f1b7a0a5432e8df90a1637c410c40039682001c0ea82e90972000c139853311c636f4507820a80ab018c0d540038052001c1748055000614e40b4c4011a39018e42e851703a5000e25c851305160a44730835b13f6000c2ba842f00c6083428b85ea80c712e40f0877102d208ea02ac00703aa31fc29c82e9000e313c0cf81bb080636040318dab02ea2c1c02a8029044506ee13981750375067e6278d8100c6001c29c8dab08060a5414582e900aa00a40ba819f04472cac11187eb02822da444381d311a61e32111c93316560afc2ca41bb97a636f20cfc5890a1636f2031c2e90ee2067c6278494800f2d04003862105d2018c17481bb044609cc471813f053906ee17480070a2614e411185570a66238c14d82931d1610040a48055007611c40dd8e5b02ea0ef424a429b8a6609cc146829a84470ba414b8891000e00a429c822308020662111c88704450a5e122826b1c362cc2111c933075608363a881d3857e0d4c6fb822283771fac5b48726800f001c1748b7b04e6238c09f8b84800f0ba40038063897a092c0dc82530bae13f43338e50800f14e4174800703760fec03141bb848a09ac14b400785d2001c0f0824504d61dc459883a70282086427e844b189e067a0d1c20d08d5018e6f181a300c5001e25c853908060a046f181a3000e22c4227406385020154003c0a500521cfc0038c49189606ec03181d30c2237cc36f85d28baf1dc40cd826b03c205d4301434984e614cc2eb42e9869202dc17482539bc6094a1a4c34905d202dc24486139682184a174c349016e0ba4310c24d04210ba65a0862108620d241f688a50052308c1744621869210fc05b855909a102762208e51013a29a2309c4cf1c1113962a88d3c86932d0405b834914e206cc309434989ca0d243a044e5816e139453881b31682184e6f181d502ee13ce29c84f289cb2d041a484e5117e1e84014884f0a761ad473988668c1b199c63f44e58c1a2d046f18177016e14e427281d514e206cc27946098132184a272c609168200a464184e48c2723a456f853a89cb184c35a853b09ca146424387be8c2719c43ca879a8c1f00a40ef46099682378c0bb80b70c1200a428e81db14b6026415f81d514e206cc2c842bf857e1eb2304c51d016e00a4304860d0a761ad430b86711c4e36f463f84fd0582199c5438a710f4a09d4228846c8c1b02dc1f18c7f0cce29c443546098692))) (q (q (ReplayFast.packedGroup 6 0x40c0a4803b05f20ce41988cc903f601bc1d180a79b72301a02bc02d008f374c5ca402d829e00b406580d10e3e3104665807d06b233340238057017a05047558c870bfa257c17a8cc3198e0cb420883511991015e023802d029e03446658359199a032c620871f00fa019c0538c8700ae02941e18a93198602845f1801d180e041405d4057828e38ac0808c87199a01f4033802d1786330c45580bd03de23d4527805715f20f9460380bb85da0d7c6634057998a04040a38cc1190e07ec6668067004a053c1e0815b180e04cc02b82ed049e03a405d8cc682b704040a38cc100ce0094094815b01d200b45ce81a71c19056e1d48cc5054618bc32985470591029e016814f02821c7a023c02d029e1c7c03380a7180e056c10481e103c6011c66040e9996e071c07440478282321c08281a5008e32da0adc02d029e032c6208e1f0e3d015e6438cc1199a0094176862f198e377c4798057196d029e016814f01a2332c1ac80cb18821c7c03380251c3e0504643803f028e330400e8ccd00fa07bc0f081e31afe028405382a1020206641e1819d196e071c11680e91216104466382b5198a07ec455859e81d308b401f815b045a00fc07482690bd2103a0cec19d034e2e721d1c36d15e2182a141c3d505050e7e2498c868713321c5228cc6870b0414643437d8282321a1bac30d199d0c861908cce86b3052438f4353828231aa0d5c1ab165e001c59241ab83562cac21786f10ab210c21a4cb6d02fe311a118c5550a8a16dc6ac8231039a064416641a1829e068219fcde70ae90c8e266847e85ff1f0c04c88c084a7094c23842ed854a0d9c1c285b100910ba6284850b011d0b7e17c82f4859b12ec71142bf8aae205a14ec00b0c890a4e14e8292857737bc5ec429d853a0c341828b8a853b32ac18f8b8880f317dc6e3807901ce07462028452809f0034009855b007205cc6e2804f034a074214dc6170ce207b4276863080ab07841d38054852f091c59b852f02ea0152149c4c71721097e12f8728851f00ac02183771bc904de09b813300fe391a064c01f00f5031e06380c9172108ee11d82ff06322e220b1c43302c507ae0f582ee85130dbc1b085e4850b0bec1c442739baa19441eb837d1d0229fa129c253031205f42b383d516e109ae09e813f1581096e5b48a6504b62e340668b6e84b729945ac8b5c84a7159c1ea8c6916e5090e4678470837702f40448009002206ea11dcca5061a2e1a11cc1610b2108ce26a8b32836b12b4394418592ea06d411980c3019e2dcc0c28b70846711bc5cc8185174106d60da80c3019e2df2111ccd31762061c694421395460f2a108cc3917160304631420d8fd2054449c420b88c610040af820b04861e2a105c4630802082c5f182f31a15082e231840102be327c25389db09ba143c17341fb998a0df466641e788ae084a0f2c5210b021b6423e41df82a21ff2007c175001e05920ecc24b0691074e5f18b4283870784135825b166106ee16d83ca836f0e4c292889283570a2443141a389f62b5a0d0ce070fee08ca0cfc19f000e1ebc0cd80230342146c3a8855113fd068600389d4833f001c0ca419b81ae02da0ccc43f084d05c621e83a28173079405c416988d236920b1c55103f5043621a810c82a7072c25040f382021fc2041c43d01061b42077cdb91ba604b206bc0d7005203bc079827302a6057452f415381ae00a407780f311c62d5413981ef020214e42ab828103420b340a281491a4218cc1ff8c79150a324c6938ce700f2070c55f40f381ae00a4077853902d2075413a815281df03bc06b8e1901de075453881b3025e058427940ef81ae001c0778e9112de1ebc42d81710ea2146444040ef800e03bc28e882e81df001c29e86b50c2e058c3a240d78052035c0038a0281af05a406b816b01e6001c28b80ee81e7035c0b484bb000e03cc0578517136e279c579878481af05a40038539025e0644107822101ae066419188091c3a1ad431386171242381c11b80930ef106660ec85ed114e1d543e78ad1120d05ae0ea812f14e228bc0578dd11b7217141424169800e21e20b3c43709dd058e3d4883b105d054e12684ca81e703d427b8095088a13e452682511c55027631a8590812b09342704063849e0faa003cb410007001c04a806300060b4404e40038a7218cc00180290a7208940b54063812a0c9c63f82e900c602546f18dbd05aa05d428580b90d41018e04a82d5000e00a46de8de30a1613f4079843100c503ce28980f30b41053616782d71afe03cc350805c812b2e8c29c8003044a00a40b4405583c23a4c11e400780aa053404a8055000600a429c832702c610041ce843d0da2001c3cc8cf3036e028204ac055012a05361938ba2812b00a42a086bd0bbe12d4174814d0a6601540018539064e10040a9899b1846089404a800715d2344c2518ce302ce1f5c59a416382c615040cc86b482c71504264815f0a72058c45181df044a2aca0a9c4b7140a1464451880d12b61e241ac8780829b01541938ba30052053444386ab133e1394506414d8052221c29d86bf0b7a1aec2c586b50c4e185c02a83270006054c0cd814d041a068a0a6c6c7029a10bc42b85cd042223da0cdc15308be13f4285819f05d200a4443853b0d6619e402a83270a72091c0ba819b03a6053430181bb04a206ac2f08a4d0982) (ReplayFast.packedGroup 6 0x332c0a4820080430d14032802100ad019603282b51ab601944728cc3199600746208cc9000a0db40838c87027631ac07481c1199903a61e9831480cb00ec665801d05f201941578cc30332331400e8c4100ae30846bb890280cb33140168cc900ca04ec635813f199a0dc413989e480bf0d14010801d1882332c0168061021200140ab82af0bf2330c6ef8903054500865ca805f1996331c5ca802d0042054c6644049803a310409d8141073e325a010cb95005a0e3c17c80330b4e19445908ccb1986240c5818cc4800b3324032801d188200b40108ccb0092330c18783ad0c1603a42da80050b8501260108ccb19920124663836306de0674072c31b199d012602482ad0042332c664801d005a03946668373071a2e546be801b065629ba072c049148e0ab4072802d18ba35f4496840505da321a024c021199233141b88ccb005a0e340f88b9480430084664806504123314198836b198e0d8c1b78049071616ea104ccc906e20824661836d05f60672104c369004333240168b950c7a330c1048c5d004216bc1b18585198e0c74662806515510c76194836a841333241048b94862b0074620802d1b66175409c8df514e6325a176c01d1882041c03b85a701ba039a120c01d1882321c0838b9500be01dc0168cc30c7a09046648ccb03fe22ac62e85a705b30374073840506b50b2600e8c411bfa17546fa8a7306ce01f20aac1550caa2e520aac2c9198a007462082d90b4e16b4328854d02aa04040848c0705c72c6c0284155805a254c6618ccf0f46334426a8cb90512055216cc067198a00b41ba803285930074620802d190e01dc0818655172a019c16485f90bee382c6e3803301ce396445542c98caa2e54033801d1882321c081802d02ad0abe157801b066a29da100c01d188201dc63582c9172a019c2f982410bce080466142c9803a31ac6208077005a357466185ff0b92375467682a387063312144c06d1ac90a0e1eb835284ab0d8c16c801f180d08b600e8c41005a04fc0a28c97190e040c0ab4217905629ec14441e3862a333a0aac1431981045e6ae8b9481cb23945ca40b582ae0f5401c85f480fb357466140799c7e333a039c42106b5008662e805f0c750076010801d1995011e013802d00ce055471f85a701ba17040a58cc104aa05140728c86804300842c98e7e803b0f7c00e854b0c650086010807d00ad00866e98020807319446ea82e3000a02d2010cc9700e6330c01080390eea078c6034039972a332464b807d199a01cc6618047199600e417c802d020208b46038117190e393c10b8c6b050601e466285bf0bf908b6037802d18ba16a42d68df50a9a1edc31c8388842f01f4090c149199901f600e812118d601f40398d471985048602381211995078e00e802d15560e1439841298bc601bc016866b1c1600ca090c3d3005a1dda082c13f192d01ce16080470072374c1a14047999201cc02381e3005a0484661801d159a040431e8c070252045c095810507fd048601c811f866e39fa051c667180d01ce664803905f2007401681211986008419b8329172a331408f813f0146359c666807318d6246453f411f99922e54035802d0202047c0888c07190e31742d385a901ba37d43db8cc7178601cc100ce5901cd0486023801d014a00b4080811f0241078e00e80a4824318f4603410586ba181201cc039003a0f84665403987fa007601681051992007466581210ec60c3c18e8cc3172a008401c415386e60e32090c01d020a00b409082d10f090486664802d19861e6419d8d7d198e0d843b3401d8786330c0828cc9075200b409082f903c63314151801d1ba62e540a9882a803b0f0c661836d180e085c00e8775192e0404100803517290806037802d040220aa0f1c3f90786330c66781e306c22c0c66341e3805a00a43b541218786330c0828cc9075200b40908cc50c920dac5ca8cc7062620ac1b082a502a504861e18cc30782041466482fb0241054e51285a8824300b4566876108020db4603801d0eea1bc40294105820a04846638cc3005a054c60383670ecd054e08281e30f32054c00e87750596014a090c1211996078e2c981c7972a06346674153805a114c6a88ccc824304141ef879906b5041671c838f066a0f0c08284d517390416667854b092211dc0148a0681830c2c1ea8b4518b900b60168c97020a2e540e380c1180e04145ca805f004a00f40908cc9005a325c09f813d027633346608c6b02a60be41968333198a07ec66183d705460b8c6ef8de5039606f466884d51971056e71c8cc482a70484091c38f199104160908cc90caa0414665802d192e030c0cc40c19b720302090c1211b720484060c02d192e030410b8c40818300b464b8b9501820662090c15b198608b41648b95093219bc603802d192e04fc66682c9045a31ac0ad8cc3172a12640608c41078604f466081e3004e019401e8acb159a333c0a980a50242048c24242c982b607c4661415399a211dc0a9426995820ffa116c02d0276325a104c31f199d078e667815b198607c457141c7827612620cec0650ad5056e0ad82f9062600ec5ca415b980e00b464b815b06da0194578865e833304ec635415b86e6015e09f8ccc805b00b45ca805718d602fc082cdd3188103a61b6868a80af05040168b9500ae31040668ccb01770da46618c871882)) (q (ReplayFast.packedGroup 6 0x14603800119920084663802d054e00ac661811f19960f4473e86570a9a009c727402b8042331c1538001004a33240378379005a0d8410b8387172a19ac02d8ddf1cf900960108cc7005a011c012838f05f20ce41968b95198a019c0198e0b051d0096665802519860084663801d188200040248c8700be010c1bc804701ca2e540a0802a80bf00846638043004a330c0008379008e03945ca801d18820eb4152802d05f20cbc1fa8cc4809301dc08184110cf629ac5c740478002017c0238b950092016c6178cc480b7000400e83d105060f5c0538cca80930cbc19c8cc507a2332a023c05b004a330c0108cc700020de40168047071e0be401985a700920184662404985f20074620832d199630840248c6a80c3198c1398c6b00da32e426a8477199d01260108cc702822ab4024405f80be31ac0368cb909aa33440e5806080db06f4030c1471981017e0108cc7004a330c00e8c41000237f40238b950592301c6b1801d188201d40108cc706f200b417c832f00ca3312023cd750b5a016c0128cc3005a01e2012c0251aba2e54667830d02b500960128117005a019c31b4025803a31040808109014500060108cc700020ddc1b78cc51992009471c8cc2804b33340238021198e00041bb8cc5004a332c00e8c4100be2e5417285a90a8e0eb415282c5068e124c075405f999a011c0108cc700020ddc662836f19920cbc7168cc3029200ae00e8c4119960eb40108cc7005a31ac03a8d630252301a012cccb05f238b40f18cc28003011c000802500be3322012c047199600041908b9500fa011c66581e30003011c6658ccd00022e5403382e50b5a15341164001808e332c6668021198e00746208145190e01dc08180011aba330c152867b1caa15f42e84001803a3104666800119a200940a28c87020601dc0a48c6b008e332c0168cc9088e02d466188e519890096037806d19721354664400180e633040238ccb0042331c02181cb0002330c0158c0700c2001406e8117004a02ca06ec02b180e00140008cc3008e332c71c8cc501370c24667402b808e00ac17c805f024500ae0398cc10396011c6658021198e010c0158b95004a0372015c001198601cc66081cb11ca3314015809b1aba332204dc021198e010c016806f1b7e009e0808666800301cc66081cb008e332c0108cc700860074620802d05820eb40728b95020e009c000802b18d633140948c070242026c1b081b319922a9419786fe8137008466382a5003a310401682c50c9a173c04d810306f904a61b3861e820f00846638043008e332c0398cc1039603945ca801d1882041c0908c0700c20d9c7368a5c82430be46b141078042331c0218047199601cc66081cb01ca2e54083806f1992333c09086470ca21e8c5878cc48243008466382a5003a395462041078042331c02181cb01ca2e54152801d18820eb40168de514ba19d43258df30bea0b141b38c07002e06cc080828919721f040cb8cb681cb009418b80dd80ce02ce6da82e480e7052c666405f81ca332a023cccd00be011c03980b3000a041c24540b382523332039c02d003a31046668073172a019c01985a701ba37540108cc700be33141bb802b008604846358075016617040a2814b190e330412e822880e701cc0238daa800b00746208109000901ce0398129808e0e3a039c021198e017c66282a7008e330c0398669199201bc72141079ac6301a039c021198e048c2a38361058d011e08f82f90042331c02f8cc506ee010c00e8c41198601cc19c8b95199e05140a48c8718d6040c023407380be330c662807301d705146434073999201bc00e8c41005a01cc081806f0bf619b2039c021198e0d84142405f829e0084663802d0cde330c2e38cc900de017c17c8331172a20ac2d785851c85017e17a889b00bd01ae6e7845280bf0bbc15b800d003a171c33783fb1abe01440a28c07108a0012010c01d1882008402f8c9700d6301c084800503fe01ac603805f192e00746208109000a0554010406b80d62e546ed81b300e6017c00e814517d602ee21f835a80d700b40358cc91642330c41585ad0a9a01cc02f8c9700de08b2039c05f192e01ac664806f1642330c0168ccd00e6055c08081b3172a0c4c09440739642330c010802d0bf2382c4158b9500e6081466240738bea01cc0168b21198617e4705882b172a377c666805f192e008400e8203050609cc053c0bb18d501ce5908cc305f20bec1b58cc480d7017c64b802103fe055202fc02100d60e3c17c85c7198a2c84661801d188200b409f8139027633340fd8c8718d60f5c03b805f14fd01ae5908cc3005a33240398b95004a01ac41585a701ba029c0838cc5056a333c09d8c6b027e04e409e8ccd190e1f2c66083731c6e097407541078332029c0168b21198601cc5ca882b0b4e3754074ca7f00ad029e00e8c4100ea0662039c0a7003a00845908c410272321c08380050caa0902032ca7f07ae017e2ed865b0c5d008658d8b2119860074620805f190e01dc0108c07199600b402881010bfe0b642e4405f8042301c02f810105c5017e02f84230042301c0398ccb149e04e40d98667192e2e542628cc280bf01cc6668ccb003a310401683571afa0d7c6618cc505420eb417e83f48043008464b805f199a01940398c8680cb008464b805f199a00746208109000a) (ReplayFast.packedGroup 6 0x934288800d0c0e02040bb809d064500362a48d8d0a5a00340838021088209346c684fb0a2218d2006c02108823634296800d068102066c684fd1b7a25da028c1090a9500860948083020623c40108051064a354404083970efd02063b4877f1aae1e42028c0210426374c010832500a2152470f813d0486075443c40518a960a745f181030a92387c14a8173080e0bdc129402191e2152c09480830206152428881f102720a4414a828b0276101c04482d300a2008409080cf01220f140508643010201fc25a823d123e0f744028060819f07c42a4854b027204ec14a808905a60144094808311e2101c0b482910516008408480c383aa1d12010c1411c3e011c11e848f02de088c12f8bcb0042033c72680c28113101c2a4813b03e223c4094808305e2048c08f808903760f242b786ee824715242a58139051602cc2888be3078a2abc32184671b79047e081854b0a9204240918d510ec6047c3c382e102da335a09cc139027b152409dc40702f104e60f88590825304e421e812882732a8c0a283c702e204a66b88d8c824f06045af412382062f2c6a884d908b20b8401882df177d04861aa834f07a6098208fc8ad07d21d3208bc1ab1cd6007a068cb7d01a2319a087caa311fd026e04d8d8c8213096c14a8184819b1d2c04980970f71030e5cc80cd01862e0409d8b70820f05e42c841059b7206e2081cd8d09fa36f44ea400d9b1a09340d1854905ee004c0068177006a237426b859081ef074c17740eb827a37fa074c00716f1039e1238b4d028a277a072ce0700c103860708c950316326a070c18102fa327206ec0970da902ee2ad80bb0de103066ac8545039a16dc68381b080b708ec02d4087886614c2023c087008d02e621c83b2816b02641ca80e107de326436040b38ab2013c6f640a780463872051cb4100f2087459b8177000202dc03e8413013713f46de407d9a5a236a03cc481166e092c25e80751b6e01e403e8e5d00ee1ed203ec4810906382203cce09166e083c25e844b0442140c57d848300ef00240ea824b14be03dc0938c2480eb0e3c5f6407384360762037c0b91b6d01b625c82b116f501161a584b701c2381c30d86150c3a16346c78e030b1e353c20a8237021e13ac1cc839b0326011420e83811b8501a62898a3080cf14bc6d240658af213a459d406192420184003892680c3248402fc4b914361d4c486805f02d2007c0d5857909d22494614890080bf248c3a9890d097223f410a82f51469016e6568ca706022e4202bc49b03c901261368277016d011e0fe80bc80732e2405f8b7680670784301402d84da273a00bc21f002d00ae21c8608802f000400b8a06804f10fc34c84f904f638ba012c16d00010086622817f16d5007e00f8027120a1dbc012894510c606ac30c87f3180608c200fc027120a00944a28257137e007c010402790c626dc0108027005600b41288296805b26dc010802b004e218c14b802704f226ec01589b9137e147c2a781ab098207142d2402b90c612044db4025804a009e4db8863097a26ec3b789ab005626e422b8551117a076c2938dbb10c6009c1258021016207e431186171c4a20ec1cb87f31c6626c2015c0270042218c12588bd03aa12ec20384df0b7e0f7c32a876f137e26ec4d5837f130a02c46158261136239dc21f87f3014a06c4049816112e9009e4db80211b7a13f45cd40259b3200864db80071379007e56e801d803a16fc4dc401d936e12e42958ae7130a11cc3b789bb1356218c6db8b3702ea02e425488bd03d226c46dd80b118d90056503889d0029005e23d83f0802b258c67e4005828a0ba400a4001838e00044728017199600146648021198e0074620802d19860a941878361075a0b143268561199e00a41fb401792360002002cb0f0003000464b813b198a000464b8c6b000a0f5c02b4005800a00846638cc5003e175456184f5002e33342088c87000204e464b401f98d60074620802d1b65005e0008104800b00746208c6b00ea00846638cc506ee000464b802d000a332400f8cc306ce301c00b88ab00ca015a00bc01d188201d40108cc706ee00b400b81b31ade040466582fd07aa17fc01c85c8803f31ac0028cc9198a007c6038025172a0da466583d5003a31040108cc7005a36cc2ed865b013638ea012c021198e00b44a980c11995007e6358005199200846638cc506ee000464b802d15962b3400f8cb91aba2e54034802512a6332a012c30b07aa00cc01c85a6803f199c00f81ad024900160108cc70002325c1b18361180e330c00f866714c20404643801d188201d40008c970042331c00285d51b8e039c2088056800b00746208075198a000464b802d01d100060168025199200140378c07004e330c333810102ae17e40238025199200146038027198600ac333801f00a6093c0008021198e2b34156825505b611043da402b804e330c000802b1c5a011e0008025000a301c66280471ac6122a023c021198e0a9c7058ddf004a3324037802d1cfa016c0198b9480570094664806f0042331c3358d6c804f00040128005180e33240108cc7005a085c1bd400180020094664806f0042331c1bc801d188200b417c802b198a009c66182a506c2085c1c38b950cd60cc43258e351995009e0158cc505f200940028c0706520cac6658b95004e08ba015c2f9004a)))) (q (q (ReplayFast.packedGroup 6 0x21ec02f82e71016024c06c405f8202028402f40039c0e024404980031016281c1dd852f029a1b3a02fc6b50046281c36b89d700be202c504806304ae14842bf8d7281430b2c0348b3c8137091c2ad84431ced014e05b807c807f235c05c880a803b0f7c478807c8023004406380a703ae1642008cc7f058212e402285570aee144c06780110a56227c6c68add07be0ccc16a827504d21c940298451028a04fc321803f003a110c0968091003e2a1c33b85ab01c900460508010807f026c07d8b7e8023034463f85bf0bfa030c06380a7008a23740718029140e18cc008847508f2337c5cc84d5007d038e3198e9c81a3011406783e707f60344014884c81a3031c0538dd8819f16fc061804505f22b741f383fb04423474014849b140d031e25c81f1089d03160d5801f00c2025c1da40c38a6612e40538263017709f42bd40a7897237ac2df817481430ffc022c32709720114510407d843e014603e8000808b12e4371827518fe0b442df82f10972011416782d70aae144c236838f1b0e05246d58dbd08be00141e283c30c860142022ce8d1b0d009e0138044813b009c74340958ae211ac5a0845f02e9020e68283a11a1d0176135827514bd00764f78083003a279a02ccb1f13a5007602c8973013a02544f687431b4a00746d281ab00ba272c0308e6b0102233204ac5bf00d205e45448a07043e0094468406f8972259a034cb3702ea01ba02cc09500d201642ab84d11cea10bc04d80a11b321d0c43088691cd61fe444a40a193a224744d987f90f15016602c816913d9016604e84b90b7e144c2ab8443147e36f422f89ed113e36646c681750c860294300833900b225d204ec52b13d9026e25c851311de0fb4221826f09fa385a04ac075109102265bf8145111d01a625c8069166e09d403b8db68107001c4f3408184f214cc74b40739cd6233202ec7f91395016607981ab019a010c3fd8e6b0e5d010e3b688bb022e26a2020c097053500fe01f8183031e337201fc5a319dd00b6126826d01da00b409881330f8a39e2013c71b004e00a401f869d0d6e016201fc027012a0a0405b807301021c6429a8551007e010c0208b410e461c0c05384b70d6a12bc313868708aa13ac3668d4f0de61c440f0805d02ce1c1a040c0430082115c56a809b095d01ce0138095050202dc01f8043008201cc35a86270d3616fc38c808904a209e40408457095e12dc04140898b7e1c6403986b50d36009c04a8281016e23ec25f871b0086010404440238046016204ac6fd01ae009a044c4570961020e11a86ea81031ab437a4073804e00a402cc0e90a81009e01386e4807b18942824027804e1b8402c870f00e61bf401f8043007a1c2c1cb810d02a21b7202cc059012a00fc01e808880b3016439080810e3a144403086e9048e020c34c4095804e1b82041cb4d083e277a040c0270dc21b0c04986dc80b31c6c02c80810d5a0182040c043008218ac2c68ad50e32120438b40598e36091c2a78701096e1c740138083007e00f473b843d0dc2167400f40278e3a01cc01340558a5e0152013c0270dc901360a280ba804f009c04a809d04fe02ec013803d0086027402c827f0286305c040814117e2025460e804d07ae0f4c60c8c1b0cde028471880de814309fc01e804314aa093c17a8e770662046c6a884e316ad027604a80590102009c04e840b014202ee0a18ac08143102c01e804102863024020803d081605045f78c0d1afa302c1eb804c813b01640408ae4812b01640408027007e00f4020814504fe2b945fa405980b2009c076827e80b302041ad404d8df21c3412b86ec804f02540df8027087e1bc2013c717004e025459b803f008601041ad81a51911009e04a804d044e15dc0df851100b200fc0218041004e12ec1ad8125191232040d38c8b04f6038c648404d812a027438b81bf145e12ec026803f0086010405d8c89034e1bbc6d88d6112a9027612784bb1c6602540df8a2f007e010c04e86f70e2a1c2433e868f0b6e1ab204ec24f097638cc04a81bf145e00fc02180410dfa1c3c030801f15d61b3204ac11d0de206fc6d1855b034a06fc0a0804114f216cc0a28aee81072af40df407381061c74387870b007e010c04a81c300c21ab431685990dca10640398720812b1b743878095049a030c21a86e0812b1c3c38586dd0dd202c404a870b0e1e155c0df872108a6050470a4095812a1b9c30240958e160e5c00683df007e010c217841b0d1e16dc356806103860274374852b111e111404a409d8e42070c374870b085e00341ef803f089202561ed86dc8107020c38e86dd013a070c28880a1075206ac3738095018700fc01e86e90bde1b82050c09d048a007c3738e60813b010c020872100c21c6c356862b0b1a2b5438c8b410e2d026e25b8704810700fc01e871d01061b8437280730dd20226380843b0bde1b72041c6e5010310fc2ac86f080a323ac18187628043141c1084013818a031c068400d880e00340098db914e221e2009c00d03e23992008cd3f19aa061c5df400d813600342a4801102b202f46a3805100260082028c00d002205646a38549017a0b74005802182ee0142008c021071e15240108011001a23b457c813b00a3164402880c2802302f400888ed071d00861a1847f12ed0036010810f03e215240108d8d09fa14b46de84fb0882) (q (ReplayFast.packedGroup 6 0x1bc03c816b087e007c00e80df010d01be0ca80291406387435a8c15016e078427781ab00de2aea02bc02b0052280c0308e1d0d6a1acc3138d4b01ae015c4ab80a70355015e0158a030a2e305401481950ea100ae0158057033e0b2c43c406984fa01a2059c6cf003902a6212801c814f372451e80db088a1024051ca930039028600189fc813701dc723403d807a3722036c42900c50116022806c80ef01dc103409580ee0ae2049c077057d024603b81ea811f01dc0b2400f80ee003a046c0771809022e03b85ca810b01dc242408380ee1eca03dc0770c8501e603b88ee80e701dc332405f80ee18d2011c06301ee020a00ec9e70006008c4f6805f13de007402282cb10e5017e039806113da001c02f407390e2005c4f3405f93da00a44f88e1d0d6a263c55d84b7100d010e03b86988047008c00189e68047010c40189ed016e27ac01186b51ce62632021c04301ae017a021cd990085017e43b805f13e5010e0cf8073008627ca039c19f0086017c43b40438086018c00683df1396200c466877d012620ec058861d0bbe00c406a4043801a0fe40d58043139601cc3be407780f201ec03b85130ada14442b48105110901e603c851101ae089203fcac5003d01f61b5806a80f7144428a83ff0a26144428a807b16722d2203dc0770a26144428a807b16722bf203dc18f00f501e603c8e8480f7144428a807907fe28da03cc5130a2214547378af513c101de03b80d71d4501de288851309e2221203ac2570be101be1ce86a880c7018c001897680c725f40038976805700ac02bc0c3033500ae0cd80230d6a00740d58057003e00a4074802a80af204c2a88b2309dd00760cd8063003a015a031c05701ce008c35a81ab00c2065440340578356008c35a83ed01860e4474f403f807e14cc0cd404988ae284201fc03f0a5614cc00a403f8a56280200ac0150021001608c88de800701240018005001a2d04008803e800b012400280570972366410a800d0a260ff40318643077e113a02bc0491b32015c456889b02f200944bc405780ae12e410a8b4105ea0e3c1f9405780ae012400684b9000a366410a806316820bd42898643077e0e3c2144063845638840594057809201461fe800c8093001400181d6807f12e422783331bb900160028027801a35ea002c003002212e426f84db1b120ccc53184ce800712f423584fd000a005c6c683df08b6115402f8003190601840ee8555003e06ac06281b70eed001600b84bd143612f40b4821500be000c002894b12e21ddc018849b04b2399c0af87fd02a22e42002c0a30a5e363402f80611b96140c733800500a20f740248091007e256c4a8893d0fb21bec0134049897a017c00280510146140c733850b0a1205a42978b3700922b047458147011e099c63f404980c6085422d82c302ea000c306815f00920b84520880d02de015c408400380061e1a031cabd011603fc04687b11bc10146448869e807f0f7c01980510fda00fc40640519c0e18742c785df02d201440a880d9021600c474d40518f121d9c01fc4b715d900ce0d5801f07262b145638e068037006c00a801d800a09f4358401b897a007422783270802006a00ec01700be12f4499899d003a249c0d5806309de1514576863f0b5616dc4a4828704ae3524060401d926624d403b881d15c2272200dcdab1682017c231822508ca0894105401580be087c05b8b37168205dc0284005802e007400d84530ab200540028b60802b001c00e845300be156400b8b370296052401984bd0a2612040ba80150dc6086200ac537043e205c00a401d802e006c6fd800582922cdc25e8dcb089e01ec22e80c90cce04ac002401b802e12f42b9824f00de372c227850909fa006c00e866701f206ba00ec4bd1b9615cc5a0844f0a12006c22e82f7012a093c019845100ea07c402f80b7003a2a24193821f07e625f200ec3dd1682007200dcb2100d5005e00b801b0067142c6e5401b848e32fa00bc4bd08d613f400b807d0ab6144c22d85090a16006c0b2803f122636dc07e803300fe021403c805f064e026c364821f03e60bfc62a403f80be00cc05b401b88ba116c179807d0a16005c12384fd0a12156c59b805f0a26059400d8e41043202dc5cd8a0712fa276c29188da803712f4227800700360b5c01f8d8d140e25f41f3849b1bb100fe25e844f05ae007c00480a900360b041fd82970142275c1c9803e81430f7c0508099090e076c456849b069102863f487fd0a461ef203ec50b002e244c03c80f11b6e2dea024c4590ec608344fa40178a16116c27e855b0a26205c22d8079099e13f402f84bd141e09dc0248b9b002d01e659b805f01ce02dc6e5845b02f62a2403e401d80be2a2405b821f140e00740128079116e230417f8551096e19ca03cc02511cd01de4d384b7142d01d629980ba80d311443584063896e282a02fc07900be092c25e8513166e369c6db827100ee0cfa02fc1d5049612f402f8b37036209b40d2405f8496297c03a8db711222fb470483a503ea04fc206400392b2275c00181ab00c21fe400f400380c2275c001805f10f6018c03482cb12f20b9c40583e9012600c46c98e0680c7282412b8619101608c44cc84b71409000e001805e808b0b2c022405f814621ea001c0030c3a16ac30b85df0d7e008c503852f02d236344bc803107be) (ReplayFast.packedGroup 6 0x366404a8023002a00c42cb80cd00be0092018c007006236640394031800e008c00a80a500a63144006804f0062011c05683d718aa04fc5e88337041e011443c4073800e003400a804f00be0004021804707260f7c0d583b10cee166c0bf80d480bf02540bc4053800e003404a8023002a0294027803106622d8c6cc8c57030e05e4000404f800e011c0218393012a008c00683df002a06ac1d886770b5603940e18179000206d4713874c808f001c001820f10d900c601d803116c501160038bfb0825008e003824d1b32008c0194043802a007a019c00700061e12011c0071136000c0bc802313ae00944624023800e083c001882f002a028443240158066008c00a8666806729c4017c033000d008e003800d07f200ec003800d07f2005401784fd0a5a150c10780230ade10b443c40238102008a017c007082600341fc80450ade00bc14a8d86805f001c0068045076e0fe400a8d99005e01cc1c78007001a0fe4036802d0086003c0e84043800e00341fc8413002a3664017808b008e02441e0802d111e013c0218051179e017469b40438086024a027c0210126017a022c007002a00341fc804501ee01b2022c007001a0fe41c7402f8aae005c55e804f03a2127c0174015800e00341fc8441008a366403d8543007600541c78053012201b2029c2590552014c1a6405180a2016c0298bb880a32f1c0288d3081030214003407b800e1104022841309fe0f3404f824d0346057414c829f028606b4099405f9a6235140288bc6808b001c220824d008a181400683f90076096402b866f01010116003805f0ac61104126800d078639dc32e804480bf001c02f800d0786110412682951d1d017e003800d07f2226c1788441049a158c1e1803b041e029c03d805f094a050c5f2407b80f6021c68740a7975e2e9c02b807a8143001c29480b103b600341ef80971432177431180d30d0607da04dce2b009227fc0078a0302c6265a04ac89b000d024e6a6878c810f016c6844027804e001a037c407000d00ae0018006803701843fe864113b9001e0378007003600aa01ec6db007a111422480db014501e6014808680eb095c2a78074805700ac03c81ab003e037405b407980de12ec160844f000d00ae015807880f701ec02c8063175101ee03d8bae805712dc015408f8352398a046c249029608fa01cc039093902260448cab196201645c54089811201a40318b9081132e2402d8cac8073016c031803881030aac031834c80af020402b852d1b4a0e3a043c02d0151020600380571c0a0e3a02bc08100ae0b4400340578102015c05340818102021602b80a081030ccc6d2800d1af101ee0348d1880c70c1403140778602018a034c30700c50176189806280b70c7c0314059861a018a018c03100c5015e24d806280a70c4403140518632018a00ec42b0039012e07d801c809303d400e403f887e0072016c43d0039005e2ac801c802b0574016401180221954006401180760ce46bd400f8092004402580170006003c2df85910fae00fc43c40118096004400a8533002e104c6c68d990006003c2df8557057a03840478175152a0a740498c330bda019c1dc804d80b6018a025c011002a14cc00b8d8d1b32000c007865504d6137c300856f0096013415e80e0809b36e401d8da5026d012e2df81c8809309ac00b403f801e0b32019c00310f1005e003801101860052007c011002a030c0038011002a14cc6c683df04d600fc00b801d0b7e155c026800f013636e40968033003e02d4030400f80220054299827d0d62111400b803f0aae16fc007804b097e07a41198d8d07fa09ac03b801d0086007c4e687910f1e079c3b440439726127402180cb017e06045b84043831a049a01fc03f0022005429980f91c32155c51780eb0b7e001c033806305ea00ec15e8292807f01bc00880151b32075a00bc01100d20052008c011002e16fc073817917da2a240294011807e02040088049008615bc58f808c8093005c26f808903ad010e5448086802f014400b8043168e12240f08a89000d010e028824704f601641c7804309aa03e424b8501197d010e0218247097609ec21780170b7e136c0d884bf0322015c560804880af12fc2df85871b4a0126053802b0092015c132405984f60144021803f08da1144221405184f60144560805d0a560acc20980590439017613d84d50096125c28081450966075a028c011010d005600a852b0826087413a80150a5600340288413051a16fc6d282f500c6155c6ca803b00ba03e41488429077e021202ec52b1b4a0e3c7224051802a014400a826b001a02ec2ab889f009a017413a8d950182134c26a807b088603bc00a852b0b7e155c03b82bb067a02541b240778a56000c2df855700ee2f0c57c83648183003413585bf02f230fc722403380c200cc3fe40bb802a02ec2288ac08177005429582751735005600a8006808b2d4466d401b808a006a05cca9d003901d6362854500ea380c2d581a0800f001c5004049800e012200dc007003502de003878a814f001c5034087800e221203cc007133901be003887e80af001c2b2402b800e282a014c39d0039001e003802b00ae01bc01480e913c6146c29d86b5102a284c73989a280df27fc02b88090052387435a8e73132d015e014802b1406387435a868713fe015c43c84bb132e))) (q (q (ReplayFast.packedGroup 5 0x6c01480830021002600a803f00260204023804f006200a4007838f006a02241df8b21001201ac03c805500310056009804f0075004e00a803b002a0bd4016801d001e07440188141004600940448057196a024c0108012805b005417a801d001e074400a8031004600940448e5900ae32d465784111909009600d80af0056023a011c01b015e00ac00a80310045007600d804b005a00940148d970039009600d864f004a0fb2018c03f00cd00a600d8029015e019a014c4ff008e0edc03d8029010e003c01e803f008603dc01580310071010e01e84ff008e01ec043850d0036156c0458034807f02bc00d403d89fe01fc023401b801e006a010c3c30042015c24e401b802a006a01cc1d1009a002402a8d411a6e01dc5e740318076015c011c08f0099006e1c78011010a006c011803100c2000c023803900da0f0c01e8445029200843bb80530a420184014802d04ae35cc36b86271b92036c590801c807b0214023802300da0f0c0f780a30032036c0a080210eee014c2268257007a1b0403881cf0312062c04e8b7c807300a4016836b00fa01e2018c01b027e00c200dc03f00720154049801b008500e60e88038807f0744001806100a2015401cc03f00710146220804310d6093c4c489d9086612dc03a403f80220214023803f00aa00ac4ea403f9b5607443378019807e006469d805b178100fe6a28bcf00d2350201cc039007e351201cc039007f00ec02840399a6e017401d8bce8063019c22080a3022204540898134804300e401880208073022401c8506800f130401589fe8003001c0004037810a004201ac33d00d900c6018806300b62d92018cb6d00d2316a00cc06300b22f1a008c0110001003603d801e8013010c0ef8776800300dc00080bd001202540bc85d8801700fc0464001812a00040bc8e7e8003017c00780310caa36e41b4800b039200ec01a800106620064006808d007e07440c082ea801700d40058177187501fe03d803a80bf00c403f807b0076017c73f407f8056019c052807f011e30d202ac4490005001e02a8006801b00340eb408f801a0af2046c6f1000d021e5ad8006810b14bc00340818a5a001a03dc3f9000d01ce006895680cf00340af4053801a1d62027c4ab000d01261ef80479b1a001a022c00707be28b2021c00d129500de05580068063152c0034025809202e4046813f011d000e00380031405008e6d58037016500560038067000e0fe42a58011843a003600380230006009400880150356086c0218097001a216c5964025800e000c3a28011800e07540118bed0022086c11c812e801b001c2ae84e909ce20640064023800e) (ReplayFast.packedGroup 2 0x94412b806103c2026a000c02b00022022001c02b001e000401787330f261e4400581630ed10006000800f00050006004801f013210e42a780010c2e19c46188e2703da13b41d8804500560012000c0070a3e1b5c2c18257005e11cc008825100020182005c0170015000612380008013004c027800905de)) (q (ReplayFast.packedGroup 1 0xc0374001800227f2002c0090355000e00483fc800300040158072800300dc008800f0056000c0008a030012007c0248009000e06ac02086d70f76) (ReplayFast.packedGroup 0 0x2009c006802b13aa00cc0158005032a0192000c02b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24558 : (runProg 6 (evenMask 217) (s24558,get4 s24558 0) p24558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h18 h20 h26 h28 h30 h48 h64 h76 h79 h84 h90 h102 h107 h112 h116 h117 h120 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u82 := (R u18 Z864 18)
  have u17 := (R u26 (R u20 (R u18 Z866 18) 20) 26)
  have u22 := (R u26 (R u20 (R u18 Z875 18) 20) 26)
  have u2 := (R u26 (R u20 (R u18 Z878 18) 20) 26)
  have u50 := (R u26 (R u20 (R u18 Z879 18) 20) 26)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s24558 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5025 u107 107) u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1373,(R (R (R Z5841 u48 48) u50 50) u112 112),Z1373,Z1373⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6936 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3505⟩,⟨⟨(R u65 Z421 65),(R (R Z5298 u22 22) u50 50),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1606,Z6204,Z1606,Z1606⟩,⟨Z2652,Z7301,Z2652,Z2652⟩,Z3725⟩,⟨⟨Z652,(R (R (R Z5535 u48 48) u102 102) u112 112),Z652,Z652⟩,⟨Z1822,(R Z6528 u116 116),Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R Z7744 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4527 u48 48) u102 102) u112 112)⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R Z5697 u50 50),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u7 Z1997 7),Z6780,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3232 u64 64),(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5209 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5972,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2336,(R Z7043 u28 28),Z2336,Z2336⟩,Z3572⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5436 u48 48) u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1659,Z6272,Z1659,Z1659⟩,⟨Z2723,(R Z7450 u28 28),Z2723,Z2723⟩,Z3823⟩,⟨⟨Z690,(R (R (R Z5566 u48 48) u50 50) u112 112),Z690,Z690⟩,⟨Z1838,Z6576,Z1838,Z1838⟩,⟨(R u57 Z3030 57),(R (R Z7766 u28 28) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4671 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5741 u50 50) u102 102),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2119 121),Z6835,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3333,(R Z4927 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5241 u22 22) u50 50),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1498,Z6032,Z1498,Z1498⟩,⟨(R u126 Z2393 126),(R Z7097 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3616⟩,⟨⟨Z548,Z5471,Z548,Z548⟩,⟨Z1712,Z6340,Z1712,Z1712⟩,⟨Z2836,(R Z7588 u28 28),Z2836,Z2836⟩,Z3866⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5604 u102 102) u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1869 u116 116),Z6672,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7830 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R (R Z4775 u22 22) u76 76) u107 107)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5775 u50 50) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,Z6866,Z2175,Z2175⟩,Z3385,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5269 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1568,Z6120,Z1568,Z1568⟩,⟨(R u121 Z2547 121),(R Z7192 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨Z609,(R Z5498 u50 50),Z609,Z609⟩,⟨Z1773,(R Z6456 u28 28),Z1773,Z1773⟩,⟨(R u57 Z2938 57),(R Z7643 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4095 u48 48) u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z5642 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z6737,Z1925,Z1925⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4838 u76 76) u102 102)⟩,⟨⟨(R u121 Z1274 121),(R (R Z5805 u50 50) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,Z6894,Z2244,Z2244⟩,Z3439,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5036 u48 48) u50 50) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1379,(R (R Z5846 u48 48) u112 112),Z1379,Z1379⟩,⟨Z2299,Z6973,Z2299,Z2299⟩,Z3522⟩,⟨⟨(R u65 Z428 65),(R (R Z5303 u22 22) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6220,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z7337,Z2658,Z2658⟩,Z3737⟩,⟨⟨Z663,(R Z5547 u117 117),Z663,Z663⟩,⟨Z1826,(R Z6544 u28 28),Z1826,Z1826⟩,⟨(R u121 Z2961 121),(R Z7749 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4587⟩,⟨⟨(R u20 (R u18 Z982 18) 20),(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨(R Z2053 u56 56),Z6786,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z3258 u128 128),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5213 u22 22) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1458,(R Z5990 u28 28),Z1458,Z1458⟩,⟨Z2345,Z7055,Z2345,Z2345⟩,Z3593⟩,⟨⟨(R Z491 u90 90),Z5441,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1677 1),Z6292,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2735,Z7468,Z2735,Z2735⟩,Z3833⟩,⟨⟨Z695,(R (R Z5571 u48 48) u112 112),Z695,Z695⟩,⟨Z1846,Z6592,Z1846,Z1846⟩,⟨(R u57 Z3034 57),(R Z7794 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4736 u76 76)⟩,⟨⟨Z1112,(R Z5753 u107 107),Z1112,Z1112⟩,⟨Z2136,(R Z6843 u28 28),Z2136,Z2136⟩,Z3352,(R (R Z4931 u22 22) u50 50)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z5250 u22 22),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u126 Z1536 126),Z6052,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2413,Z7114,Z2413,Z2413⟩,Z3633⟩,⟨⟨Z555,(R (R Z5477 u107 107) u117 117),Z555,Z555⟩,⟨(R (R Z1736 u2 2) u50 50),Z6408,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R Z2849 u56 56),(R Z7592 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3875⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5615,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1876,(R Z6694 u116 116),Z1876,Z1876⟩,(R Z3120 u128 128),(R (R Z4802 u76 76) u102 102)⟩,⟨⟨(R u7 Z1148 7),Z5788,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,(R Z6876 u116 116),Z2185,Z2185⟩,Z3412,(R Z4970 u107 107)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5277 u22 22) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1579 u15 15),Z6136,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2607 u116 116),Z7216,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3690⟩,⟨⟨(R Z623 u15 15),(R Z5505 u117 117),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1790,Z6472,Z1790,Z1790⟩,⟨(R u57 Z2944 57),(R Z7688 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4343 u48 48) u112 112)⟩,⟨⟨(R u65 Z856 65),(R Z5655 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1933,Z6744,Z1933,Z1933⟩,(R u126 Z3204 126),(R (R (R Z4853 u50 50) u76 76) u102 102)⟩,⟨⟨(R u121 Z1280 121),(R (R Z5818 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2251,Z6898,Z2251,Z2251⟩,Z3446,(R (R Z4995 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5041 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1389,(R (R Z5858 u50 50) u117 117),Z1389,Z1389⟩,⟨Z2310,(R Z6997 u28 28),Z2310,Z2310⟩,Z3546⟩,⟨⟨Z440,Z5418,Z440,Z440⟩,⟨Z1643,Z6236,Z1643,Z1643⟩,⟨(R Z2662 u116 116),Z7364,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3754⟩,⟨⟨Z679,(R (R Z5555 u107 107) u117 117),Z679,Z679⟩,⟨Z1830,(R Z6552 u28 28),Z1830,Z1830⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4627 u50 50)⟩,⟨⟨Z1023,(R Z5727 u102 102),Z1023,Z1023⟩,⟨Z2083,(R Z6791 u116 116),Z2083,Z2083⟩,Z3263,(R (R (R Z4890 u50 50) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5217 u22 22),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1469 u30 30),Z6004,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2354 62),Z7069,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3606⟩,⟨⟨Z503,(R Z5456 u102 102),Z503,Z503⟩,⟨(R u65 Z1694 65),(R Z6310 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2744,(R Z7481 u116 116),Z2744,Z2744⟩,Z3854⟩,⟨⟨Z701,Z5580,Z701,Z701⟩,⟨Z1853,Z6636,Z1853,Z1853⟩,⟨(R u121 Z3055 121),Z7809,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4744 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z1124 u82 82),(R (R Z5761 u48 48) u112 112),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R Z2159 u58 58),Z6853,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3372,(R Z4936 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z5259 u22 22) u102 102) u107 107),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1553,(R Z6063 u28 28),Z1553,Z1553⟩,⟨(R u79 Z2443 79),(R Z7130 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3642⟩,⟨⟨Z564,Z5486,Z564,Z564⟩,⟨Z1752,Z6420,Z1752,Z1752⟩,⟨(R u120 Z2907 120),(R Z7596 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3879⟩,⟨⟨Z770,(R (R Z5625 u48 48) u112 112),Z770,Z770⟩,⟨Z1893,Z6713,Z1893,Z1893⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u20 Z1199 20),(R Z5794 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2194,Z6884,Z2194,Z2194⟩,Z3420,(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R (R Z5285 u22 22) u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u79 Z1585 79),Z6168,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R Z2612 u82 82) u116 116),Z7244,(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,Z3708⟩,⟨⟨Z631,Z5513,Z631,Z631⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6488 u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2949 121),(R Z7733 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4397 u50 50)⟩,⟨⟨Z958,(R (R (R Z5673 u48 48) u107 107) u112 112),Z958,Z958⟩,⟨(R u7 Z1984 7),Z6751,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3208 126),(R (R Z4862 u50 50) u76 76)⟩,⟨⟨Z1353,(R (R Z5824 u50 50) u117 117),Z1353,Z1353⟩,⟨Z2258,Z6911,Z2258,Z2258⟩,Z3456,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5050,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,Z5956,Z1393,Z1393⟩,⟨Z2319,Z7016,Z2319,Z2319⟩,Z3566⟩,⟨⟨(R u26 Z459 26),Z5426,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1655 u128 128),(R Z6256 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u20 Z2675 20),Z7420,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3789⟩,⟨⟨Z684,Z5561,Z684,Z684⟩,⟨Z1834,(R Z6560 u28 28),Z1834,Z1834⟩,⟨(R u57 Z3020 57),(R (R Z7761 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4655 u48 48) u112 112)⟩,⟨⟨(R Z1049 u17 17),(R (R (R Z5733 u48 48) u102 102) u112 112),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u57 Z2100 57),Z6814,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3321,(R (R Z4900 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5231 u22 22) u117 117),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1485,Z6016,Z1485,Z1485⟩,⟨(R u62 Z2367 62),Z7077,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3611⟩,⟨⟨(R Z519 u15 15),(R Z5463 u102 102),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u65 Z1701 65),Z6324,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7578 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3861⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5591 u48 48) u112 112),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1862,Z6656,Z1862,Z1862⟩,⟨Z3071,Z7823,Z3071,Z3071⟩,(R Z4750 u76 76)⟩,⟨⟨(R Z1128 u82 82),(R (R Z5769 u48 48) u112 112),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z2164,Z6860,Z2164,Z2164⟩,Z3378,Z4956⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5263 u22 22) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1558,Z6100,Z1558,Z1558⟩,⟨(R (R Z2530 u17 17) u50 50),(R Z7136 u28 28),(R (R Z2530 u17 17) u50 50),(R (R Z2530 u17 17) u50 50)⟩,Z3649⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5490 u48 48) u112 112) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1760 u102 102),Z6440,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7616 u116 116),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,Z3884⟩,⟨⟨(R (R Z782 u15 15) u48 48),(R (R Z5633 u48 48) u112 112),(R (R Z782 u15 15) u48 48),(R (R Z782 u15 15) u48 48)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z6731,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4831 u48 48) u76 76) u112 112)⟩,⟨⟨Z1235,(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),Z1235,Z1235⟩,⟨Z2210,Z6890,Z2210,Z2210⟩,Z3427,(R (R Z4984 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R (R (R Z5292 u22 22) u48 48) u50 50) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1592,Z6188,Z1592,Z1592⟩,⟨Z2623,(R Z7288 u116 116),Z2623,Z2623⟩,Z3716⟩,⟨⟨(R u79 Z638 79),Z5519,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1818,Z6508,Z1818,Z1818⟩,⟨(R u121 Z2953 121),(R Z7737 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4435 u107 107)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5688 u48 48) u112 112),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1992 7),Z6759,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3228,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨(R Z1365 u28 28),(R Z5833 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2282,Z6925,Z2282,Z2282⟩,Z3471,(R Z5017 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5029 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1375,(R (R (R Z5842 u48 48) u50 50) u112 112),Z1375,Z1375⟩,⟨(R (R Z2294 u76 76) u112 112),Z6939,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3506⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5299 u22 22) u50 50) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1614,Z6208,Z1614,Z1614⟩,⟨Z2655,Z7303,Z2655,Z2655⟩,Z3729⟩,⟨⟨Z653,(R (R Z5538 u102 102) u117 117),Z653,Z653⟩,⟨Z1823,Z6532,Z1823,Z1823⟩,⟨(R u121 Z2958 121),(R Z7745 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4531 u50 50) u102 102)⟩,⟨⟨(R u20 Z976 20),(R (R Z5708 u102 102) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2030,Z6782,Z2030,Z2030⟩,(R Z3233 u64 64),(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5210 u22 22),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5980,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2339,Z7048,Z2339,Z2339⟩,Z3574⟩,⟨⟨(R Z488 u76 76),(R Z5437 u50 50),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1663 1),Z6276,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2729,(R (R Z7451 u28 28) u116 116),Z2729,Z2729⟩,Z3824⟩,⟨⟨Z691,(R (R Z5567 u48 48) u112 112),Z691,Z691⟩,⟨Z1842,Z6580,Z1842,Z1842⟩,⟨(R u57 Z3031 57),(R Z7767 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4691 u50 50)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5742 u50 50) u102 102),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2126 121),(R Z6837 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3337,(R (R Z4928 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5243 u22 22) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1499,Z6036,Z1499,Z1499⟩,⟨(R (R Z2396 u102 102) u112 112),Z7103,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3619⟩,⟨⟨Z550,(R (R (R Z5474 u48 48) u107 107) u112 112),Z550,Z550⟩,⟨Z1713,(R Z6344 u116 116),Z1713,Z1713⟩,⟨Z2839,(R Z7589 u28 28),Z2839,Z2839⟩,Z3868⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5607 u102 102),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1870 u116 116),Z6680,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3107,(R Z7844 u116 116),Z3107,Z3107⟩,(R (R Z4776 u22 22) u76 76)⟩,⟨⟨(R u7 Z1143 7),(R Z5777 u50 50),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,(R Z6867 u116 116),Z2177,Z2177⟩,Z3386,Z4964⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z5270 u22 22) u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1574 u15 15),Z6124,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2548 121),Z7197,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨Z618,(R Z5499 u117 117),Z618,Z618⟩,⟨Z1787,Z6460,Z1787,Z1787⟩,⟨(R u57 Z2940 57),(R Z7648 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4197 u22 22)⟩,⟨⟨(R u65 Z851 65),Z5646,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R Z6738 u28 28),Z1928,Z1928⟩,(R u126 Z3197 126),(R (R (R Z4842 u48 48) u76 76) u112 112)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5806 u50 50) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6895,Z2245,Z2245⟩,Z3441,Z4990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5037 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1381,(R (R (R Z5848 u48 48) u112 112) u117 117),Z1381,Z1381⟩,⟨Z2304,Z6975,Z2304,Z2304⟩,Z3524⟩,⟨⟨(R u65 Z430 65),(R Z5305 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,Z6224,Z1637,Z1637⟩,⟨Z2659,Z7347,Z2659,Z2659⟩,Z3738⟩,⟨⟨(R Z675 u30 30),(R Z5551 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1827,(R Z6547 u28 28),Z1827,Z1827⟩,⟨(R u121 Z2962 121),(R Z7750 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4595 u48 48) u107 107) u112 112)⟩,⟨⟨(R u20 (R u18 Z983 18) 20),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6788,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R Z3259 u128 128),(R (R (R Z4887 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5214 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1459,(R Z5992 u28 28),Z1459,Z1459⟩,⟨Z2346,(R Z7058 u28 28),Z2346,Z2346⟩,Z3594⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5442,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1678 1),Z6300,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2738,Z7469,Z2738,Z2738⟩,Z3835⟩,⟨⟨Z696,(R (R Z5573 u50 50) u117 117),Z696,Z696⟩,⟨Z1848,(R Z6596 u116 116),Z1848,Z1848⟩,⟨(R u121 Z3045 121),Z7798,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4737 u76 76)⟩,⟨⟨Z1116,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1116,Z1116⟩,⟨Z2149,(R Z6844 u28 28),Z2149,Z2149⟩,Z3353,(R Z4932 u22 22)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),(R (R Z5254 u22 22) u117 117),(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,⟨(R u126 Z1541 126),Z6056,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z7124,Z2415,Z2415⟩,Z3635⟩,⟨⟨Z557,(R Z5480 u107 107),Z557,Z557⟩,⟨Z1740,(R Z6410 u28 28),Z1740,Z1740⟩,⟨(R Z2850 u56 56),(R Z7593 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3876⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1879,(R Z6704 u116 116),Z1879,Z1879⟩,(R (R Z3123 u116 116) u128 128),(R Z4803 u76 76)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,Z6878,Z2186,Z2186⟩,Z3413,Z4971⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R (R (R Z5278 u22 22) u48 48) u107 107) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1580,Z6148,Z1580,Z1580⟩,⟨(R (R Z2608 u82 82) u116 116),(R Z7217 u28 28),(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,Z3691⟩,⟨⟨(R Z625 u15 15),Z5508,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1791,Z6476,Z1791,Z1791⟩,⟨(R u57 Z2945 57),(R Z7693 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4379 u102 102)⟩,⟨⟨(R Z859 u82 82),(R (R (R Z5656 u48 48) u102 102) u112 112),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1934,Z6745,Z1934,Z1934⟩,(R u126 Z3205 126),(R (R Z4857 u76 76) u102 102)⟩,⟨⟨(R Z1282 u90 90),(R (R (R Z5819 u48 48) u112 112) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2252,(R Z6899 u116 116),Z2252,Z2252⟩,Z3447,(R Z5004 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5043 u50 50) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1390,(R (R Z5859 u50 50) u117 117),Z1390,Z1390⟩,⟨Z2313,(R Z6998 u28 28),Z2313,Z2313⟩,Z3550⟩,⟨⟨(R u26 Z452 26),(R Z5420 u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1644,Z6244,Z1644,Z1644⟩,⟨(R Z2663 u116 116),(R Z7393 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3756⟩,⟨⟨Z680,(R Z5558 u107 107),Z680,Z680⟩,⟨Z1831,(R Z6554 u28 28),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7755 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4633 u117 117)⟩,⟨⟨Z1038,(R (R Z5728 u102 102) u117 117),Z1038,Z1038⟩,⟨(R u57 Z2086 57),Z6807,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318,(R (R Z4893 u50 50) u76 76)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z5222 u22 22),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R Z1470 u30 30),Z6008,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2356 62),Z7071,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3608⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5457 u48 48) u102 102) u112 112),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1695 65),(R Z6311 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2745,(R Z7484 u116 116),Z2745,Z2745⟩,Z3858⟩,⟨⟨Z702,(R Z5583 u117 117),Z702,Z702⟩,⟨Z1855,Z6644,Z1855,Z1855⟩,⟨(R u121 Z3057 121),(R Z7810 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4745 u50 50) u76 76)⟩,⟨⟨(R Z1125 u82 82),Z5766,(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R Z2161 u58 58),Z6856,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3373,Z4952⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5260 u22 22) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1554,Z6068,Z1554,Z1554⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z7133 u28 28),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3644⟩,⟨⟨(R Z569 u28 28),Z5487,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1753,Z6424,Z1753,Z1753⟩,⟨(R u120 Z2908 120),Z7602,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3880⟩,⟨⟨Z775,(R Z5628 u117 117),Z775,Z775⟩,⟨Z1894,Z6715,Z1894,Z1894⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4819 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z1206 u22 22) u56 56),(R Z5795 u107 107),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2196,Z6885,Z2196,Z2196⟩,Z3422,Z4979⟩⟩,⟨⟨⟨Z387,(R (R Z5286 u22 22) u50 50),Z387,Z387⟩,⟨Z1586,Z6172,Z1586,Z1586⟩,⟨Z2613,(R Z7253 u28 28),Z2613,Z2613⟩,Z3710⟩,⟨⟨Z632,(R Z5515 u50 50),Z632,Z632⟩,⟨(R (R Z1815 u67 67) u107 107),Z6492,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2950 121),(R Z7734 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4399 u50 50)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5680 u48 48) u112 112),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1986 7),Z6753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3209 126),(R Z4863 u76 76)⟩,⟨⟨Z1358,(R Z5826 u50 50),Z1358,Z1358⟩,⟨Z2262,Z6919,Z2262,Z2262⟩,Z3458,(R (R Z5014 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5053 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1427,Z5960,Z1427,Z1427⟩,⟨Z2320,Z7023,Z2320,Z2320⟩,Z3568⟩,⟨⟨(R Z462 u2 2),(R Z5427 u117 117),(R Z462 u2 2),(R Z462 u2 2)⟩,⟨(R Z1656 u128 128),Z6260,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u20 Z2676 20),(R Z7421 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3803⟩,⟨⟨Z685,(R Z5562 u117 117),Z685,Z685⟩,⟨Z1835,(R (R Z6562 u28 28) u116 116),Z1835,Z1835⟩,⟨(R u57 Z3021 57),(R Z7763 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4659 u48 48) u112 112) u117 117)⟩,⟨⟨Z1054,(R (R (R (R Z5734 u48 48) u102 102) u112 112) u117 117),Z1054,Z1054⟩,⟨(R u57 Z2102 57),(R Z6816 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3325,(R Z4922 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5234 u22 22),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1495,Z6020,Z1495,Z1495⟩,⟨(R u62 Z2368 62),Z7078,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3613⟩,⟨⟨(R u79 Z531 79),Z5465,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u65 Z1703 65),Z6328,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7581,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3862⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5599 u102 102) u107 107),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1865 u116 116),Z6660,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7824,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4769 u22 22) u76 76)⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z5770 u48 48) u112 112) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,(R Z6861 u116 116),Z2166,Z2166⟩,Z3380,Z4958⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5266 u22 22) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1560,Z6104,Z1560,Z1560⟩,⟨(R u121 Z2535 121),(R Z7156 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨Z599,(R (R Z5492 u48 48) u112 112),Z599,Z599⟩,⟨(R Z1761 u102 102),(R Z6444 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7627,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z3886⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R (R (R Z5634 u48 48) u112 112) u117 117),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z6732,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4832 u50 50) u76 76)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2212,(R Z6891 u28 28),Z2212,Z2212⟩,Z3430,(R Z4985 u50 50)⟩⟩,⟨⟨⟨(R u1 Z402 1),(R (R (R Z5293 u22 22) u48 48) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u79 Z1595 79),Z6192,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2632,Z7294,Z2632,Z2632⟩,Z3718⟩,⟨⟨(R u79 Z641 79),Z5520,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1819,Z6512,Z1819,Z1819⟩,⟨(R u121 Z2954 121),(R Z7738 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4441 u48 48) u112 112)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5689 u48 48) u112 112) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3229,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨Z1369,(R Z5834 u117 117),Z1369,Z1369⟩,⟨(R (R Z2289 u107 107) u112 112),Z6926,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3472,(R Z5021 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5031,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1376,(R (R (R Z5843 u48 48) u112 112) u117 117),Z1376,Z1376⟩,⟨Z2295,Z6942,Z2295,Z2295⟩,Z3519⟩,⟨⟨(R u65 Z424 65),(R (R Z5301 u22 22) u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6212,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R Z7305 u116 116),Z2656,Z2656⟩,Z3733⟩,⟨⟨Z654,(R (R Z5544 u48 48) u112 112),Z654,Z654⟩,⟨Z1824,(R Z6536 u28 28),Z1824,Z1824⟩,⟨(R u121 Z2959 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4551 u102 102)⟩,⟨⟨(R u20 Z977 20),(R (R (R Z5710 u48 48) u102 102) u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2043,(R Z6783 u28 28),Z2043,Z2043⟩,(R Z3234 u64 64),(R (R (R (R Z4883 u48 48) u50 50) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5211 u22 22) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5984,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2342,Z7049,Z2342,Z2342⟩,Z3589⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5438,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),Z6284,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2731,Z7461,Z2731,Z2731⟩,Z3825⟩,⟨⟨Z692,(R (R (R Z5568 u48 48) u112 112) u117 117),Z692,Z692⟩,⟨Z1843,Z6584,Z1843,Z1843⟩,⟨(R u57 Z3032 57),(R (R Z7768 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4719 u117 117)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5743 u102 102) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2128 121),(R Z6839 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341,(R Z4929 u22 22)⟩⟩,⟨⟨⟨Z262,(R Z5246 u22 22),Z262,Z262⟩,⟨(R u126 Z1530 126),Z6040,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z7104,Z2401,Z2401⟩,Z3620⟩,⟨⟨Z551,(R (R Z5475 u50 50) u107 107),Z551,Z551⟩,⟨(R Z1734 u2 2),Z6348,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2840,(R Z7590 u28 28),Z2840,Z2840⟩,Z3873⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5610 u48 48) u112 112),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1871,(R Z6684 u116 116),Z1871,Z1871⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7846 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R (R Z4778 u22 22) u50 50) u76 76)⟩,⟨⟨(R u7 Z1145 7),(R Z5779 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,Z6874,Z2180,Z2180⟩,Z3388,Z4965⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5271 u22 22) u50 50),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1577 u15 15),(R Z6130 u28 28),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R Z2556 u117 117),Z7198,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3668⟩,⟨⟨(R Z620 u15 15),Z5502,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1788,Z6464,Z1788,Z1788⟩,⟨(R u57 Z2941 57),(R Z7649 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4227 u22 22) u48 48) u112 112)⟩,⟨⟨(R u65 Z853 65),(R Z5649 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1930,Z6741,Z1930,Z1930⟩,(R u126 Z3198 126),(R Z4847 u76 76)⟩,⟨⟨(R u121 Z1277 121),(R (R Z5813 u107 107) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z6896,Z2246,Z2246⟩,Z3443,(R Z4991 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5038 u48 48) u112 112) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1384,(R (R (R Z5849 u48 48) u112 112) u117 117),Z1384,Z1384⟩,⟨Z2306,Z6979,Z2306,Z2306⟩,Z3525⟩,⟨⟨(R u65 Z431 65),(R (R Z5308 u22 22) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1638,(R Z6228 u116 116),Z1638,Z1638⟩,⟨(R Z2660 u116 116),(R Z7358 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3739⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5552 u48 48) u107 107) u112 112),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1828,(R Z6548 u28 28),Z1828,Z1828⟩,⟨(R u121 Z2963 121),(R Z7751 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4619 u107 107)⟩,⟨⟨(R u20 (R u18 Z986 18) 20),(R (R (R Z5725 u48 48) u102 102) u112 112),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6789,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R Z3260 u128 128),(R (R (R Z4888 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5215 u22 22) u48 48) u112 112),Z141,Z141⟩,⟨Z1461,Z5996,Z1461,Z1461⟩,⟨Z2347,Z7061,Z2347,Z2347⟩,Z3595⟩,⟨⟨Z493,(R (R Z5447 u48 48) u112 112),Z493,Z493⟩,⟨(R u65 Z1689 65),Z6304,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2740,(R Z7472 u116 116),Z2740,Z2740⟩,Z3840⟩,⟨⟨Z699,(R Z5576 u50 50),Z699,Z699⟩,⟨Z1849,Z6600,Z1849,Z1849⟩,⟨(R u121 Z3046 121),(R Z7801 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4740 u76 76) u102 102)⟩,⟨⟨Z1118,(R Z5756 u107 107),Z1118,Z1118⟩,⟨Z2151,(R Z6845 u28 28),Z2151,Z2151⟩,Z3355,(R (R Z4933 u22 22) u117 117)⟩⟩,⟨⟨⟨Z290,(R Z5256 u22 22),Z290,Z290⟩,⟨(R u126 Z1542 126),Z6060,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,(R Z7126 u116 116),Z2418,Z2418⟩,Z3637⟩,⟨⟨Z559,(R (R Z5481 u48 48) u112 112),Z559,Z559⟩,⟨Z1741,(R Z6412 u28 28),Z1741,Z1741⟩,⟨(R u120 Z2856 120),(R Z7594 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3877⟩,⟨⟨(R u79 Z754 79),(R (R Z5619 u50 50) u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,Z6708,Z1885,Z1885⟩,Z3124,(R (R (R Z4806 u48 48) u76 76) u112 112)⟩,⟨⟨Z1182,(R (R Z5790 u50 50) u107 107),Z1182,Z1182⟩,⟨Z2187,(R Z6879 u116 116),Z2187,Z2187⟩,Z3415,(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u79 Z1582 79),Z6155,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R (R Z2610 u82 82) u116 116),Z7221,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,Z3692⟩,⟨⟨(R u79 Z628 79),(R Z5510 u102 102),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1794,Z6480,Z1794,Z1794⟩,⟨(R u57 Z2947 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4387 u107 107)⟩,⟨⟨(R u20 Z926 20),(R (R Z5659 u102 102) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1937,(R Z6746 u116 116),Z1937,Z1937⟩,(R u126 Z3206 126),(R Z4860 u76 76)⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5821 u48 48) u112 112),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,Z6900,Z2256,Z2256⟩,Z3451,(R (R (R Z5005 u48 48) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5046 u50 50),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1391,(R Z5865 u117 117),Z1391,Z1391⟩,⟨Z2316,(R (R Z6999 u28 28) u116 116),Z2316,Z2316⟩,Z3563⟩,⟨⟨Z453,Z5423,Z453,Z453⟩,⟨Z1649,Z6248,Z1649,Z1649⟩,⟨(R Z2664 u116 116),Z7412,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3763⟩,⟨⟨Z681,(R (R Z5559 u48 48) u112 112),Z681,Z681⟩,⟨Z1832,(R Z6555 u28 28),Z1832,Z1832⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7756 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4647⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R Z5731 u102 102),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u57 Z2089 57),(R Z6808 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319,(R Z4897 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5224 u22 22) u102 102),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1471 u30 30),Z6012,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2358 62),(R Z7072 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3609⟩,⟨⟨(R Z515 u15 15),(R (R Z5458 u50 50) u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1698 65),(R Z6312 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2772,(R Z7486 u116 116),Z2772,Z2772⟩,Z3859⟩,⟨⟨Z703,Z5586,Z703,Z703⟩,⟨Z1857,(R Z6648 u116 116),Z1857,Z1857⟩,⟨(R u121 Z3059 121),(R Z7813 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4746 u76 76)⟩,⟨⟨Z1126,Z5767,Z1126,Z1126⟩,⟨(R Z2162 u58 58),Z6858,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3375,Z4953⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R (R Z5261 u22 22) u48 48) u102 102) u112 112),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1555,Z6080,Z1555,Z1555⟩,⟨Z2507,(R Z7134 u28 28),Z2507,Z2507⟩,Z3645⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5488 u48 48) u50 50) u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1754,Z6428,Z1754,Z1754⟩,⟨(R u120 Z2914 120),Z7614,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3881⟩,⟨⟨(R Z779 u15 15),Z5631,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1897,Z6716,Z1897,Z1897⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4820 u50 50) u76 76)⟩,⟨⟨(R u120 Z1223 120),(R (R (R (R Z5796 u48 48) u50 50) u107 107) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2198,Z6886,Z2198,Z2198⟩,Z3424,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5288 u22 22) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u79 Z1589 79),Z6176,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2619,(R Z7254 u28 28),Z2619,Z2619⟩,Z3713⟩,⟨⟨Z635,Z5516,Z635,Z635⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z6496 u28 28),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2951 121),(R Z7735 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4407 u117 117)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5686,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1987 7),(R Z6754 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u126 Z3210 126) u128 128),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨Z1360,(R Z5828 u117 117),Z1360,Z1360⟩,⟨(R Z2264 u48 48),Z6920,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3469,(R Z5015 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5056,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5964,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2321,Z7024,Z2321,Z2321⟩,Z3569⟩,⟨⟨Z473,Z5429,Z473,Z473⟩,⟨(R Z1657 u128 128),Z6264,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u20 Z2686 20),(R Z7442 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3805⟩,⟨⟨Z687,Z5564,Z687,Z687⟩,⟨Z1836,(R Z6568 u28 28),Z1836,Z1836⟩,⟨(R u57 Z3022 57),(R (R Z7764 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4667 u48 48) u112 112)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5736 u48 48) u102 102) u112 112),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2115 121),(R Z6829 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326,(R Z4923 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5238 u22 22) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1496,(R Z6024 u116 116),Z1496,Z1496⟩,⟨(R u126 Z2380 126),(R Z7080 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3614⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5466 u48 48) u112 112),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1704 65),Z6332,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z7584,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R (R Z5601 u48 48) u102 102) u112 112),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1867 u116 116),Z6664,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7825 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R (R Z4773 u22 22) u76 76) u102 102)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5772 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z6864,Z2171,Z2171⟩,Z3382,(R (R Z4959 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5267 u22 22) u102 102),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1564,Z6108,Z1564,Z1564⟩,⟨(R u121 Z2541 121),Z7158,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3654⟩,⟨⟨Z605,(R (R Z5493 u48 48) u112 112),Z605,Z605⟩,⟨(R Z1763 u102 102),Z6448,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7628 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z787 79),(R (R Z5636 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6733,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R u62 Z3182 62),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5801 u48 48) u107 107) u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2213,Z6892,Z2213,Z2213⟩,Z3433,Z4986⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R (R (R Z5294 u22 22) u48 48) u112 112) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u79 Z1598 79),(R Z6196 u28 28),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2634,(R Z7297 u28 28),Z2634,Z2634⟩,Z3719⟩,⟨⟨Z644,(R (R Z5525 u48 48) u112 112),Z644,Z644⟩,⟨Z1820,Z6518,Z1820,Z1820⟩,⟨(R u121 Z2955 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4443 u48 48) u112 112)⟩,⟨⟨(R u20 (R u18 Z971 18) 20),(R (R Z5691 u48 48) u112 112),(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨(R u7 Z1995 7),(R Z6762 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3230,(R (R (R Z4876 u48 48) u76 76) u112 112)⟩,⟨⟨Z1370,(R (R (R Z5838 u48 48) u50 50) u112 112),Z1370,Z1370⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6928,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3473,(R (R (R Z5022 u48 48) u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),Z5035,(R (R (R u1 Z18 1) u2 2) u17 17),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨Z1378,(R (R Z5845 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2297,(R Z6961 u28 28),Z2297,Z2297⟩,Z3521⟩,⟨⟨(R u65 Z427 65),(R (R Z5302 u22 22) u50 50),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6216,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2657,(R Z7322 u28 28),Z2657,Z2657⟩,Z3735⟩,⟨⟨Z657,(R Z5545 u50 50),Z657,Z657⟩,⟨Z1825,(R Z6538 u28 28),Z1825,Z1825⟩,⟨(R u121 Z2960 121),(R Z7747 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4567 u50 50)⟩,⟨⟨(R u20 Z980 20),(R (R Z5711 u50 50) u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2052 u48 48),Z6785,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3254,(R (R (R Z4884 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5212 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1447,Z5988,Z1447,Z1447⟩,⟨Z2344,(R Z7051 u116 116),Z2344,Z2344⟩,Z3591⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5439 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R Z6288 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2732,(R Z7466 u116 116),Z2732,Z2732⟩,Z3830⟩,⟨⟨Z693,(R (R Z5570 u48 48) u112 112),Z693,Z693⟩,⟨Z1845,Z6588,Z1845,Z1845⟩,⟨(R u57 Z3033 57),(R Z7792 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4734 u22 22) u76 76)⟩,⟨⟨Z1105,(R Z5752 u102 102),Z1105,Z1105⟩,⟨(R Z2131 u107 107),(R Z6841 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3351,(R (R (R Z4930 u22 22) u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u22 22),(R (R Z5247 u22 22) u102 102),(R (R Z268 u2 2) u22 22),(R (R Z268 u2 2) u22 22)⟩,⟨(R u126 Z1535 126),Z6044,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2412,(R Z7105 u116 116),Z2412,Z2412⟩,Z3632⟩,⟨⟨Z553,(R Z5476 u107 107),Z553,Z553⟩,⟨(R (R Z1735 u2 2) u50 50),Z6404,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R Z2848 u56 56),(R Z7591 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3874⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5611 u50 50),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1873,Z6692,Z1873,Z1873⟩,(R (R Z3119 u116 116) u128 128),(R (R (R Z4780 u22 22) u76 76) u117 117)⟩,⟨⟨(R u7 Z1146 7),(R Z5785 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,Z6875,Z2183,Z2183⟩,Z3390,(R Z4968 u102 102)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5273 u22 22) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1578 u15 15),(R Z6132 u28 28),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2592,(R Z7200 u116 116),Z2592,Z2592⟩,Z3689⟩,⟨⟨(R Z621 u15 15),(R Z5504 u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1789,Z6468,Z1789,Z1789⟩,⟨(R u57 Z2943 57),(R Z7683 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4231 u22 22) u50 50)⟩,⟨⟨(R u65 Z854 65),Z5652,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6743,Z1931,Z1931⟩,(R u126 Z3199 126),(R (R (R (R Z4852 u48 48) u76 76) u102 102) u112 112)⟩,⟨⟨(R u121 Z1279 121),(R (R (R Z5817 u48 48) u50 50) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z6897,Z2250,Z2250⟩,Z3445,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5040 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1388,(R (R Z5852 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2308,(R Z6992 u28 28),Z2308,Z2308⟩,Z3545⟩,⟨⟨Z436,(R (R Z5309 u22 22) u117 117),Z436,Z436⟩,⟨Z1640,Z6232,Z1640,Z1640⟩,⟨(R Z2661 u116 116),(R Z7359 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3741⟩,⟨⟨(R Z677 u30 30),(R (R Z5553 u50 50) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1829,(R Z6550 u28 28),Z1829,Z1829⟩,⟨(R u121 Z2964 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4623 u48 48) u112 112)⟩,⟨⟨(R u20 Z989 20),(R (R Z5726 u50 50) u102 102),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),Z6790,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩,(R Z3261 u128 128),(R (R Z4889 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5216 u22 22) u50 50),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1464,Z6000,Z1464,Z1464⟩,⟨Z2348,Z7064,Z2348,Z2348⟩,Z3596⟩,⟨⟨Z497,(R Z5454 u102 102),Z497,Z497⟩,⟨(R u65 Z1692 65),Z6308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2741,(R Z7477 u116 116),Z2741,Z2741⟩,Z3841⟩,⟨⟨Z700,(R Z5577 u117 117),Z700,Z700⟩,⟨Z1851,Z6632,Z1851,Z1851⟩,⟨(R u121 Z3048 121),Z7808,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4743 u76 76)⟩,⟨⟨(R Z1123 u82 82),(R (R Z5757 u107 107) u117 117),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R Z2157 u58 58),(R (R Z6846 u28 28) u116 116),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3359,(R Z4935 u22 22)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5258 u22 22) u102 102),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u126 Z1546 126),(R Z6062 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z7128 u28 28),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3641⟩,⟨⟨Z561,Z5483,Z561,Z561⟩,⟨Z1746,Z6416,Z1746,Z1746⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z7595 u28 28) u116 116),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3878⟩,⟨⟨Z758,(R (R Z5621 u107 107) u117 117),Z758,Z758⟩,⟨Z1888,(R Z6712 u116 116),Z1888,Z1888⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4807 u50 50) u76 76)⟩,⟨⟨(R u20 Z1187 20),(R (R Z5792 u107 107) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2188,(R Z6881 u116 116),Z2188,Z2188⟩,Z3417,(R Z4973 u50 50)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R (R Z5281 u22 22) u107 107) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1583,Z6160,Z1583,Z1583⟩,⟨(R Z2611 u82 82),Z7223,(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3696⟩,⟨⟨(R u79 Z629 79),(R Z5512 u107 107),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6484,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7728 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4393 u48 48) u112 112)⟩,⟨⟨(R Z943 u17 17),(R (R Z5665 u48 48) u112 112),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u7 Z1981 7),Z6749,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3207 126),(R (R (R Z4861 u48 48) u76 76) u112 112)⟩,⟨⟨Z1341,(R (R Z5822 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2257,Z6905,Z2257,Z2257⟩,Z3454,(R (R Z5006 u50 50) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5047 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1392,(R Z5871 u117 117),Z1392,Z1392⟩,⟨Z2318,Z7003,Z2318,Z2318⟩,Z3564⟩,⟨⟨(R u26 Z456 26),(R Z5425 u50 50),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1654 u128 128),Z6252,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2665,(R Z7413 u28 28),Z2665,Z2665⟩,Z3769⟩,⟨⟨Z683,(R Z5560 u50 50),Z683,Z683⟩,⟨Z1833,(R Z6556 u28 28),Z1833,Z1833⟩,⟨(R u57 Z3019 57),(R Z7759 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4651 u48 48) u50 50) u112 112)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R (R (R Z5732 u48 48) u50 50) u102 102) u112 112),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u57 Z2095 57),Z6811,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3320,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5227 u22 22),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R Z1472 u30 30),Z6014,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2365 62),Z7075,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3610⟩,⟨⟨(R Z518 u15 15),(R Z5462 u102 102),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u65 Z1700 65),Z6316,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2780 62),(R Z7568 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3860⟩,⟨⟨Z704,(R Z5587 u102 102),Z704,Z704⟩,⟨Z1859,Z6652,Z1859,Z1859⟩,⟨(R Z3069 u107 107),(R Z7815 u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R Z1127 u82 82),(R (R (R Z5768 u48 48) u50 50) u112 112),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2163,Z6859,Z2163,Z2163⟩,Z3376,(R Z4955 u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R Z5262 u22 22) u50 50) u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1557,Z6092,Z1557,Z1557⟩,⟨(R u57 Z2518 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨(R Z571 u28 28),(R (R Z5489 u48 48) u112 112),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1758,Z6432,Z1758,Z1758⟩,⟨(R u120 Z2920 120),Z7615,(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z3882⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R (R Z5632 u48 48) u50 50) u112 112),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6725,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4822 u76 76) u117 117)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z5797 u48 48) u107 107) u112 112),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,Z3425,Z4983⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5290 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u79 Z1591 79),Z6184,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2620,(R (R Z7255 u28 28) u116 116),Z2620,Z2620⟩,Z3715⟩,⟨⟨(R u79 Z637 79),(R Z5517 u117 117),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6500,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2952 121),(R Z7736 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4419⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5687 u48 48) u50 50) u112 112),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),Z6757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3211,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112)⟩,⟨⟨(R Z1364 u28 28),Z5831,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2268 u48 48),(R Z6922 u28 28),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3470,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z5208 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5968,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2325,Z7038,Z2325,Z2325⟩,Z3570⟩,⟨⟨Z484,Z5435,Z484,Z484⟩,⟨(R Z1658 u128 128),Z6268,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2722,(R Z7449 u28 28),Z2722,Z2722⟩,Z3806⟩,⟨⟨Z689,Z5565,Z689,Z689⟩,⟨Z1837,Z6572,Z1837,Z1837⟩,⟨(R u57 Z3029 57),(R Z7765 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4669 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z5737 u48 48) u102 102) u112 112),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2117 121),Z6832,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3328,(R (R Z4926 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5239 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1497,Z6028,Z1497,Z1497⟩,⟨(R u126 Z2384 126),Z7096,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3615⟩,⟨⟨Z547,Z5468,Z547,Z547⟩,⟨Z1706,Z6336,Z1706,Z1706⟩,⟨Z2825,(R Z7586 u116 116),Z2825,Z2825⟩,Z3864⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5603 u102 102),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1868 u116 116),(R Z6668 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7828 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4774 u22 22) u76 76)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5773 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,Z6865,Z2173,Z2173⟩,Z3384,Z4961⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5268 u22 22) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1566,Z6112,Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R Z7168 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3658⟩,⟨⟨Z606,(R (R Z5495 u50 50) u117 117),Z606,Z606⟩,⟨Z1765,Z6452,Z1765,Z1765⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7629,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z5637 u48 48) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6735,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u62 Z3191 62),(R Z4836 u76 76)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z5803 u50 50) u107 107) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,Z3437,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R (R Z5296 u22 22) u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1601 u87 87),Z6200,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2651,Z7300,Z2651,Z2651⟩,Z3722⟩,⟨⟨(R Z650 u69 69),(R Z5534 u102 102),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1821,Z6524,Z1821,Z1821⟩,⟨(R u121 Z2956 121),(R Z7740 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4473⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R (R Z5692 u48 48) u112 112),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u7 Z1996 7),Z6764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3231,(R (R Z4877 u50 50) u76 76)⟩,⟨⟨Z1372,(R (R (R (R Z5839 u48 48) u50 50) u112 112) u117 117),Z1372,Z1372⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6933,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3501,(R Z5024 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24558 ok24558)
