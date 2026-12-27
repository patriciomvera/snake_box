import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s26131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228357160) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 119858982109238) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 8191020976244990836744) (lf 6376005711) (lf 6376005711)) (lf 3211543)) (node (node (lf 13490069641) (lf 126458468204646) (lf 13490069641) (lf 13490069641)) (node (lf 35737416605737) (lf 125359359688804) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410617757850) (lf 666609712812425228) (lf 120410617757850) (lf 120410617757850)) (lf 3490121)) (node (node (lf 10134659219) (lf 14630436904) (lf 10134659219) (lf 10134659219)) (node (lf 12819259547) (lf 1103463281961631756) (lf 12819259547) (lf 12819259547)) (node (lf 131407143297191) (lf 8191102048734865047574) (lf 131407143297191) (lf 131407143297191)) (lf 15033491467)) (node (node (lf 6375612447) (lf 100061329932340) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 134702523793446) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114800375) (lf 891813892429758502) (lf 17114800375) (lf 17114800375)) (lf 1026920779659116598))) (node (node (node (lf 1597573) (lf 105563585773620) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1035944475413495872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 74772159660040) (lf 1728595) (lf 1728595)) (lf 3309861)) (node (node (lf 774698310208405636) (lf 136349911810154) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 136354072559702) (lf 3557187603) (lf 3557187603)) (node (lf 15101313240) (lf 7305604284502109274124) (lf 15101313240) (lf 15101313240)) (lf 3514795)) (node (node (lf 954848892909928580) (lf 1144039658134208552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216672799) (lf 1103473178103300116) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676909) (lf 765696604417376282) (lf 15906676909) (lf 15906676909)) (lf 139648446849150)) (node (node (lf 1297071879269629968) (lf 1117002666804314164) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 98531217821735768226848774) (lf 1103492971191943216) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941693) (lf 972878686393663536) (lf 1941693) (lf 1941693)) (lf 109960223178824))) (node (node (node (lf 1409392645) (lf 1035927980323160118) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 1026926275271098432) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775721031) (lf 765686708812726280) (lf 52232775721031) (lf 52232775721031)) (lf 3375405)) (node (node (lf 1302667) (lf 14227505192) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 136354476015736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876069) (lf 1071933684510752780) (lf 1876069) (lf 1876069)) (lf 3244399)) (node (node (lf 12416376969) (lf 8412535047308448284716) (lf 12416376969) (lf 12416376969)) (node (lf 175926222913568) (lf 1103489670912180246) (lf 175926222913568) (lf 175926222913568)) (node (lf 1941681) (lf 6494001601647080685604) (lf 1941681) (lf 1941681)) (lf 126453166161960)) (node (node (lf 1351717) (lf 126458467762228) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1103492972534120516) (lf 48933166948361) (lf 48933166948361)) (node (lf 3187075) (lf 108863999836230) (lf 3187075) (lf 3187075)) (lf 15033491542))) (node (node (node (lf 1105927) (lf 1144024266984898632) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 1144034165542338632) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 8191210127429340741640) (lf 136904298930389) (lf 136904298930389)) (lf 3473719)) (node (node (lf 3288473609) (lf 123158187737128) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 1103464381204840456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029808136231) (lf 891794095449096212) (lf 61029808136231) (lf 61029808136231)) (lf 3539321)) (node (node (lf 10671595675) (lf 123156845740076) (lf 10671595675) (lf 10671595675)) (node (lf 14161584323) (lf 134704670638112) (lf 14161584323) (lf 14161584323)) (node (lf 1728691) (lf 1071957877390688292) (lf 1728691) (lf 1728691)) (lf 109960223064116)) (node (node (lf 125355869642884) (lf 981894682143948854) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263322349706) (lf 5534653800828964536328) (lf 113263322349706) (lf 113263322349706)) (node (lf 3195149) (lf 972885277557784644) (lf 3195149) (lf 3195149)) (lf 1035953267681312868)))) (node (node (node (node (lf 548869) (lf 136349911810088) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 123157516992566) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 6124994647185017716744) (lf 7449731147) (lf 7449731147)) (lf 3326231)) (node (node (lf 352267) (lf 125359359230052) (lf 352267) (lf 352267)) (node (lf 11215908654132681342992) (lf 1035953272848695396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123710025195727) (lf 6493920523659648335884) (lf 123710025195727) (lf 123710025195727)) (lf 3211601)) (node (node (lf 12013723795) (lf 15034171432) (lf 12013723795) (lf 12013723795)) (node (lf 104466222497946) (lf 1103473177566429196) (lf 104466222497946) (lf 104466222497946)) (node (lf 2040039) (lf 101165136740374) (lf 2040039) (lf 2040039)) (lf 10469408779)) (node (node (lf 4228112407) (lf 1144014369366392884) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 134701315129382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114783927) (lf 999900283486847014) (lf 17114783927) (lf 17114783927)) (lf 900825483422728203))) (node (node (node (lf 1204363) (lf 15033663540) (lf 1204363) (lf 1204363)) (node (lf 11068262641749675245580) (lf 119859653034048) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 828752500516749320) (lf 14698586323) (lf 14698586323)) (lf 3260711)) (node (node (lf 647185) (lf 864785690750451752) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 15033253974) (lf 12282388627) (lf 12282388627)) (node (lf 1843416) (lf 6272631652368769122316) (lf 1843416) (lf 1843416)) (lf 3457381)) (node (node (lf 10256632915856606773254) (lf 900814488306352172) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117047) (lf 1103489670777962516) (lf 140200686117047) (lf 140200686117047)) (node (lf 61030076833839) (lf 101166210138144) (lf 61030076833839) (lf 61030076833839)) (lf 100059182333963)) (node (node (lf 2886000675) (lf 15034122292) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 134702926594110) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1720444884563640414) (lf 7969885249331675054128) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 109960491778120))) (node (node (node (lf 4630814725) (lf 900825489059938368) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 123159531028552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 47834326425623) (lf 792708306576998408) (lf 47834326425623) (lf 47834326425623)) (lf 3522861)) (node (node (lf 1433735) (lf 125351036878888) (lf 1433735) (lf 1433735)) (node (lf 101717107957911) (lf 1144039664308437092) (lf 101717107957911) (lf 101717107957911)) (node (lf 1603336999258325028) (lf 81369229426708) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023)) (node (node (lf 14563844233) (lf 954873083708637228) (lf 14563844233) (lf 14563844233)) (node (lf 869299194305118384) (lf 1103503964563554326) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 811059) (lf 7969741127546529169444) (lf 811059) (lf 811059)) (lf 139646432772107)) (node (node (lf 55528894308389) (lf 126458870415412) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 134703462613062) (lf 13490512069) (lf 13490512069)) (node (lf 3285391) (lf 111063023091786) (lf 3285391) (lf 3285391)) (lf 139647037456470))) (node (node (node (lf 581639) (lf 125358553923684) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 9150611991234194735176) (lf 11879702699) (lf 11879702699)) (node (lf 16711885013) (lf 8191237149027105013768) (lf 16711885013) (lf 16711885013)) (lf 3375425)) (node (node (lf 5436219409) (lf 116561654906920) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 1103473177297993736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108203214782563297027211302) (lf 972858889278717972) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359103)) (node (node (lf 8043492070650799079562) (lf 1035947772606201900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 1103475378200330276) (lf 15235342531) (lf 15235342531)) (node (lf 2007253) (lf 882795692287361060) (lf 2007253) (lf 2007253)) (lf 14630158347)) (node (node (lf 30239724216359) (lf 123159530881078) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436432453) (lf 7231754255613330292744) (lf 5436432453) (lf 5436432453)) (node (lf 3162383) (lf 972886377069412422) (lf 3162383) (lf 3162383)) (lf 1144039658134208523)))) (node (node (node (node (lf 286739) (lf 116559776546860) (lf 286739) (lf 286739)) (node (lf 1333088032240467976) (lf 9371972910223507357750) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13893198023) (lf 675614716265152520) (lf 13893198023) (lf 13893198023)) (lf 3277083)) (node (node (lf 1400971) (lf 139653010391166) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 126458065141862) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202833862815) (lf 7305577262904345001996) (lf 140202833862815) (lf 140202833862815)) (lf 3277139)) (node (node (lf 7748434236364146507923) (lf 125359358771240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548461) (lf 1103492968776024076) (lf 1548461) (lf 1548461)) (node (lf 2040009) (lf 882787995705966614) (lf 2040009) (lf 2040009)) (lf 14631010443)) (node (node (lf 12819095707) (lf 119859652853812) (lf 12819095707) (lf 12819095707)) (node (lf 47833655337027) (lf 134702523826218) (lf 47833655337027) (lf 47833655337027)) (node (lf 25233924214) (lf 882796791798988838) (lf 25233924214) (lf 25233924214)) (lf 1026926277217255488))) (node (node (node (lf 1597587) (lf 136349911810100) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 1116998268757917760) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 7969732104954111623176) (lf 14698569875) (lf 14698569875)) (lf 3457321)) (node (node (lf 647199) (lf 123156845396008) (lf 647199) (lf 647199)) (node (lf 169328347856916) (lf 1117018059967332438) (lf 169328347856916) (lf 169328347856916)) (node (lf 6778806339) (lf 747674509326467084) (lf 6778806339) (lf 6778806339)) (lf 3424615)) (node (node (lf 10671546515) (lf 123156845461548) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 1103500665894404116) (lf 17114325151) (lf 17114325151)) (node (lf 13503516619794991923246) (lf 108863999754272) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 14228185128)) (node (node (lf 12013838499) (lf 136353669906484) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 16443179088) (lf 44535120453701) (lf 44535120453701)) (node (lf 140204310388927) (lf 104465953325118) (lf 140204310388927) (lf 140204310388927)) (lf 15034122251))) (node (node (node (lf 13221568645) (lf 1026926278626541632) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 123158724788296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151174) (lf 101164197216264) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375413)) (node (node (lf 1695919) (lf 116560446799912) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 1117018066946818148) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789605) (lf 7305658332095684329492) (lf 15369789605) (lf 15369789605)) (lf 3506547)) (node (node (lf 118757323341960) (lf 9371846803936382615596) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115490054320) (lf 134702523695130) (lf 106115490054320) (lf 106115490054320)) (node (lf 2007267) (lf 7305703376888051138596) (lf 2007267) (lf 2007267)) (lf 1026915279751708683)) (node (node (lf 88255274378863047984037892) (lf 1035953265466703924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512009) (lf 1103512764146368586) (lf 13490512009) (lf 13490512009)) (node (lf 3547567) (lf 7305793463174249873470) (lf 3547567) (lf 3547567)) (lf 136354072559627))) (node (node (node (lf 1630343) (lf 139652205084798) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 126458065109078) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454554312) (lf 8191246156226359771144) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3547567)) (node (node (lf 96766755176584) (lf 1117002666804314152) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622839) (lf 1103486371437723656) (lf 16711622839) (lf 16711622839)) (node (lf 16577847527) (lf 6125057705276382412822) (lf 16577847527) (lf 16577847527)) (lf 3473791)) (node (node (lf 86321998758028) (lf 123156845903916) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 1103489671851704356) (lf 1613893) (lf 1613893)) (node (lf 8121147479) (lf 8191327236412815376420) (lf 8121147479) (lf 8121147479)) (lf 126452897726516)) (node (node (lf 56628540203047) (lf 1117009268035223606) (lf 56628540203047) (lf 56628540203047)) (node (lf 614413) (lf 6051198663690790535176) (lf 614413) (lf 614413)) (node (lf 3293455) (lf 999917870841004112) (lf 3293455) (lf 3293455)) (lf 1144040757645852683)))) (node (node (node (node (lf 1106053) (lf 1035922482765021228) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1008916280579260480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 693629114774667272) (lf 16040714439) (lf 16040714439)) (lf 3244321)) (node (node (lf 95118293082253) (lf 1144039660147687524) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 1144050659022061688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008928926708908190) (lf 8191020978444014092300) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277145)) (node (node (lf 14295408787) (lf 139653010145320) (lf 14295408787) (lf 14295408787)) (node (lf 12684992669) (lf 1103512759985618956) (lf 12684992669) (lf 12684992669)) (node (lf 1630363545429098538) (lf 972859988790345750) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 125354795688036)) (node (node (lf 14966841503) (lf 109956934729780) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1103512761998884906) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711884985) (lf 999890383050244134) (lf 16711884985) (lf 16711884985)) (lf 1116998269764829248))) (node (node (node (lf 872488965) (lf 100066027814966) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1026943873228505152) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070630109380) (lf 747672310303211528) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244331)) (node (node (lf 1187975) (lf 1144008871808172072) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 136347495776342) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789603) (lf 101164465651724) (lf 15369789603) (lf 15369789603)) (lf 3441003)) (node (node (lf 819742003734659206) (lf 954863188103839788) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 1103473178237517846) (lf 1581121) (lf 1581121)) (node (lf 17114718383) (lf 107757508788256) (lf 17114718383) (lf 17114718383)) (lf 125351036780551)) (node (node (lf 15235080355) (lf 125351037157428) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 134702925742142) (lf 44535120453641) (lf 44535120453641)) (node (lf 140204243271870) (lf 107764488208452) (lf 140204243271870) (lf 140204243271870)) (lf 126458065379430))) (node (node (node (lf 11074183301) (lf 119860190478408) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 1117002666804428872) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882121) (lf 7231979435594699227144) (lf 66526426882121) (lf 66526426882121)) (lf 3522869)) (node (node (lf 2214731789) (lf 100062672109608) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 136354475212906) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003074083391570215076) (lf 101165002522644) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424633)) (node (node (lf 118759605043336) (lf 1026937274816561196) (lf 118759605043336) (lf 118759605043336)) (node (lf 5570601027) (lf 16443179040) (lf 5570601027) (lf 5570601027)) (node (lf 2023635) (lf 891813892295540772) (lf 2023635) (lf 2023635)) (lf 1116987274916986924)) (node (node (lf 125355869642914) (lf 981890284097372214) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270217) (lf 1103503968992739416) (lf 14564270217) (lf 14564270217)) (node (lf 3260681) (lf 972881979022901310) (lf 3260681) (lf 3260681)) (lf 126458870415371))) (node (node (node (lf 9740205138888510980100) (lf 136349911810134) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 15034171604) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 8191327221019652587528) (lf 120410684874907) (lf 120410684874907)) (lf 3260743)) (node (node (lf 3422724115) (lf 125358553464872) (lf 3422724115) (lf 3422724115)) (node (lf 12819341467) (lf 134699301863432) (lf 12819341467) (lf 12819341467)) (node (lf 16577781927) (lf 738672807629848598) (lf 16577781927) (lf 16577781927)) (lf 105562176487435)) (node (node (lf 1302559) (lf 1026915280154820652) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 1103500666968145956) (lf 117111478853827) (lf 117111478853827)) (node (lf 8523800631) (lf 792724799251415078) (lf 8523800631) (lf 8523800631)) (lf 864791193073483830)) (node (node (lf 88859811120685952352403462) (lf 1026920777310191670) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565261) (lf 7231790284410349322248) (lf 565261) (lf 565261)) (lf 3227925) (lf 10469408808))))) (node (node (node (node (node (lf 90117) (lf 14631010344) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 1144034164334379062) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 8781316786604770230280) (lf 7449747535) (lf 7449747535)) (lf 3227927)) (node (node (lf 900799099506311300) (lf 14631010410) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416605713) (lf 15034122346) (lf 35737416605713) (lf 35737416605713)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 10403094675) (lf 15033090088) (lf 10403094675) (lf 10403094675)) (node (lf 12819194011) (lf 1103464381473275916) (lf 12819194011) (lf 12819194011)) (node (lf 9076870067985174806694) (lf 7305703369191469744150) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10469310475)) (node (node (lf 2080595991) (lf 119858981683252) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276696404162) (lf 1103489671985922086) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16712130791) (lf 909828290939273254) (lf 16712130791) (lf 16712130791)) (lf 1026920777309929483))) (node (node (node (lf 1204359) (lf 109961632350260) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 116561118314560) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 972852292208558088) (lf 5839151171) (lf 5839151171)) (lf 3162407)) (node (node (lf 774704907278172292) (lf 139648446742634) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691405347) (lf 139652607492182) (lf 3691405347) (lf 3691405347)) (node (lf 15101313240) (lf 8781343810401557757964) (lf 15101313240) (lf 15101313240)) (lf 3375461)) (node (node (lf 1237015) (lf 136347495776296) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608588390430) (lf 1103475377126588436) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1957999) (lf 101166075904032) (lf 1957999) (lf 1957999)) (lf 94560953106443)) (node (node (lf 1335331) (lf 1144024264971190324) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 134701986218032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16376496316) (lf 7305793455477668479024) (lf 16376496316) (lf 16376496316)) (lf 123158725189704))) (node (node (node (lf 2483134469) (lf 100066027978806) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 9371972915721065496640) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775720983) (lf 828759097586614280) (lf 52232775720983) (lf 52232775720983)) (lf 3391789)) (node (node (lf 1433739) (lf 5771788328) (lf 1433739) (lf 1433739)) (node (lf 11437512780695877238806) (lf 139653010899070) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 55531981545509) (lf 7305586274501646270484) (lf 55531981545509) (lf 55531981545509)) (lf 3285391)) (node (node (lf 14563860617) (lf 954868685662060588) (lf 14563860617) (lf 14563860617)) (node (lf 106115691421881) (lf 1103490770423824406) (lf 106115691421881) (lf 106115691421881)) (node (lf 15973843120) (lf 828753601907441700) (lf 15973843120) (lf 15973843120)) (lf 9329000488)) (node (node (lf 55528894275619) (lf 14630600756) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852041) (lf 134703328395332) (lf 48933703852041) (lf 48933703852041)) (node (lf 3195139) (lf 972886383511928902) (lf 3195139) (lf 3195139)) (lf 126452897726550))) (node (node (node (lf 73735) (lf 14228357206) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 1026943873765376072) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 7305793433487435923464) (lf 15101272277) (lf 15101272277)) (lf 3522871)) (node (node (lf 5435957257) (lf 1026926274868150312) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 1103466580228128776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400242012121219142) (lf 7969885233938512265236) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3187075)) (node (node (lf 14698127515) (lf 1026915279752052780) (lf 14698127515) (lf 14698127515)) (node (lf 15235326147) (lf 134705073340448) (lf 15235326147) (lf 15235326147)) (node (lf 1108019663920054450) (lf 7305766427282834440228) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 109955995041803)) (node (node (lf 1368103) (lf 1008916279908171830) (lf 1368103) (lf 1368103)) (node (lf 119860593516682) (lf 6051162634893771505672) (lf 119860593516682) (lf 119860593516682)) (node (lf 3244301) (lf 999906875724660804) (lf 3244301) (lf 3244301)) (lf 1035953265466703883)))) (node (node (node (node (lf 155659) (lf 139648446742568) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 1117015865104990262) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 6493929528659879837704) (lf 6375989319) (lf 6375989319)) (lf 3162395)) (node (node (lf 614411) (lf 126458870857830) (lf 614411) (lf 614411)) (node (lf 11215908654132681310224) (lf 125358553514084) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 140202833862875) (lf 828743704692031500) (lf 140202833862875) (lf 140202833862875)) (lf 3244369)) (node (node (lf 14161207443) (lf 125358956118056) (lf 14161207443) (lf 14161207443)) (node (lf 103366039781530) (lf 134702523580428) (lf 103366039781530) (lf 103366039781530)) (node (lf 1892553) (lf 999900282413105174) (lf 1892553) (lf 1892553)) (lf 105563585773579)) (node (node (lf 6375596055) (lf 900825483422728244) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 1103500667102363686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781943) (lf 1071957877524906022) (lf 16577781943) (lf 16577781943)) (lf 116561117970439))) (node (node (node (lf 1335435) (lf 125354795368500) (lf 1335435) (lf 1335435)) (node (lf 1351106279510458404) (lf 123158187917376) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916739) (lf 7231862342004387381256) (lf 14295916739) (lf 14295916739)) (lf 3309863)) (node (node (lf 385035) (lf 900814488306286632) (lf 385035) (lf 385035)) (node (lf 1466531) (lf 136354475212886) (lf 1466531) (lf 1466531)) (node (lf 1859683) (lf 828752500785184780) (lf 1859683) (lf 1859683)) (lf 3539301)) (node (node (lf 10256777031044682629126) (lf 116559775694892) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200686117023) (lf 1103490770289606676) (lf 140200686117023) (lf 140200686117023)) (node (lf 69826438324303) (lf 891803990382395424) (lf 69826438324303) (lf 69826438324303)) (lf 105562176487464)) (node (node (lf 6644097059) (lf 125358553464884) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177416278150) (lf 134703329247300) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1720444884563640382) (lf 972874282441506864) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1117002667811340360))) (node (node (node (lf 9463472261) (lf 116561118724160) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1026937276695609416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 7969786148149640167432) (lf 52232641372183) (lf 52232641372183)) (lf 3178801)) (node (node (lf 1695879) (lf 126450682724392) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 1144040763820064870) (lf 105015777091751) (lf 105015777091751)) (node (lf 1603336999258325028) (lf 7305649324896429572116) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 14564139157) (lf 981894681472860204) (lf 14564139157) (lf 14564139157)) (node (lf 106115624304824) (lf 1103512760656707606) (lf 106115624304824) (lf 106115624304824)) (node (lf 679987) (lf 7231889378995314442276) (lf 679987) (lf 679987)) (lf 900814492534374444)) (node (node (lf 29140078338053) (lf 15033253940) (lf 29140078338053) (lf 29140078338053)) (node (lf 110514274869385) (lf 1103500669249847366) (lf 110514274869385) (lf 110514274869385)) (node (lf 3318163) (lf 118759604551760) (lf 3318163) (lf 3318163)) (lf 125358956118027))) (node (node (node (lf 1122439) (lf 126458065551462) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 1144024264971468872) (lf 11879702695) (lf 11879702695)) (node (lf 15101272265) (lf 8781532959386884407304) (lf 15101272265) (lf 15101272265)) (lf 3408193)) (node (node (lf 9731940489) (lf 109956934729768) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1103475376321282056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911075) (lf 693636811356061718) (lf 16040911075) (lf 16040911075)) (lf 3383707)) (node (node (lf 86322065875085) (lf 119858311020588) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1103478676735262756) (lf 14161633475) (lf 14161633475)) (node (lf 2023543) (lf 891802891542118436) (lf 2023543) (lf 2023543)) (lf 15033491508)) (node (node (lf 56628003282983) (lf 1026937275487649846) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436432397) (lf 630578719991365640) (lf 5436432397) (lf 5436432397)) (node (lf 3211535) (lf 999907975236288582) (lf 3211535) (lf 3211535)) (lf 126450951569419)))) (node (node (node (node (lf 548883) (lf 119858311430188) (lf 548883) (lf 548883)) (node (lf 1333091880732491784) (lf 9371981917422762115126) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972619) (lf 7969669054559328321544) (lf 14966972619) (lf 14966972619)) (lf 3326235)) (node (node (lf 1663115) (lf 1035953269090599012) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 1117019165653139558) (lf 12953460909) (lf 12953460909)) (node (lf 140202699612367) (lf 7453151215494289850380) (lf 140202699612367) (lf 140202699612367)) (lf 3359063)) (node (node (lf 1220629) (lf 126458870415400) (lf 1220629) (lf 1220629)) (node (lf 1548445) (lf 134699570298892) (lf 1548445) (lf 1548445)) (node (lf 136354878750920) (lf 891795194960723990) (lf 136354878750920) (lf 136354878750920)) (lf 15033663623)) (node (node (lf 14966579355) (lf 1026926274868150324) (lf 14966579355) (lf 14966579355)) (node (lf 56629748359235) (lf 1103490771766001706) (lf 56629748359235) (lf 56629748359235)) (node (lf 206716307161176) (lf 891803991053746214) (lf 206716307161176) (lf 206716307161176)) (lf 1026926274868150283))) (node (node (node (lf 1597603) (lf 139648446742580) (lf 1597603) (lf 1597603)) (node (lf 103915728511147) (lf 123159933616192) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530389) (lf 828753600028393480) (lf 119311307530389) (lf 119311307530389)) (lf 3522857)) (node (node (lf 647215) (lf 1035922479140667432) (lf 647215) (lf 647215)) (node (lf 1387137825643986964) (lf 1144039658134208598) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181492323) (lf 828759097855049740) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 12282159251) (lf 1035922479140732972) (lf 12282159251) (lf 12282159251)) (node (lf 140200551833775) (lf 1103512760522489876) (lf 140200551833775) (lf 140200551833775)) (node (lf 13503584176538181550126) (lf 12348686368) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 14227406859)) (node (node (lf 15235063971) (lf 139652204838964) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 134704671424600) (lf 48933166964805) (lf 48933166964805)) (node (lf 140204310257855) (lf 972881985465417790) (lf 140204310257855) (lf 140204310257855)) (lf 15034122379))) (node (node (node (lf 10000375941) (lf 1035933477881299008) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1026930672914841672) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 972878683709308936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391797)) (node (node (lf 7600842271574581133446) (lf 119858981683240) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 1144039664711090276) (lf 135802102669463) (lf 135802102669463)) (node (lf 15906676933) (lf 747678907372978196) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 118759605059732) (lf 116559775973420) (lf 118759605059732) (lf 118759605059732)) (node (lf 1597507) (lf 134701180551200) (lf 1597507) (lf 1597507)) (node (lf 2007251) (lf 792723699739787300) (lf 2007251) (lf 2007251)) (lf 1035922479140667403)) (node (node (lf 125905692565667) (lf 1117018059967332404) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270277) (lf 134704670638160) (lf 14564270277) (lf 14564270277)) (node (lf 3178761) (lf 882809985938522174) (lf 3178761) (lf 3178761)) (lf 125359359058020))) (node (node (node (lf 1122313) (lf 14631010390) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 14227947606) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066955) (lf 972852292208951304) (lf 122610245066955) (lf 122610245066955)) (lf 3162439)) (node (node (lf 1204243) (lf 1144024264971190312) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 1103489669972656136) (lf 16711688377) (lf 16711688377)) (node (lf 16040911047) (lf 6493992586751244533782) (lf 16040911047) (lf 16040911047)) (lf 3539327)) (node (node (lf 103364630364308) (lf 1117015864433901612) (lf 103364630364308) (lf 103364630364308)) (node (lf 55530236715075) (lf 1103490771363348516) (lf 55530236715075) (lf 55530236715075)) (node (lf 8121147447) (lf 828755801064947750) (lf 8121147447) (lf 8121147447)) (lf 7113965579)) (node (node (lf 88858040197222780681601030) (lf 1144030865799495734) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 663621) (lf 6124985639985762959368) (lf 663621) (lf 663621)) (node (lf 3326223) (lf 1071975465952673872) (lf 3326223) (lf 3326223)) (lf 136347495776267)))) (node (node (node (node (lf 1138821) (lf 94568469839916) (lf 1138821) (lf 1138821)) (node (lf 10994736874783047434250) (lf 116561118150720) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040845519) (lf 101164196823048) (lf 16040845519) (lf 16040845519)) (lf 3277089)) (node (node (lf 95118293049477) (lf 126454307045478) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 15034171478) (lf 1466419) (lf 1466419)) (node (lf 1144037465621479582) (lf 8781316788803793485836) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162463)) (node (node (lf 117108525670547) (lf 1035953265466703912) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 1103464382010146836) (lf 1564735) (lf 1564735)) (node (lf 1630361895557480490) (lf 828752501724708890) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126454307012619)) (node (node (lf 1297071879269629968) (lf 119860189790260) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 56630687948871) (lf 134702523875376) (lf 56630687948871) (lf 56630687948871)) (node (lf 1121531563521802424) (lf 8191327237512327004198) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1116998268757737483))) (node (node (node (lf 1409359877) (lf 119858982518838) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059277) (lf 1117015865776078912) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098997070630109332) (lf 7969741112153366380552) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260715)) (node (node (lf 1302673) (lf 100059182432296) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 1144050653250650198) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 855760900383555596) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 10134659209) (lf 819749695953223724) (lf 10134659209) (lf 10134659209)) (node (lf 35738356162593) (lf 1103475377260806166) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144045712428351662) (lf 108857020432416) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 125351036780555)) (node (node (lf 12013887651) (lf 126450683002932) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1103500668712976446) (lf 48933166964745) (lf 48933166964745)) (node (lf 140204243140798) (lf 972885284000301124) (lf 140204243140798) (lf 140204243140798)) (lf 14227947531))) (node (node (node (lf 13221666949) (lf 123158725361736) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 1144024264971305032) (lf 7449485359) (lf 7449485359)) (node (lf 189121973370952) (lf 7305766411889671651336) (lf 189121973370952) (lf 189121973370952)) (lf 3359031)) (node (node (lf 3288473613) (lf 116561117970472) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 9372063008604333998182) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 1270031589404983306) (lf 116559776137260) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 5033746499) (lf 134702925594656) (lf 5033746499) (lf 5033746499)) (node (lf 2023603) (lf 909828290805055524) (lf 2023603) (lf 2023603)) (lf 100064618266676)) (node (node (lf 1026915284114751620) (lf 8412580088802280210486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972888033719779464) (lf 1103512765085892696) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3293449) (lf 891820483728162884) (lf 3293449) (lf 3293449)) (lf 15033253899))) (node (node (node (lf 79791760605864921497911300) (lf 139648446742614) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 125358957035620) (lf 16040583343) (lf 16040583343)) (node (lf 122060489244874) (lf 8781623031379431981064) (lf 122060489244874) (lf 122060489244874)) (lf 3293511)) (node (node (lf 5570207763) (lf 126458065109032) (lf 5570207763) (lf 5570207763)) (node (lf 12685041819) (lf 1103500665089097736) (lf 12685041819) (lf 12685041819)) (node (lf 15503777959) (lf 828753600967917590) (lf 15503777959) (lf 15503777959)) (lf 109960223064075)) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 1103503965503078436) (lf 125907571876035) (lf 125907571876035)) (node (lf 7986798679) (lf 7969786164642314584102) (lf 7986798679) (lf 7986798679)) (lf 900819990092513334)) (node (node (lf 100617059360931) (lf 1035927976699150390) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 7305577260705321746440) (lf 1695823) (lf 1695823)) (lf 3277077) (lf 100066027552808))))) (node (node (node (node (node (lf 155653) (lf 15033663528) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 1026943872557416502) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 675614713043927048) (lf 5302214727) (lf 5302214727)) (lf 3277079)) (node (node (lf 106507) (lf 136354072854648) (lf 106507) (lf 106507)) (node (lf 91880723694654925561987088) (lf 136354475966584) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 69825364418639) (lf 6124985642184786214924) (lf 69825364418639) (lf 69825364418639)) (lf 3342667)) (node (node (lf 12013707411) (lf 125351037157416) (lf 12013707411) (lf 12013707411)) (node (lf 104466222563498) (lf 134699569905676) (lf 104466222563498) (lf 104466222563498)) (node (lf 1892581) (lf 792716003158392854) (lf 1892581) (lf 1892581)) (lf 94568469331975)) (node (node (lf 4228112411) (lf 123157516566580) (lf 4228112411) (lf 4228112411)) (node (lf 954873085387358340) (lf 1103490771497566246) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16712130743) (lf 101166210482214) (lf 16712130743) (lf 16712130743)) (lf 1035927978913873974))) (node (node (node (lf 1335431) (lf 14228357172) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1117009268706312256) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 6272631650169745866760) (lf 5839151123) (lf 5839151123)) (lf 3211559)) (node (node (lf 139275) (lf 1144050655263965304) (lf 139275) (lf 139275)) (node (lf 1499315) (lf 125359358771286) (lf 1499315) (lf 1499315)) (node (lf 1843422) (lf 891789696731185164) (lf 1843422) (lf 1843422)) (lf 3391845)) (node (node (lf 47830836371475) (lf 819749693805723692) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575607) (lf 134702523645972) (lf 12953575607) (lf 12953575607)) (node (lf 69826438324327) (lf 891802890870751264) (lf 69826438324327) (lf 69826438324327)) (lf 3489988619)) (node (node (lf 2617548835) (lf 14227783732) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 1103500667773452336) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2089087) (lf 882802289357127728) (lf 2089087) (lf 2089087)) (lf 1026930675263766600))) (node (node (node (lf 2483200005) (lf 1116992773615976502) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 1035933474525855808) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 7231916385199915925512) (lf 48934106488855) (lf 48934106488855)) (lf 3440941)) (node (node (lf 1695883) (lf 14630158376) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503480342) (lf 1035953273251348580) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 195719848542276) (lf 675621313334919188) (lf 195719848542276) (lf 195719848542276)) (lf 3309935)) (node (node (lf 14564139159) (lf 864785692227010604) (lf 14564139159) (lf 14564139159)) (node (lf 106115691389105) (lf 134700241387542) (lf 106115691389105) (lf 106115691389105)) (node (lf 974947) (lf 7305658340891777351716) (lf 974947) (lf 974947)) (lf 136347495235595)) (node (node (lf 29140078370853) (lf 139652607492148) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101460469257547055112) (lf 1103500669115629636) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3227907) (lf 999907981276201030) (lf 3227907) (lf 3227907)) (lf 136348502523990))) (node (node (node (lf 188423) (lf 14631469212) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 123158724952136) (lf 7449468967) (lf 7449468967)) (node (lf 136903762026697) (lf 882780299124572168) (lf 136903762026697) (lf 136903762026697)) (lf 3244351)) (node (node (lf 3288604689) (lf 1035933474257109032) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 134699301470216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13208400242012121219110) (lf 8781541973183208931348) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3219847)) (node (node (lf 14698143899) (lf 123159933452332) (lf 14698143899) (lf 14698143899)) (node (lf 13624729795) (lf 134706147213344) (lf 13624729795) (lf 13624729795)) (node (lf 2040053) (lf 8191210142822503530532) (lf 2040053) (lf 2040053)) (lf 14227505163)) (node (node (lf 30239321546787) (lf 9371846809433940754486) (lf 30239321546787) (lf 30239321546787)) (node (lf 119860392116362) (lf 6272523563778688778248) (lf 119860392116362) (lf 119860392116362)) (node (lf 3260685) (lf 909835981749305414) (lf 3260685) (lf 3260685)) (lf 125351439925259)))) (node (node (node (node (lf 286731) (lf 94568469397548) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 1144037462869262390) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 7231799291609604079624) (lf 7449731143) (lf 7449731143)) (lf 3195163)) (node (node (lf 1155211) (lf 15033663594) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 1117018066141511780) (lf 11879702701) (lf 11879702701)) (node (lf 123710025195679) (lf 7010429357724455305228) (lf 123710025195679) (lf 123710025195679)) (lf 3260753)) (node (node (lf 12013756563) (lf 126458467762216) (lf 12013756563) (lf 12013756563)) (node (lf 104465551409306) (lf 1103489670241091596) (lf 104465551409306) (lf 104465551409306)) (node (lf 2040037) (lf 8191210135125922136086) (lf 2040037) (lf 2040037)) (lf 14228357255)) (node (node (lf 6375858207) (lf 116561117970484) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276696404100) (lf 1103503965637296166) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2039929) (lf 8191210143922015158310) (lf 2039929) (lf 2039929)) (lf 105562176667712))) (node (node (node (lf 1597579) (lf 126454307012660) (lf 1597579) (lf 1597579)) (node (lf 1351104630041640972) (lf 1026926274868330560) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916691) (lf 7305649318299359805448) (lf 14295916691) (lf 14295916691)) (lf 3326247)) (node (node (lf 385031) (lf 116559775629352) (lf 385031) (lf 385031)) (node (lf 1466515) (lf 139653010145366) (lf 1466515) (lf 1466515)) (node (lf 6913040483) (lf 738667310071709708) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 10256777044239291965446) (lf 94563771777068) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292319) (lf 1103492969312894996) (lf 12819292319) (lf 12819292319)) (node (lf 69826438291535) (lf 91264834125856) (lf 69826438291535) (lf 69826438291535)) (lf 105557411561483)) (node (node (lf 11208532131) (lf 126458065109044) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 134703463465030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1720444884563509310) (lf 999895880608383024) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1117002668079775816))) (node (node (node (lf 10000343173) (lf 105563585953856) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 1117009269243183176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65427317907479) (lf 882806691161735176) (lf 65427317907479) (lf 65427317907479)) (lf 3244337)) (node (node (lf 1433759) (lf 136347495333928) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 1144050659424714872) (lf 105015777091735) (lf 105015777091735)) (node (lf 195719848296484) (lf 738671708118220820) (lf 195719848296484) (lf 195719848296484)) (lf 3391859)) (node (node (lf 14564139145) (lf 8412616112101741101100) (lf 14564139145) (lf 14564139145)) (node (lf 106115624304816) (lf 1103472078994309146) (lf 106115624304816) (lf 106115624304816)) (node (lf 1666396739890462770) (lf 765702101975515172) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123156846141484)) (node (node (lf 55528894341157) (lf 136354475212852) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 1103512763877933126) (lf 14564270279) (lf 14564270279)) (node (lf 3350935) (lf 122058139484240) (lf 3350935) (lf 3350935)) (lf 126458467762187))) (node (node (node (lf 1237127) (lf 14228357226) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 15034122326) (lf 12819243183) (lf 12819243183)) (node (lf 16711950553) (lf 891787498379329544) (lf 16711950553) (lf 16711950553)) (lf 3440961)) (node (node (lf 11879456909) (lf 123158724673576) (lf 11879456909) (lf 11879456909)) (node (lf 12953526455) (lf 1103478674856214536) (lf 12953526455) (lf 12953526455)) (node (lf 15504007367) (lf 891795194289324054) (lf 15504007367) (lf 15504007367)) (lf 3408255)) (node (node (lf 103914386186381) (lf 1026943871886327852) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235375299) (lf 134702523777060) (lf 15235375299) (lf 15235375299)) (node (lf 8523817079) (lf 7969885242734605287460) (lf 8523817079) (lf 8523817079)) (lf 15032811531)) (node (node (lf 56628540153895) (lf 1035944474742407222) (lf 56628540153895) (lf 56628540153895)) (node (lf 614469) (lf 5534689829625983565832) (lf 614469) (lf 614469)) (node (lf 3244303) (lf 8191327255104513048646) (lf 3244303) (lf 3244303)) (lf 1117019159478976523)))) (node (node (node (node (lf 548899) (lf 123156846313516) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 954873085050814528) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 8191029983444245594120) (lf 16040714443) (lf 16040714443)) (lf 3178785)) (node (node (lf 1155085) (lf 125354795417700) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 1144040763417411686) (lf 11879686289) (lf 11879686289)) (node (lf 140202699612319) (lf 666609716033650700) (lf 140202699612319) (lf 140202699612319)) (lf 3490135)) (node (node (lf 151734014066692) (lf 15033253928) (lf 151734014066692) (lf 151734014066692)) (node (lf 12953559213) (lf 1103500665357533196) (lf 12953559213) (lf 12953559213)) (node (lf 61030076604459) (lf 7969885235038023893014) (lf 61030076604459) (lf 61030076604459)) (lf 15033663499)) (node (node (lf 12819095703) (lf 1035933474257109044) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 134701583564842) (lf 47834058006599) (lf 47834058006599)) (node (lf 25233924184) (lf 7969885243834116915238) (lf 25233924184) (lf 25233924184)) (lf 1035933476472012864))) (node (node (node (lf 7158066364012550996100) (lf 900819991501799478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1026940574693621824) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 7231871349203642138632) (lf 117112149942421) (lf 117112149942421)) (lf 3162411)) (node (node (lf 81605370723245044590002182) (lf 94565113888808) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347742228) (lf 126450951569494) (lf 169328347742228) (lf 169328347742228)) (node (lf 6913024035) (lf 882806691430170636) (lf 6913024035) (lf 6913024035)) (lf 3359083)) (node (node (lf 12282224791) (lf 1116987273641361452) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 134700240994326) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114718439) (lf 118759604551712) (lf 17114718439) (lf 17114718439)) (lf 9060401192)) (node (node (lf 11476983971) (lf 14630436916) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 134705074077790) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773386943) (lf 891820490707484740) (lf 140203773386943) (lf 140203773386943)) (lf 125358553751652))) (node (node (node (lf 11074117765) (lf 116561655595080) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 1035937872303800392) (lf 3288719403) (lf 3288719403)) (node (lf 103367511405016791359471638) (lf 999900281473581064) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3424565)) (node (node (lf 1187857) (lf 1026920777309929512) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 1117019166458445926) (lf 105015642841255) (lf 105015642841255)) (node (lf 15906676901) (lf 7305703368091958116372) (lf 15906676901) (lf 15906676901)) (lf 3375481)) (node (node (lf 972878684649324680) (lf 119860995915820) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4765294659) (lf 134701314785312) (lf 4765294659) (lf 4765294659)) (node (lf 2007219) (lf 7969786163542802956324) (lf 2007219) (lf 2007219)) (lf 94565113888779)) (node (node (lf 125905692565637) (lf 1144039658134208564) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502109321) (lf 134705073340496) (lf 119310502109321) (lf 119310502109321)) (node (lf 3211529) (lf 891817185193279550) (lf 3211529) (lf 3211529)) (lf 125359358771211))) (node (node (node (lf 40134926016521) (lf 15033663574) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 136353669906518) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066907) (lf 999873890375827464) (lf 122610245066907) (lf 122610245066907)) (lf 3211591)) (node (node (lf 1543675923) (lf 14227783720) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 1103490769484300296) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911015) (lf 828752501456273430) (lf 16040911015) (lf 16040911015)) (lf 9060024331)) (node (node (lf 103364630364300) (lf 1144037462198173740) (lf 103364630364300) (lf 103364630364300)) (node (lf 6778560579) (lf 1103492970386636836) (lf 6778560579) (lf 6778560579)) (node (lf 8523800679) (lf 828759099599880230) (lf 8523800679) (lf 8523800679)) (lf 136347495333899)) (node (node (lf 88859811084653856798556166) (lf 119858981945398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383245) (lf 828743704423596040) (lf 5436383245) (lf 5436383245)) (lf 3178773) (lf 139646433312779)))) (node (node (node (node (lf 1204357) (lf 1116987276057837612) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 123159530963008) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465225) (lf 882780298318970888) (lf 5436465225) (lf 5436465225)) (lf 3326241)) (node (node (lf 6346382602072256233604) (lf 1117019161895043174) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 125358956118102) (lf 3691421747) (lf 3691421747)) (node (lf 1144037465621381278) (lf 675616915288408076) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3277151)) (node (node (lf 14295474325) (lf 125351439925288) (lf 14295474325) (lf 14295474325)) (node (lf 35738356211743) (lf 134700106776596) (lf 35738356211743) (lf 35738356211743)) (node (lf 1941733) (lf 828753601236353050) (lf 1941733) (lf 1941733)) (lf 10469851147)) (node (node (lf 158331889238032) (lf 123158724673588) (lf 158331889238032) (lf 158331889238032)) (node (lf 98530627489893313900199942) (lf 1103489672657010736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007277) (lf 101166478917674) (lf 2007277) (lf 2007277)) (lf 1144019867529101376))) (node (node (node (lf 2483101701) (lf 123157517402166) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 1144037463540351040) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098995421161226388) (lf 6494019600652427411464) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309867)) (node (node (lf 1433745) (lf 105557411659816) (lf 1433745) (lf 1433745)) (node (lf 11437260579116744491030) (lf 125359359737956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15504007331) (lf 882782498147827724) (lf 15504007331) (lf 15504007331)) (lf 3539307)) (node (node (lf 12416376981) (lf 981884785868062764) (lf 12416376981) (lf 12416376981)) (node (lf 175926223028272) (lf 134702523662358) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040960177) (lf 972886377069330464) (lf 16040960177) (lf 16040960177)) (lf 126452897726504)) (node (node (lf 15235113123) (lf 15034171444) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1103512763341062206) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203706269886) (lf 999906881764573252) (lf 140203706269886) (lf 140203706269886)) (lf 136353670029432))) (node (node (node (lf 13221798021) (lf 1035937875927810120) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 123159933681736) (lf 3154468903) (lf 3154468903)) (node (lf 1549304248486510664) (lf 855758701360300040) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3408183)) (node (node (lf 5435957261) (lf 105558888153128) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 1103458883646619656) (lf 135802505322647) (lf 135802505322647)) (node (lf 61029808365639) (lf 7453367392674450538516) (lf 61029808365639) (lf 61029808365639)) (lf 3473785)) (node (node (lf 1270031589404983306) (lf 1117009267364134956) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13356277955) (lf 134703462531104) (lf 13356277955) (lf 13356277955)) (node (lf 1859795) (lf 101166076264484) (lf 1859795) (lf 1859795)) (lf 105562176487476)) (node (node (lf 125355399856260) (lf 954873084379725878) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 1103512765488545886) (lf 1663051) (lf 1663051)) (node (lf 3326217) (lf 7969885260326791331908) (lf 3326217) (lf 3326217)) (lf 136354475335800))) (node (node (node (lf 9740205152083120300038) (lf 15034171548) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1450033) (lf 14631469162) (lf 1450033) (lf 1450033)) (node (lf 122060489244826) (lf 5534689831825006821388) (lf 122060489244826) (lf 122060489244826)) (lf 3342663)) (node (node (lf 1812127763) (lf 136353669906472) (lf 1812127763) (lf 1812127763)) (node (lf 12684976283) (lf 1103503963624030216) (lf 12684976283) (lf 12684976283)) (node (lf 131407143526599) (lf 7305658333195195957270) (lf 131407143526599) (lf 131407143526599)) (lf 14228185099)) (node (node (lf 2214846487) (lf 9371972904725949218860) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 1103475378334548006) (lf 125908377182403) (lf 125908377182403)) (node (lf 7986798647) (lf 855785095410728998) (lf 7986798647) (lf 7986798647)) (lf 100064618528822)) (node (node (lf 127005875298467) (lf 123159933534262) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 666607517010395144) (lf 5436465227) (lf 5436465227)) (lf 3293461) (lf 105563585773608))))) (node (node (node (node (node (lf 286725) (lf 125354795368488) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 1035951071812173878) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 6051207670890045292552) (lf 6375989323) (lf 6375989323)) (lf 3293463)) (node (node (lf 221195) (lf 139652607737982) (lf 221195) (lf 221195)) (node (lf 11215841098488869093392) (lf 139653010849918) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1576312102153994270) (lf 6272559594774731063308) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3178833)) (node (node (lf 10403111059) (lf 126450683002920) (lf 10403111059) (lf 10403111059)) (node (lf 104466222563482) (lf 1103472078054785036) (lf 104466222563482) (lf 104466222563482)) (node (lf 16711999717) (lf 891813891356016662) (lf 16711999717) (lf 16711999717)) (lf 94568469331979)) (node (node (lf 6375596059) (lf 1026920777309929524) (lf 6375596059) (lf 6375596059)) (node (lf 1026930679425286276) (lf 1103492970520854566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114783975) (lf 972878685722574886) (lf 17114783975) (lf 17114783975)) (lf 900825487650652224))) (node (node (node (lf 1597575) (lf 14631010356) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1144030866470584384) (lf 26941055082509) (lf 26941055082509)) (node (lf 1522263958621798418) (lf 6493992579054663139336) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 3227943)) (node (node (lf 253969) (lf 819749693805658152) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 126458870415446) (lf 12282388643) (lf 12282388643)) (node (lf 15101313240) (lf 76971182915596) (lf 15101313240) (lf 15101313240)) (lf 3424613)) (node (node (lf 47832447049751) (lf 864785690750517292) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114341567) (lf 1103486372243030036) (lf 17114341567) (lf 17114341567)) (node (lf 61030076833871) (lf 90165322481696) (lf 61030076833871) (lf 61030076833871)) (lf 100064618266664)) (node (node (lf 2885984291) (lf 14631469108) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 1103503966308384816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438225983) (lf 891809488611885104) (lf 69826438225983) (lf 69826438225983)) (lf 1035937874518523976))) (node (node (node (lf 4630683653) (lf 1144014371380248630) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 119860996145224) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641470487) (lf 7305703361494888349704) (lf 52232641470487) (lf 52232641470487)) (lf 3457325)) (node (node (lf 1302663) (lf 15032811560) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 125358956167268) (lf 101717107957927) (lf 101717107957927)) (node (lf 195719848542244) (lf 891794094777696276) (lf 195719848542244) (lf 195719848542244)) (lf 3342703)) (node (node (lf 12416360585) (lf 8412580083304722071596) (lf 12416360585) (lf 12416360585)) (node (lf 106115557171377) (lf 1103500666028621846) (lf 106115557171377) (lf 106115557171377)) (node (lf 974899) (lf 747687703466000420) (lf 974899) (lf 974899)) (lf 136348770959400)) (node (node (lf 55528357437477) (lf 125359358771252) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125765) (lf 1103512763743715396) (lf 119310502125765) (lf 119310502125765)) (node (lf 3260675) (lf 1071965575314260038) (lf 3260675) (lf 3260675)) (lf 136348770959446))) (node (node (node (lf 319495) (lf 15034122396) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1117015866312949832) (lf 7449600047) (lf 7449600047)) (node (lf 14564368585) (lf 7969876220142187741192) (lf 14564368585) (lf 14564368585)) (lf 3350935)) (node (node (lf 5436088337) (lf 105560230330408) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 1103472077786349576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13208400238163494748198) (lf 909808493958610964) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3416479)) (node (node (lf 14698111123) (lf 1026940573351444524) (lf 14698111123) (lf 14698111123)) (node (lf 14161600707) (lf 1103473179177041956) (lf 14161600707) (lf 14161600707)) (node (lf 2007269) (lf 7305793448880598712356) (lf 2007269) (lf 2007269)) (lf 9060401204)) (node (node (lf 56627600613411) (lf 119860995997750) (lf 56627600613411) (lf 56627600613411)) (node (lf 981897982089117834) (lf 6493884492663606050824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3293453) (lf 8191264204709729747014) (lf 3293453) (lf 3293453)) (lf 1117018059967332363)))) (node (node (node (node (lf 548875) (lf 900814493943660588) (lf 548875) (lf 548875)) (node (lf 1333091880732508196) (lf 1026920777712959542) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449862223) (lf 7305586267904576503816) (lf 7449862223) (lf 7449862223)) (lf 3244315)) (node (node (lf 1269899) (lf 136354475507832) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 1144039663905783908) (lf 12953460911) (lf 12953460911)) (node (lf 140202833862863) (lf 7231790286609372577804) (lf 140202833862863) (lf 140202833862863)) (lf 3342673)) (node (node (lf 14161240211) (lf 139652607492136) (lf 14161240211) (lf 14161240211)) (node (lf 1581245) (lf 1103490769752735756) (lf 1581245) (lf 1581245)) (node (lf 1876169) (lf 7305793441184017317910) (lf 1876169) (lf 1876169)) (lf 14228357259)) (node (node (lf 10671579287) (lf 105558888153140) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1103512761730449446) (lf 1630279) (lf 1630279)) (node (lf 206716307161176) (lf 7305793449980110340134) (lf 206716307161176) (lf 206716307161176)) (lf 123158187737099))) (node (node (node (lf 1335443) (lf 10469851188) (lf 1335443) (lf 1335443)) (node (lf 1351106279510409228) (lf 105560230510656) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569923) (lf 738665111048454152) (lf 14698569923) (lf 14698569923)) (lf 3408169)) (node (node (lf 385055) (lf 119858310512680) (lf 385055) (lf 385055)) (node (lf 169328347856932) (lf 1035953265466703958) (lf 169328347856932) (lf 169328347856932)) (node (lf 7181475939) (lf 828753600296828940) (lf 7181475939) (lf 7181475939)) (lf 3408231)) (node (node (lf 84023517546408279781031942) (lf 119858310578220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325175) (lf 134700107169812) (lf 17114325175) (lf 17114325175)) (node (lf 69826438291503) (lf 891809487940616224) (lf 69826438291503) (lf 69826438291503)) (lf 109960223064104)) (node (node (lf 11476967587) (lf 14227947572) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 134703731900490) (lf 1646665) (lf 1646665)) (node (lf 140204310388959) (lf 882809992917844030) (lf 140204310388959) (lf 140204310388959)) (lf 14228185174))) (node (node (node (lf 11074084997) (lf 123158188490816) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1144030867007455304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426780905495) (lf 891813890416492552) (lf 65426780905495) (lf 65426780905495)) (lf 3309873)) (node (node (lf 1695903) (lf 139646432870440) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 1035953273654001764) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789637) (lf 828753600833699860) (lf 15369789637) (lf 15369789637)) (lf 3424627)) (node (node (lf 101165137297544) (lf 9150485875051465343020) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115624272048) (lf 1103473178505953306) (lf 106115624272048) (lf 106115624272048)) (node (lf 2023669) (lf 828759099465662500) (lf 2023669) (lf 2023669)) (lf 123156845395979)) (node (node (lf 55528894275589) (lf 139653010145332) (lf 55528894275589) (lf 55528894275589)) (node (lf 119310502125705) (lf 134703731048522) (lf 119310502125705) (lf 119310502125705)) (node (lf 3449251) (lf 999917876880851032) (lf 3449251) (lf 3449251)) (lf 14630600715))) (node (node (node (lf 1368199) (lf 136353670201464) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 125358553464918) (lf 16040468655) (lf 16040468655)) (node (lf 16711885001) (lf 7969885227341442498568) (lf 16711885001) (lf 16711885001)) (lf 3522881)) (node (node (lf 11879456905) (lf 109958276907048) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 134702523547656) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007335) (lf 82468741054486) (lf 15504007335) (lf 15504007335)) (lf 3441023)) (node (node (lf 103914386137229) (lf 1035951071141085228) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 1103486373316771876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121147495) (lf 972867685371740196) (lf 8121147495) (lf 8121147495)) (lf 125351036878859)) (node (node (lf 56628540137507) (lf 116560447225910) (lf 56628540137507) (lf 56628540137507)) (node (lf 5033730061) (lf 666607513789169672) (lf 5033730061) (lf 5033730061)) (node (lf 3260687) (lf 999910174259544138) (lf 3260687) (lf 3260687)) (lf 1117019160754192486)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915283510263852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 900825484362317888) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972615) (lf 7231817306008113594376) (lf 14966972615) (lf 14966972615)) (lf 3211553)) (node (node (lf 9887652990688889487364) (lf 1117018062383415396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460881) (lf 136353669906538) (lf 12953460881) (lf 12953460881)) (node (lf 1144037465621479630) (lf 7969660049559096819724) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3178841)) (node (node (lf 10537312403) (lf 136354475212840) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 1103503963892465676) (lf 12953559197) (lf 12953559197)) (node (lf 1630363545429098570) (lf 8191246163922941165590) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 125354795368459)) (node (node (lf 14966579351) (lf 116561654906932) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 1103500667370799146) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712130745) (lf 972868784883367974) (lf 16712130745) (lf 16712130745)) (lf 105560230330379))) (node (node (node (lf 1089541) (lf 116560447635510) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 1035947773948379200) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311307415701) (lf 7305658325498614562824) (lf 119311307415701) (lf 119311307415701)) (lf 3195179)) (node (node (lf 1187979) (lf 1116987273641295912) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 1144040757645852758) (lf 1499191) (lf 1499191)) (node (lf 15369789635) (lf 909828289194442764) (lf 15369789635) (lf 15369789635)) (lf 3391851)) (node (node (lf 100615985488019) (lf 1144008871808237612) (lf 100615985488019) (lf 100615985488019)) (node (lf 9371810785588483047582) (lf 1103472078725873686) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114718415) (lf 891820483057057824) (lf 17114718415) (lf 17114718415)) (lf 15033491496)) (node (node (lf 12013854883) (lf 15033090100) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 134706147819630) (lf 48933703852103) (lf 48933703852103)) (node (lf 140204243271902) (lf 909834889216999492) (lf 140204243271902) (lf 140204243271902)) (lf 125358553464843))) (node (node (node (lf 13221601413) (lf 109961632464968) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 109958277021768) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 1071957875511640072) (lf 1777753) (lf 1777753)) (lf 3473717)) (node (node (lf 1140957193) (lf 1035927976698888232) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 1144040764222718054) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369543845) (lf 792714903646765076) (lf 15369543845) (lf 15369543845)) (lf 3408249)) (node (node (lf 118759605059720) (lf 123159530799148) (lf 118759605059720) (lf 118759605059720)) (node (lf 5033730115) (lf 134701583253536) (lf 5033730115) (lf 5033730115)) (node (lf 2023651) (lf 882806693040783396) (lf 2023651) (lf 2023651)) (lf 1116987273641295883)) (node (node (lf 94569074278532) (lf 954868686333149238) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490495625) (lf 134706147213392) (lf 13490495625) (lf 13490495625)) (node (lf 3227913) (lf 7969885257028256448574) (lf 3227913) (lf 3227913)) (lf 126458870685798))) (node (node (node (lf 9740061023700435124228) (lf 126454307012694) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 139652204838998) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 1071931485487497224) (lf 122610245001371) (lf 122610245001371)) (lf 3227975)) (node (node (lf 1812111379) (lf 15034122280) (lf 1812111379) (lf 1812111379)) (node (lf 12819341483) (lf 1103492968507588616) (lf 12819341483) (lf 12819341483)) (node (lf 16577781959) (lf 7010501420816051503126) (lf 16577781959) (lf 16577781959)) (lf 100064618266635)) (node (node (lf 103364630315148) (lf 8486529189186280128556) (lf 103364630315148) (lf 103364630315148)) (node (lf 6778593349) (lf 134701180911652) (lf 6778593349) (lf 6778593349)) (node (lf 8523800663) (lf 7305703377987562766374) (lf 8523800663) (lf 8523800663)) (lf 139646432870411)) (node (node (lf 88859811120685952419553286) (lf 123157516828726) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 663565) (lf 7010429355525432049672) (lf 663565) (lf 663565)) (lf 3195157) (lf 94568469332008)))) (node (node (node (node (lf 1335429) (lf 1144008873822109740) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1026937276158738496) (lf 1417261) (lf 1417261)) (node (lf 1513254010252492816) (lf 891787497707929608) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3195173)) (node (node (lf 702640716170477700) (lf 1144040759659315302) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3557187619) (lf 126458467762262) (lf 3557187619) (lf 3557187619)) (node (lf 1144036915530023070) (lf 6125012663782550487052) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3318163)) (node (node (lf 14295408773) (lf 1117018059967332392) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 1103472078591655956) (lf 69823350956087) (lf 69823350956087)) (node (lf 1941677) (lf 7231889373497756303386) (lf 1941677) (lf 1941677)) (lf 136349911810059)) (node (node (lf 1297071879269629968) (lf 1035937872303685684) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 98531217785703672605851654) (lf 1103490772168654896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007229) (lf 101166881570864) (lf 2007229) (lf 2007229)) (lf 116561655423048))) (node (node (node (lf 4630585349) (lf 1026920781068402742) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 8486529200181396406336) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070629994644) (lf 7231889363602151653384) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3326251)) (node (node (lf 1695889) (lf 109955995041832) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 15034171498) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1035953273856082082) (lf 999876089399083020) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162479)) (node (node (lf 14563860629) (lf 1008906383632285740) (lf 14563860629) (lf 14563860629)) (node (lf 175926223028256) (lf 1103486372377247766) (lf 175926223028256) (lf 175926223028256)) (node (lf 1958065) (lf 118753162035232) (lf 1958065) (lf 1958065)) (lf 126450682626059)) (node (node (lf 8338730055520019054755) (lf 125358956118068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 1103490773510832196) (lf 44535120437257) (lf 44535120437257)) (node (lf 3162371) (lf 1071964475802632260) (lf 3162371) (lf 3162371)) (lf 136353669906443))) (node (node (node (lf 7231862348606289805445) (lf 1117002669220626504) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 1117012567778066504) (lf 4228243499) (lf 4228243499)) (node (lf 123709622493385) (lf 7969849198544423469064) (lf 123709622493385) (lf 123709622493385)) (lf 3424567)) (node (node (lf 2214731785) (lf 119859652853800) (lf 2214731785) (lf 2214731785)) (node (lf 135801968320663) (lf 1103463281693196296) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029808365607) (lf 882786896194338836) (lf 61029808365607) (lf 61029808365607)) (lf 3506553)) (node (node (lf 1270031589404983306) (lf 1144030865128407084) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13624713411) (lf 16442327072) (lf 13624713411) (lf 13624713411)) (node (lf 1859763) (lf 972878685588357156) (lf 1859763) (lf 1859763)) (lf 105557411659787)) (node (node (lf 1026915284114751620) (lf 900819986804178998) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328513094792527882) (lf 5460866824533992112136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3178765) (lf 8191246189211708604484) (lf 3178765) (lf 3178765)) (lf 136354475212811))) (node (node (node (lf 13490004101) (lf 125358956576868) (lf 13490004101) (lf 13490004101)) (node (lf 35737416622125) (lf 136354073313400) (lf 35737416622125) (lf 35737416622125)) (node (lf 122060489179290) (lf 5682263784414951669772) (lf 122060489179290) (lf 122060489179290)) (lf 3457353)) (node (node (lf 5570224147) (lf 139652204838952) (lf 5570224147) (lf 5570224147)) (node (lf 12819259563) (lf 1103512759717183496) (lf 12819259563) (lf 12819259563)) (node (lf 135805726941383) (lf 747680006884605974) (lf 135805726941383) (lf 135805726941383)) (lf 9060401163)) (node (node (lf 4228128799) (lf 116560446799924) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 1103478676869480486) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986667575) (lf 882806693175001126) (lf 7986667575) (lf 7986667575)) (lf 123157517230134)) (node (node (lf 819750800901554310) (lf 1026940574022533174) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 7969660047360073564168) (lf 5436465223) (lf 5436465223)) (lf 3162391) (lf 109961632350248))))))
set_option maxRecDepth 524288 in
private def p26131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4636186988c371b0c30d45c38dca170a30fc6e50c3d1536368854c8b8f1b2c2a644278d22109a00bc5c7002d17162e280168b87170c00b45bf8b7e005a758c0df00c63ac272fc0671cbd39d607e80651ce9056e0bd815a9d4701bc7514e2b812238aa714c0911c51028e04680a283ff01bc0ff43e181260f821f2c09307c9080e0378202840301bc100420580de081210ec091043910ee2b4843a874f01c41d3413980da04e204ec08d013913662b384d8887f15a421f44398ad210e221ec5690879020e03580828b3715942cd4dfb811e37ea0b4c08f02d10ea603883a8875701c41d54e0f86ca383a1b7c4b706dd3ac675880769e1f087c0eb415b810e056a326c22d0c8f195c36486468baf175c369864d1ccd39760708e5c9e1b0c54124428584b2039419d82849e17081c1434ead830a019c15d8eac8143023410f80a0875b01c41d646658c061992342c6670d09182e371860a9d1b07840fc4e6b81ca022c7358e8c9e1303d40944f0780620e2a782c1c91c093c0e28882f49e0306b413c8eeb80de3baa77fc03307153bf60d681dc9df704cc0884ef9817602fc24f4ef784ea14ea2f7c06b009e020a05ac5ef01693a361fe8e8c82b703dc0ad4ef588d612a2779c025003e3bc61e880828bf71b0c2fd4eef843e0a1a776c33b03353bae27a82009dd302247474ee78ce6174a2e5c0630116172c7694ee588d61282771c6cd0d5d397e12e8e5e8d071b943414ee1812209a406945e980c602d42f486e30ba601ec0038ec49dbf0a540694edd87fe107a76dc687083d39fe05a8e7f02550f9e04983e69c0f381c20f4ed980de09ac0694ecf80c63b3a315c2bb0c553b5e20d849e9da33b441f345f1816a17c434f86c50a653b4e1fe806306b63b4a76ac0631da70ee41cf45ed8bda02d2768c02701a517b62f68e9100f53b3e00480788be717cc05a4ecd80c604aa765ce910d153b262f480b49d8f0ee420f4ec583c207d2366c6e70d9a1532761c063041200f403b4ec185260d3275fce910c993af606f820b04ae18aa741c6c30c360672733c33b051518ae0318e830d3e18ac0f98011000e399a741c0630bb6181c7414ebb8bae1b4c30c819c9d73087c14c4e71802e02d473885c29d6f06bc126467d8cce19f275ac055047206bc0eb45eb8bd602d224dc0b5083e126c2f443419d4a0d02759c0ed05313ac6749819a8c2306b43084eaf80c6035c04b80791d22178a756c0fd025139660378e58842f022410b46538dce194a755c6030c3118f631e869f0bcd3aa6201841e9d4f03b411f82989d4b1b643364ea384d607fa318c6570d9218c2750ce85056139661358e589d3f15b42c84e9d8ae6164236cc6db0db13a6e2f880b49d330bb41a54e97895a3812374c6eb0dd2392a31ac6e30c693a2e2b98e8a9d2b06a427081f88c4f1b4c3134e938c323a4636985d69cbb019c1058e5c9d1f019405a8e7f025d3a3607480b487c7024c1f14e8b855e3a1672485909cfb02340504e5d807601da329c653055d178637285e09033397414346378dca18da311c0671d09173640c882d039a224a2e5c67d016a17342f945c18c4618ac2e085cb0ba619ec73e4e898bda02d273ece7d00f519de36986769d0f18ac34f867a9d0b06a40fa43df8a2a0d6c1ef4e8380ee00140944e819cfe02d22e4c5c90169180e36986029cff180c36985ec8b9317242f74289816a17c4144864f8b96193a73ec009073d17fe37185fe9cf7012c73cc50b010539de032803d01be396e03b80b51cb6174a308c27700de0b2c0ff46058d8618422e4c5c90c0a04a204fc08d013d398e73186229ceb060c0944e738dc6188a734ce690bfd1836372860c8ce71b8c339415d82ba02d43068e718dca17aa737c0bb053139b605a8e6b8bd239a62e08615033918a630286c30c51399e09480771ccb17fc731c6e30ba517de37285f69cc3172c31546b78dce1ada0f0c62b016a172c2f841d983b2007c0f04e5f835207ca72ec0b50c96396e37185e89cb306b40ff4e578906129272ac56d0b5637fe6ff858e9ca701c41ae83a89ca3008401981d69c0315b470046638a6a16e22e8c5d10cc506e60db81b90ac5393e2348e4d8aca0bcc2cd4e4b8ada16b2724c6d71c8f1b9c32945cf8db2173c336833c88a315ec1cc84509c8b16142b282f10b35390e068849c9c8316142b282ef0b3538fe0d980349c7b01540ed4e3b8af216b2334c6690cb71bac32d4e39823a05ca32ac655067e173c3364e378dd21bac3284e35853a07b415f46cf8d9e1532719c5810b7138c624782968d271bac3494e2f860e0c24155821c9c5b1b6c32a4297852e0a3c0694e2b837a09d410e4e2984e20872713c579063e0afa712c307061602440d782730439388e049841106ca0f9a710c2870c461b8c3254e1f817602fc24c4e1d882e065c24c4e1b862a168a1d2c07107490006004800500020ffc1db8445073a04ac70cc6791c2f1b0c3024e15874e384e27684f70ac5384606280cb006906ce0d881b30ac5383e03884110749383620d80d28d371b8c34d4e0b8aca16042cd4e0980d60f5c0414e078ce6126e3718686892f126c06784969c0b16442638e038dae1a9637386a49c0316442d58dff8daa37f637586e89bf7043c0b445938ae6164a216c42b085a00d26fcca2b08b228626fbc9f708b2278a6fac1ed041d) (q (ReplayFast.packedGroup 6 0x16c01a503b88ee388a81cc25d03f140de0858138a06b03ac0415033843218fc3338530a00340042985031882a0db41f04fb1861e3ec2817c06f040200ac069502d8dae1a94262502b861e168a814c5350b0e16da813c43f08560e1a812d0050561408e25784c4a0430ddc2624f4d8b4205d47a681729e0f0074783501f838e0a04117501d863e0cfa6e3c4630fd5315e6df8c57076a371a80dc6ab0c66083a80cc4690b353d7e7af807aa02f0fa46bf46638b0e198a80ac1c70999404e236859aa0233fe4388500f8dae1642806c6590dc2163a805c08d0036024401581dd049d402622f8438a00f131c802c6a90cad3fc618a808d01220a4c7f85003853a0ac2800c69d1d353ffe25784c69ffb3fd43888ffb8e1e3fe6049808f1fef10a42404ff5862e023404781749fe7006c01581d689d713ac2b14f6b9ed6093a7f8c51f04993fbe127801b005607727f6c5730582163c2e886e09fd709c40da82009fd339940944fe784d63f82474c8f906ee23a27f2c1bb037a158a7f1c563037a0c2a7f0c1ad04013f7e03381a50b7d3f7607e8e7e9fb7022c20386a09fb303840718d529faf03b411a8e7c9fab15d42d54fd388320eaa7e8c26904391ba637486d49f9f380c2c84fcd895e132a7e5c3eb1ecf0fa464742c59ece0e7215ec2bd0a8e0b127e4c04702293f1e048827301a53f1613b81fe9f8703d407e8c7e9f83170c2ea4e7f80ca39fa7dfc05d1f7b135c0ee4fbb80ba00d225dc4bb0b16158a7dcc0d1017e080400f80829f6f063c08381389f5f10447d74e8182fa3a040964fb58a320c6c10a83049f6738b43364fb1864a0a941824f7b895a131a38dc69f0d450e361c6871a8fdb09cc19b47e389120f823e6c42908710e36189838c8ea711843f5438d8f9a1fb42b285a30a3e14747bd87530fc61af4324838c9f5f0d941d34fad8d4e1ae27d5c54909953ea628e85a29f4f159439fc3190a3e168a1c6c08501121cfa1c1c38300420e323f8c05d07191fae214843a8f9b1fac36b87cc8fd71fc43f186b71efe1faa7d2c42908791fc628e85671f0a1c6a3e6c7cd1d3e1fc27d1c29d063e0b027d0c6ad0c81392e2418e4a9f3f1b642c84f9d86e210e27cdc16308f93e662b6858e9f2f1b5c2c74f95897212dc01a4f93885211ea76fc28d1dbd3e4618885a29d4b14e406947d99d4a0cfa3e6c7d90f9a12927c7c46309413e3622b8f8b823a10ea3e6c48b0f993e26324822c9f0f052c0b94f858626168a7c1c2930a853e060d7821c9eff022c0448f788e7f08b40e3873e9efb1b6435c4f7b8116022428e87e30fd63de6257851a9eef3a2400681f49eeb00740eb4f7386ba0f1c1d24ee39dc613927b8c057013d3dbe02c81dc9dcf0e7c773807a9edb010403280d9012e1b442ff85de9ed7159c0ee4f69807e0ed41cf8f679dce01e26fdc4751bf53d960778e0980a238227b1c189057604a231ec25d035218f26f7c04f1bcf0f640414de580ae39f227fc4ff0802102c6f244ff9bde0ffc6f344fd89fa13fc2b14f618486168a1b4c36906ce158a7afce6303e93ab615d8ead0c5207ca7aec5370b6d3d6e0d28ec31cc607ca7acc4010d413d5e036819501a53d561a385a29ea70f0c03c8f518bba1a3c20f4f4f8a82168a7a6c0531cf93d2e1308e889e93014c04f4f4381da01547a14f47866e0a941854f458632147c1274f43847e39f2706c1991c193d061aa839c9e7f040409c4f3d882e0eb2706c27b1c193cee20b83aa9e730d7479bc41707493a1e74380789e6b3af403b4f33855e391c335833c9e630f241d24f2f89e60eb2796c12b1c2e005a795c5b50a753ca61ae83a49e4f0adc17a4f2586ba0e12791c033070d3c862b285a29d57110c0ce8eab025517d608a812b0bfe17d278fc44b025d3b16762819c9e3b04542fdc5fb002d3c6e1ae83ac9e3300940eb4f1789b60eb278ac1b303bd3c4e07e815e9e233974784c03b1d793bc62e386509dab012c04f424b8082025a123c24b0b42091a766c35d07920e22764c5b504f60cda762ce7b0c311a5626b83888a9b1a542a64ebd8baa3abe2fb81149d2b0d741c44e878ba6182c0af4e83812e3a0c2f2463d812e18f410c4e7b8bf204521b1c36306c2158a73cc0771cca39d273bc65b0ca10b86170855b05d1399e743839e9c2b019c76246eb80e238522e5c4050b95170603485c08dcf05f473b46e58802107a371c2591ccd0f7e04583de8db701a474a46d3810a3aba368c17d1e111b3e0358e7a8d9701ac73c46c980e23bc2363c17d1d991b160be8ebc8d870ffc76a46bf80b2075a03dc06300f501de031807680f3018c03c407d80c601f20f9c06703e50866044821882bf021c0af439f80d20e7a04bc085012d0e76034839c874701a41d143a180d20e820fcc06703f107d603381f483ef019c0fb412f80ca04ba095c065025504b6032812c82530194094421b8112086a35dc6db0d9d1ac636d86b08cbf1b6c32f46a78db61a9a321c6e70c85171636985c48bf31b4c2fc46a18dc63b222dfc6e30b7d19c637186be8cdf19c433746598ce21962324c6710c9118ce33886328d2b1a8434a46818d421a0235ac6c90d751ace36486b28cff1b2433f46a98d921aa22e3c6eb0b8d1ab637586b48d3f1bac35646678cce1b1a347c6670d1d1a7634f86c48c431a7c31044278d86109a34cc6c30d39) (ReplayFast.packedGroup 6 0x300a2d7cbf305721f7406580c700da01ac5fa8c791826345c6ca87d70f82127422785af0b1e01c403786d70d4a3b9c29a85029b2b0e643e04d1780d6319c1d88c7298070ed45ffc3b91bc12fce60181ab17fe2fcc038814b0f0a36b23a6c3190e99300e0d58bff180301c4035814b189d2ffe038806b17fe2fd46374bff97e601c45fa8ddd077e37a25f9c2b90fba2fcc0d54bf780de00946f68dcf0e6d2fd615c8bf50fb92fce5f98bf588b21f025f9c3af004e00641c284370eb601c4035802518de37b45f7cbef17e11d6e038806f1b2a1d6c6c94bf19ada0f0c6b541ab875e01c4037806b004e00640d58cd117f6338462a8bf1070e135c5f78cca97e306ac0388ce10d2b01c40358bfb0786338c62a83af0f8906ae0d58695076a0ee466f8bf11b1a33325f8c06f19a62fbe10487368d2b0ebc0d583b507760ee4037806d198a334c66f8ce91992037c0be84630d2a33343e4cebb1d851f1601380190efb118c1c246ff88ee411237bc58f0b8e1b521a1cbff076e2ff20d5c06b17de01ac0378bf3180201b45f68adf17ea0ebc0388061004e00640be81510356118c5fe8c5507fe039c1c486950efa133c5f885a3034a1bfc60184e104ca1ee428185870b160d0c5fb82bb0dee3a3237fc06b00da05445fe8c5508c60ebc01380190712039c1ff846d0dfe0e6428287b88dff148c035806f17e601b45f680610dfe1f1468b8bf71c0216d43e441ab88ae01b40358bed02fa01bc5f98c0115be0ebc06580c700e2018415c87010f82127424c87dd08e20e64224844f072a10a43eb843d0b0e2ff4073858f0dae1a9477385630a060a6c2da86cd17ee06ac13182bb1d193b9e1b884ab099e13143e946df8cf219dc70b8e89001604aa340c6810dbd39160a58c509be712b42624df184c618aa6f6c4d71edd373e6b782091b2d371672382b49b5b37046cdc3b51b711a5601380190d29366621b84709b1b135c82d4d798ace3ea26bbc56d0b5135c612182989a2f0aec1318e8098c3032c01383e08e4f060c7ee43438192031c1a145af80de01ac61d806d182616242d785870b6631843938c5e86870d0c19b4c7b8ca61b5a625c1cd09990ba6269838685730ae417485991a2e11a41d7807100d6009c00c8c4b18f6313a625c3af00d6009c00c83b90762312a6a3c785189d345e174851108d21e7a686c5110f45005600a80071dcd342e189906a9a030c54149835098f70ee41df850d071236d2625cc4b189931560388c5518af0ee41df8cda98ab01c40358bf997f60ec45fc478587720efc6da477d804e006426983888e4f0aec3c2446f8a42168a174c46f05721df483982f10e6e01c40378019004a1c9c17483b91b2a143410481dd1ad90ba6037806b0032009461d850d03ba30c428482e88e4f14340378019004a07743938d490a221d840e487a48efb11bc15c807100de01ac00c802518f2366c6f683b90efa082482c8d7088df1cdc722851108dd1dc614e8f3288df1dc415c807100d6009c00c850d08de0edc1e183bd070e318a625c50d071130561aa8f688fc31d740e487908ee314443b847819a8a08346bb477185721e8c3adc07100de01ac1db83c3186d0ae662a82f105721cdc3ad851100e201bc036806b187233fc6e28d928ecf01bc0358c391a8e08346bc475b8a121d9a393c5090a22315a174c2e903921e040f687e085d31d6c0f687708573315417882b905d23054393477f840e0824625473da00a0aba393c06f1b2e0064012850d03ba142403587271ade082463947278e4e1dfc39e4c6180e201ac63d84e118dd1e3675f82868eff031c038806d1a3237a415d84e11bb23b246f947678efe07b43eb42b985d237c417482b90ece3154038806f00da1e346808d1707760bc4288872f08df1dec284846e982b0bcc62a47c38efe1f5c0f687368f1b01c415c84451bd51df6288872e8ecf01c4036806b18f230542228c708573315406480c71a16363415c82f305e20cdc630877c857331546858d8d05720bbc39a877d03da14243e142b980da342c3e48c550192031c3c682b905e20cdc3be831f1a190ae63c68c551a16363417887350efa1d9c105820905760ae47994d8d8f920324063806f05e60bc43c683370efa0c7c6c64d0b80de366439a85811a1616dc105853f1b59342e0358c7498ab0ba4035907318aa0ba48398d0a9b8b0eec22287a09a1701b40388dcf1b8a342c1dd84450a221e82839c0cb018e166c2c0849c825f07e4314812e98c301b40358c1505763182174c2e9018e032c24e85991b9941c618f8e3b20df0cf4836c66f0de541ae0b18172a0d3391c1585067863638ca832c2310531418e193830f06994186037806d065e0a94175505f80de01ac6198d75041a350a82ec20b0412353a62bc77b08df07b43d342e988de11a42cc8dcd20ba1604284850d0e62416c62b87b9004e00641c481ed05d21e7a62bc07100d6313c1048d5885d31384038806f00da01ac62b83990b6a0ba43be505d80de361282dc019004a077282cc50d03b93dae2cf8f6aa0af176433c83b91d9e0e7282ac2571c2917062e081f4a0a70874152905186220c1a827c35507660e72826c1a5209709940fa504988320e9a823c4fb1fc13cae05f80bd1e5541161af83e6a08716242dc50418112021c6208303183140fe032818b1d3540f605c80b706be))) (q (q (ReplayFast.packedGroup 6 0x188407a80611b1a33546d28e5d0416095c2e98e910dea3a242ff83950d8d0e461da83b90f720e446c68cbc87230ee41da806f072236346c84391810a037c01d8061003200946688077072218042f08f0f012d0e460be80df007603d436886c703d207941c883951ce11ee607a87b901be0ee406580c700de32c465682091d86174c2ff8e7319c61b1c7b18cbf073232ec24e904d0b6a33023dcc59901be0ebc1da83b90c4200ec07a87b91e6a329c3b347b98b32037c1d783b50772188401d80f500c21ee46688e5d1aa6329e7a78541068e1ed43e4c21f19951ee604287b8822b0ebc1da83b9007603d4038806f00c22fdc6968115194e021406b8d8d1a4e1ee60d287b91d860e447e04115822a3634693411580de34b401d8209034a04523dcc1a50412021406b8ec30ba617fc7398fdf02560e4c05781f48f5f118c1da83b91b3234e43d7905b0f911ebe28287af07321ee2310cbf517850d0e0d58113068517f62ac856105d5045605c802700320e1c73e81150982087c2fe862103a1338e0c58ca5889604aa5f9c227012d1c360c5812885730ae40d580710e1a34c45f98d2f194a336c122807116ba1d6a66dc0b9003239f266ac5410eb53296038806d19da03d40378d2b0076329406b8cd50bc6025c10f87c31a4a3af47614cd580e201b467680f5007639ea5f9c1ab0e1a0ae4038806d19da03d40378f111a551c360d582b900760ebc038806f00da1c3466a80af02fa05fc6838cfd1a26340c1df83c31cba082c6878d150ba617542cc8e730bee2fcc08a801101f207cc7f684630fb9335615c81ab01be00ec038806f00da067430c8e910bf2336c72e8cd519f9336e038806d1a06335607a81148e1b0ae438681ab01be00ec66a80f502fa3b1266ac07100da2d0c7a74cd181ea3c22386ccd109520c4c38647358356044c39a416d817200640b6831101393346189871299973c9c7b64cc7819202e46b84bfb84123542386c4630e191f0e00c8f188f6b032405c8f5505311c0606f819c857301c403581ab0572307c3808c6c8e6305f40ce470180d601c40368c0f02fa03d409586030c321bf6073819c8d2b02240d485c2883b169419b42b985721074254444d8fd60e1220ec1ab0572118c0358071183e01ac0388c6d01ce01b4607817d01ea01bc61b83af004e00641c28c630f6a1414030841d0dfa1ee439881eb03da17221a1c06b00da054215cc06b00e2313c0368c0f068631bc2cc806b00e231b40d5806d181e0d0c60f82b908021134073817d01ea01bc61b87dd0d021c0403083770fa614143eb87c30e6e0adc0f585c8857301c4035806d181e0d0c63781ab02260ebc06580c718e20ae424c84710fba10a42b8843d06e21a062c7868107890d0e221845905721f720d5c343035601c40358bfb03560d0c34a4c1d80e201ac609cc1d18420ec460f469598261a52661c3b118712fae5f583b117d1315662283b118913046042825701b617ca5fdcd17189d2fb6036806b181a1b161d88c108d2b01ac62a8bfc8b5f0aec362434386860efc34a85af182601c467045af86860efc2d743438d2a06ac1a180711b6a052c66d4695868606ac1da83b919be052c1dc85af835601c46d641ab86860ebc0138019070a10dc1c38695035601b403584d708c616bc8228bec8b5f01bc03683b9198a334c666844b0b5d1d6e06480b91eaa3d8414c4695835601c43ad8ce100e201ac5fd8cd5080201b4661806f19a20ebc0138019198e0e1c34a84d70e02332c10486e699ab01bc0388cd104ae099466a853f19c91d6e3ad8c1382960d0a5f8c31302d11d6e1d7802700320e141a184370e6b01b4035814e8b5f082439a43438356120c2d783430eb6338c5f884a118252fc6671848308822fc2671c07100d6120c0368c6f181e110c5f8c4a10f811d6e038806d1a321d6c5f883c31a26369c2218ce297e301c43ad848300da00946f48da91a2a0efc200820b04ae37746f68bf1094234f438086e69a3301bc03683bb0772365c68c8dab0896338e105873497df120c25145af8b5e0d0e038834317de338c1e18ce097df0eec1dc8ce8868701c4035834317f516be0d58483004a37842508f5b17de16bc60984410f812fbe037806d17de0eec1dc8d191b9e112c39a4bef80e22fbc3ad506b8772372a722c3c31b8137861d780711e9e2fd4722906107720ed41dd8de0a0c32f2482ac3bf177d304e036806b1826411622587c08b5f01c4036806b18de303c22187c0835716bc0d584a89fbb06a470a4fa9839a0ad47b4d00509990ba617485a28c4709743114f5b847a1afa799c2091eb53b9e3748e9e9d1b089c40c4e4580e201ac57d8af507662bca6cac20720a93006742900297eb009c00c85690ace0e220d5c1ab0b5e2fd46008d950296118c1d8806b189a36661d78bf29b2b06ac5fa806b1c8934de0b182a5060d1ed61bb87b498032fd460081aa98f316248304bf5835631e41df837117e931e62d781ab075e01c40a5846317e61e146dc47c981be01bc0368d111b2235a40be87c897ef34dc1dc8d3897e7009c00c83848b5f2fcc2d78d950fad16be2d782b903560ebc6cc81ab17e616bc5fb806b18f2345e62683b118a131e62d7814b03552fde1d7802700322fdc21b85050711300e1048d5c97ef0ee45fac071029636b22d7cbf3035616bc1dc83bb17ee) (ReplayFast.packedGroup 6 0x163a690c579063e16aa68fc3712045032e06583e699a333443774d1998f6165268bcf9f0d71306e2cc8c1a9a2b19441574d079b8a1b5a682c5811eb933f667e8f5c9a0700840ee4cff8b7633f62a785a299f310542a14cef8b82055a148c29104a11ba6374858e99db0e642714ceb819200d2672c47d0aa63e4266dc6590561335635a86f10b551f663ec859299a31b6474f4ccb80ca3a023b0c0610ec1331e2b68e04998701843cf4cc18b0216ea4c4c56d0ae6262265fc2f5176532f606c8e8299530604755477d81c61df25f9c0e517e5327e2ce8f6a987f038c82b4c1784c63ab22e5c0e30b9530460338c109817061c0af4c0984be085a372c0e70dc91b8e07286e287bf10141ef46db84c21b6a369c0390da51f160db87c48e9b01743a64237832608da3eac31f1c751ec60cc8ec88d9f03ac36746d180ca1b423b4c0ef0d911d8e02590348e9f064c6fd4717993e0214044874f0faa1da43ed43f38ec60214044851f0a3a1c1c38b8ca90a3e1d8c28e87070e2e021c04487b108260f8c1f0847706be347c1f98d208e2f16846588ca31812104c1f183e108ee00cc1b6836518151c1e04280890e3a1c1c3b687168f63147c60b80bf1bca39f461f84a50f61305e3b1851f0a3a305c651808907c200cc1af8e3d1a960fcc6a64ca3983a32c473e4ca187c60f84214835f0879327e3a781cd0fa930260438085072632ec06884150822087401981bd07ca058c23e8c9f194632842ac8c0899770f8c1f0836b1f3532a60ec8c17195132c600f8021195b087406883e0994f16dc2de8559060611f264ec4e1002931ae0b1847e98ab1684620c16308fa15841854c17982e07240e28750987f00840298fa507c9307605e80bf043a00cc1f04c19883609d40694c178e7607343914c0b810e02141c9821d017a09cc13a8e7d060e328c6508c9f0ab6302627085030719301e20b8f72980b047421e4bfb8ab60c125fac1cd04592fb622f84a097d7058c3894773835a07fa3b6cf7f039a3e2435e4769845a3e847bf4765854a0b8a3b1c7730a3a1dbc7bf86b90d4e12bc262837106ee1d8c3b2876d0ed22fa622f87cc8e4b071c3924be18652410a56dc1c71ef5205e1358204901b1a9431747c9805e00740ee47c5858e080a3e0c1ad04051ee673280788b833cfc0ac428584420a1200ac0150b811ed60d490388f5f15ec2b8857715b51e0618582311c491df61e1841e8eb703ac76a474d8462135c39ac1af03b51c4e214847c872315b41c84695866e0c3c185462189e641221c9c1b51c510d0e3c0820b17f50ba67348e7485730ae4174880d0392205a174c1c5038e20aa15cc7f7100e07343fc41ab812601b416f82d90372158c1b6803482db09ac100409d80ae0272050c56f095a40b42c8409789c2412a030c34300da01ac03082b9012e028460283af004e00641da877d05d21882050c09700c20ae40d5816d075e0ed43be80df077200ec03680b900de009c00c862119fe0e1c26084d71e9e33e46828209034a3b0c2ea85e10c3e2fcc0e880a1193905b6035806100da2b8404b8695057218847a78c0b00d601b40378c09075e009c00c838709ae301c1038736812f018415c809706e20ed45f640978e6a1a54036806b00c20ae40d58097181a01ac030806d0e6a3634603839318161c4c5f0816d19b51c4e113874d0e250e4e2cf85a10f6a05b618c8712812f167c2d0806d00de00ec1dc862119fe363467c820919de037c76185d30baa17840b68d050eb61ed464e821f012d05b6739806d00de33fc0d2825703ea0e4c5f98c9d02da33ac04380f71fbd1df60368bf516811d9e10582571cb51be62e980768d2b0ebc15c80610f8a18860368bed076a0ee46884395876231d21c8cdff0b510d1e0d28d9480c30d0c03083af004e00643be82b900c20ebc01380190f820e643eb8505070d08de23b8168822b075c26c4061822a0ae4035862100c202140438beb02da30641d88c1680c3188415c8115072201ac1a38c5504ae3074072817d035603d403083950ece319411b8355008e1a5211bc06b00c231946208355008e170c0d28c2f046e1f0a310c2b9022a0e44035834718aa095c60e80e502fa06ac07a80610ece1ebc37c862103351be60358089010e1be46208c1906060d323d7c39104ae0394035833b18ba41040358c65008e05f407a80611d5e0e5630083950bd51d9e15c8115072201ac1a38c5504ae3074072817d035603d41d887af067631643b3819c8f5f095c072817d00d601840d086190c42180c04480871ec630fc60b830318b11d9e0be80f500d601843108089010e30fc1818c168c43186430a86030d420e561ca812a868f04541a18735057206ac60e85990c421504035859f068e331c3da87c917d5188615c806b022a06ac39a853f0c4210341c884e1183a05f407a80190ece319407387af0112021461f8fd717d11ebe13280c9018e01ac03085c90be60adc15d866718b21076299834508391d9e15c806b022a0ec457c8f4e8c4331dc1d88c6a872301bc0358cc31869045615c83b9076a06ac01d83430e6a0ebc03786210f5e045406f83910f723644668807719aa36343b347b981be0ebc1da83b90c42018465387b919a23b0c66a8d52994f05f406f80f51cba082c12b85d31d2217fc73986c707320e547bb47b982fa037c1d783b50772)) (q (ReplayFast.packedGroup 6 0x284a23cc43d02260c4c2e68d99042a070423c824e8c730f7431c8abc85430f941af836b00620f8c06780d1037a0f7415083111516085444bc8910ada17323ecc4af147a15b43ec481f839a22ba1b9c4af06e5173621c843d08ae044c2c78d950dad11e61898439087a115c089816b0b1e0c2c36b829b20d10dce2b68f0512110a861f2803307c6034410e8031019e02fc54585a11c2105960de8beb054220c415081bd06e62fac4478569205614745f58897095e147c40e81cd085211f40b28d05114a318471283dd17da217c1bb84cb10f21aac2e68659113a11e474088448b9b15dc25785250d7a0e6435c86b109c50a86150837287e7380c2c742a1837a10a423e81650ad240ac682851d17d60a844158829095e2fb46b18457104636b441942a1837a10a423e81650ad240ac682851d18c20fcc28f8e2517d60f7467f8bed0b9a11e440f856d1ac6115c6c682a11f2d363622b883f053a163c36b8e471eb5358e21484390fd6347e1af884780b60e1a40fc899103e211c25781cd0ae638122e6cbeb07ba347c6c684af1ac607342e6880f0d7a3eb48104d8d9a2e224a68fc899113e3c4440f4cff837a10a423e81650ad240ac682851d18c2147c7128beb07ba2224448856d0b2611e440a883d039a33fa2c9c815111607342c94d05864e341267fc29d055e3e2432b86d70d52347c2c745939ec21af21b9c1bd0b260dca382c51d19fd18e628287050dae163c2b686388e0b141472386b7056a1c1435e896f038a244a382c975038a246231cc56f15ad164e28e8cff0a3a36321b9c1bd17d60dcc7c7888e86e7164c0de8beb1df63e72150c4af08521a9472386b71f123de428b81c3039a073c1308705101e085c31c902306e20dcc21e85c502260a841584f8988523e227e7c1c512213bee7c7888908523f0421c87eb06e2044c15c8efb1f993f0644484af08ae205468cc1cd1a3238127c4c6a51c8e3f347c482b49a33151c68c4f9d837a2fac7ce4fa188b226da7cfc1c7118d3e767c788289a3f115c2148d1f08713e261b881130879238680382b48fb33c1447045938a3e36340de452b88ce10ea1a3c31f053a164c3ec8fed0dae1b54370817d1c8e1adc32d866f1d02145c713833d0a5603941a34f838852017402c843c9efb147c7c841158a3a0f8c1f284151f0604527bbc2ed0ec93dae28f8f8299f333e413e85cf8b9e16420dec4a503793cd60e48b6c9a2f15b468b86bc9d2f0a941864771863e1dc272ecfcf204506f60de8a789b5b0ddc72e4bfb839a07244544a91861e0c9c2de8bfb082a14e454883e69acb07fc2814cf78d4e19b2660c5250aea16a237bc29d0ded329e0e38e04952300cc10e4a8b82d236b418441bd837a167428f851d194e40a46fd8cc118aa2a2c408882510d221ac41b886f039a12bc6b24a8b92b626bc5458a9113de2a5c0e6857d1d2d329e0de851f1e6a21b465381bd0a3e3cd44388f6b10de0f7428e88690a3e20440e68cf69ed7147443484af0a3e20440e68cc69ec31ae43538f7a994f06f428f8f351049315662a8cbb082a329a682cc610a3e168404985bd17f6105429c8c1d01a533062c08cc11a0a16dc1f0903106d611f418085629eb70ae41574f4f854a3ec4192858505de0e4c1714f47839222e2658c01f1d4511e62c580931cd23ec423c8cb11fca12ec01a4f3599463152793cf7d0a2d3c4625781cd1e213c662568f118ade3812787c29d0afa171a67bc4af0a12131c67b886a9b2b391c35b8d95056133b6259852519d93c260e488ac9df7401415a4ed58b160b9a764c3131e4133de35186ad0d7933960e68c7b98f6164a620c565205506f667281bd205237ec6208cf719fe2044436886b106e21a441281cd09663af2762c5810b6d3af68038e809d5f0a74756cead0cae0aba756c4af0d52131a6b2c57d1c0933fe08a8e7a99ef0c4c67e8cba98830c3c67f41df8ade16420decce51d5a06f46208ce510e22094408886d10d212bc0e681df1f620c3c790883710de15e470241df99ca06f46208811104a21a40e6887110da37844258d6310de15947908cad07c200cc010836b06da077c23e886305f20bec2b1858519ee20da6b1c4af198d33de7db831f19ee35942258d629d5b159c08a902b1cf53aae0e68e81853a0aba620c313188139ee65683e0822b00cc0108114995b034405f8e108d7b12cc2928516837b33941ee8215195a06f47408ca30d7a21b2651cca31cf51af64088869039a3de435c86bd0d4e19247e683f904593a0e189816308fa154c2d14e8199ca328c4128e7b8626058c0ba4e69861e0a9419283069c230a6467c4cad805e00c465641bd996206f4019811586da0d7c08a41bd87c238440de81af09b2143c1c24ce599ca129443342b3a00a0aca43dc56d0ae221ea72ec4c51c063e6271ed00d200538a61af8e1107c13896218816708f937fe0e48f7a99ff0c9c67f4dfb865e37b62c485ba89770a9425d4de186ca10441f04ce582c633926d6c1691e8d2fee5fd85ba9b53159c7c84c7b853a31ea6cccd070b1d36562a4851a8237024c216843908760d7c08d80349b1b15a47c84d7182323bea6a6c0cf066d34be1af8d2e9a971ae435390229a73115c7ce4d2f88d210e2554c459155134ae03087aa8f0f01843c347d9863e1f62693c1130561349614e82b28197009c06543418682) (ReplayFast.packedGroup 6 0xdcc067848d197631aa4aeca7f152e12bc54c8a750aee28944ae831306e6058c183830b063608541c9817319aa149454989b11bea12a44f8813f02963b524b8c3730c9311b425446458c9208ba265c46d1c990cc62328a7f08ca14447e084cb134d0586189833102c20c1a2d9c3772029132e53e895513ce291c0e6829d06ee1cf225ec145095111961b9848b18d63154741437386e633fc55e8a6d0626058c71c437388ca0dcc14d82a5097a272c56c89711412073474544bd86e615845368f8d097a16cc1b982a5099625940e68c7b13f9132e2658ed0897b132c2d98931097a273a265c9cd0c8a16cc53684af06e60a942b08965099627f24e6c9bd0c8b0dcc0b18a6d0ac219122d9c465139a25cc2d98a6c9de32804672896a9da33bc41b94dad8ada34e678288ac99430a5c1a849618806098405a46459f36124c65045b386e6158414d81cd055e195c3548fcd06e230121b9c37314da16cc55f41bd837a131a1b9ced11a72191453685b306e519167688d39095e19144b085711e0a22c2322ca6d0b662b0c69c81cd1da212bc53686451b5a3812768c46514da16cc56044bd8ada12f269cca6d0b6626f2653c68f0c391ba60e38dea8d4f12bc653464d8ada1ba2322c1cd06260cbc49f8d950b12047410a82a102ee051404a843f17ea19341b886450a921a9a265c1cd0ae60a7415786570cb21aa437084cb1a72163a39ec73d1f9938960e6829d1da116ce0b18313060e15a42148beb1c4a16cc7f146a78d4e132a630c39318c13bc62b08e249c07190c3354df5839a3aac14e8579209219442e3848308423e6a536ca6d19fe2a026a5cd4b0a312a6e54d8594897b12f46f546f78ae61bda536c46515062a144ab89a914da12bc0e685711c0937ae2c78a9b9c063ffa548c5790afe2ab23b2c6ab0c6637d2232c46519fe2af42328cff20ce2a02232c465157e11948338a82897b07347cf42a1854a0a843b2446595220c4c25e8f4f1bd62b0c25789bd12ca2a6c4fe81cd0aee0a7453c82af0cae194435485c71f9a10841b88ef108ca10e225eca911e2212f418d89bd146625940e6851112123bc41408fcd19ee0cf2788ca9112ca2a4428889bd13fa073474086570d523f34778c37714b93b462bf8ef11d013abe0498ed09523419c54890691f8227a47888eaea0d326a4833c42920893d1e0e68f46903f072440f50578a820d427a3cf47126d412e1b884caa0931f5471bce371d01411608e8469087519360e6864c99ab335428cc4af0a3141060e48eae9523058c1898e250ac2046c185801f19462a4424e80bf1cfa05d27f1cfe30235328e0b18ca308fd38960b183131f3612045488e248c931924355480d901a084a81cc1ed09c940d620984989943120408e8ca09fef058c7fb502d86d20eb2806c52320cd3fb620983e28bef17dc33a47ed86161fb41834fe58aea29527e0c32f097909fe141827f01693ed605f849c86130c9c1844e2f866e38ba7cec41307c13e2636e86b309c93de600f803307093dde2418cc08c9b19341574f618ae615bc4f64f5b853a15cc15f4f1191ee07144ab4efb85020cf271ec763029d2a460608a909c5729b45428459149137ae2c083271a5e38cc20d8499018237aa4c0c5730ae22602712c4130939378e189817285570aac156803486130c2418380910ab6378a708c327069537ae0c98a909bc70c9c717830904ea16e26d6c5710ae627da6cac2a5065e162415082ea9b1b0c1471585629a5f0c9c2dd4d2786be0f82683c567055612e42b14d05896614947da8fd499ff0c4c6bc4467823a119c21f4a8b8842152c5454cfd8a3a3c8267cd06f0b5531861928f7697db07141574a91819a06647174a8b9a4e10f251ec1b303ad12f62c282a5062612f2509c2a5065e0c1a49fc2a5065e0c1244ec1c51d0112f618283930979225e74f87d99c0a1b5c2a48652837b151c39e40cb837a3e3c06547179bc637ac1da8c748c73044c22b8d070b29173618885938a3e0f962b485a28197032c55f81bd1f1e06f40658beb1119032e2c981bd01960f941b58d2e8b2706f4065850d0a2211a46b144bd85e21d920b2c1cd039222c2065c1bd1f1e05940658ac088f3162c1b6c4bd0ac50d1e0e681c9116d032e0de8f8f019605941f2835f06d606f4602882885430e4c182411b86160c1c08ac2730439032e0b281bd05420f8c20a8f6b094a2a441f2803307c6034420a8f6b043a3ec41af836b004204540658347023610f422b81131ed60db4561856d1b32163c0e686d71c8e0ac414e893c86db2b4c2b68e3d14090d1e08a83e3082a3dac1f2803301a208741b68031019e0c3c71183dd02d239a4185855b1aca22242c988908543059406581bd07c60f94019802106d60d7c1508f8f1bf63d7420a85bd063615ac1ee83470626046c67e84570a3e28cc21e81130b1e36642e686d70dc2391c33782b1067a0a74110893e868f213c67c851f0a3a3f0421c42a1837a3e3c0b283e506be0dac010803307c6033c06880cb037a0f7415086390236115c3ec843d022615a41a3851f08f215b45614347895e130438b8ac30ada345c6cc8347039a24fc25d896e8c731304018889708723f0410a831115150a860b281bd05420f9401980cb0042046c22b835f06d610f4089836d0ad20f7431c851f08f215ac2b6856f0ae6158c56982a50a0a)))) (q (q (ReplayFast.packedGroup 6 0xdb266dd0231cba1aac2a38cdaa13f0fcc811509d87722dca84dc3b917953eae5a28b431682038c60a46539f56194a84cc0e301c22e8a84bc5650ad238aa84ac5731d0a3a027e7c8c7138e071c498416582ca3f3c4b650938a920aba53ad0950ace15942b48a7514de424c0de50958ad22692849c5670ad223d453781c913491a5e3398696a123167c2ce83d10ed21d8c126508f8ace15a454088f7039226a2734c1631cd13bfe02e8eff03b907d612b81f4a11b0f24579508b81c61b1a844c56511093a562b385691d29421e0698193203942162b3856910d140e61c18af2981b15f481c46318c623032841c09904a142062b483190b4541fe0e38ffe86d70dac23983e685ab07340de41b98ac6140c0dc82d4a0fb30bc1dd8d6a9e47007c79142d584ee0b540ff507b839206f26f1c1931bc541e607080e501d230827b7c1ad1edd35c621482a502ce35c2232c56d08c941de231843e99d7012c675506d80b610e2710c22701b6388280ec59f02e532762068c9c93a741b480e48cd8042020a45bc91f119a073445b4987838a071c4e94925924a261c0e28940924b07240e389248f5314543d4505d807a417283ac03d00f141ce102820105a206e2837c31702e91bfe20986fea0d306d4775506789de158a82ec20d00ed00e601c8078a06f118c0ac84a302a210ec1768197206d40ae1ee847a9feb0074018838685670acc6254fe38f9204e27e0c1b504e207fa7d1c41106ca0eb27cfc35f1f390b0e032806705853c3628f8f0c9a73180c2e284231a711f66245847c8a8b09e410241bd8fb215140de47d98fb216423c6c0e10f1a01ea3d1c56f0a4a16a2378c6b30de11ad625786a90d6a1e8c2634ec1862a3b02650c57919413e360b581688bdb018c2f64f878372080a7bac4fb1e353a1e01d80f701be3a1a7aec7c5075a40b401982d104053d3e205904e9e3f0ffc222904e9e2310141ad839c9e13060438045c783163c7a274c4e90b8e0b0a782c4691c153bc628f8e1a9dab038403d45c78892171a768c3ff0b91114e07a842508a53a960f884e49a1b058c1898306987f10340d28c3e8fbb01843d047d79efa0dca295c11d0a551f4e2228d488ed734844a98e268abf157c2ab82e68e6f1cdc3b587dd00c234323d1c7d70a311dae03087a30a1e1dac3e947d783820854124476b9d4a1f5c256856f0ed53a96030850b0f451dae782876a9d1714044f84bf380822fca27fc48309fd092e06c824a9ccf161417890128b9301942e446df80ca1b7a61fc4e11cce025a363c3bf007e01e2162cc3f0772385c3638013000a0b12741c04f1c7d39de02d83849cdf118c21d4e4d8a6e3a9271cc48f1eb938de24584a49c230c3c7084e319f620c94118834c852302641484ceb81d639f23f1c0c319d51ebe3d787e29c5f04743f54df5823a371a6dfc37d085610f2656ccad1a4d36f66d385429b5f36bc6de85a71b7d36560498d949bc706641834dad816e030c14c4da781a2369a6d4c0cd1cdd369e05f82989b4b00bc7ba4d9586be00d26bbc12b00161a8269cc0f50255346614982509a2314742b3902a89ff101c27f4d0f8a2a086232ac655055d339628e8da885c70b8c0a282ea99ab09ec29d4cd18af23e8a393c44b0e4d32ee6248da5076a369a651cf9d090132867408e771f4531562c582a90ac5310e01d807892b7256c614905d1a8530360e2820e97d7042c2b14ab785520b8a4b8c9710a852a6623184a885530a9c1544a97832e055a50dc2f5026605424b8c0bd017e14ea4adc97112b50aa6154803493e309e410049cd8a3a150a4b8c20d040e30ca4adcd7520ba310a4a9c65f0ddd24e617882e291c338dc690489783da389a3f6c91703da2b523f1c56f156d1ef66688d768dd3115c25440278032009c035807107160f6a29ec1cd11c1145e4a98459129112f650a8459143512366888c0d0772343a244c4af204111960e68896866301843a5411b86e60c4c2148163023600cc5f587e309010a8605e80bb066d05860b084a906e505861b9846302c10a3e257851682c30a842328161091a0cc20b0c2a10662058418985550b46156c29e82a5095e0a3c49589390ae634e20b0c2a106620584232848912be15b42578d39125512260b0828e88cb0c4c4e6428f851e15b437488d119ca2302147c9b319ca27ca0b0c3731fea0c4c0b08327060a0d34147821d094a009471842a189120a84152833108ca0dcc2aa83130b4615844f88a9689130a8415285550ac20cc41b983130b46122454b84bd12a9122625789f109110a8615087bd0fda29f23dec4af05420cc43f687bd12be36b449547bd866212bc68c89a6897b269c67289e688cb3bc44e142a185420cc4232848d935e256c67289ee85430dcc1898d950b120cbc25e82a088cb0cc423284af0913269c68c895486630cc42b0897115320dcc3de8a7f1fea0c4c0b18f9b091a12244ae8ca08a7b0c9c1a6853d0b712a662aa83130b46158454c8a9714fd2a661b989f114fd2a5e152856106e60c4c0b18f9b090212340498e2f017a3d32536c1cd1e1127c62458f9a939b0c9474c495d9f0e12a2198c33112e225744e6816314fd27361b9831302360c2c6f18175003e3f5c1a889b1829612a23f6c31302c626c43f6831306e6058c08d817306160e4c0198ca3091212a41f0813f029612042ac82e69363) (q (ReplayFast.packedGroup 6 0x2c441dc83bf075e159c2b483eb07062f047078bbe9623136c58c8b0f09f62c24534c2091d86398c8264a1b882a0f823e4cb130da7087c369473388023d4a090c0530241074602b85670ad21cca099c28d052604cc06f80d716a63a9c5824133826607441d787c9047e2dc45bb8e9521391f261d790af17860ee485641d18266159c2b4828d052607445bb8bc31d4e08c402e8c9f07150746099821f03a21f2450d86d31619286e1188c9f0ace15a402e838a8f931b4c58341d18266159c2b4823f16e2015c0e8873386be0e2a0e8c133047e2dc402b8b53014e159c2b48b7503a201e4002803b163e04840b58b4d070605ec399861302bd1cce1fe868f0efa0f4c5bc41d187fa159c2b485dd0d1e1df45bc83d3070504ce1468293007e04cc0e8823f16ee0efc03c85dd0e660fa45ba4733847e2ddc34786e516f6104c1f18477169a05ec03c85d90c3f186c37e41d185260a34099803f03a22c4c58383bf0462327c03c85dd0d1e1b9458b8f9d07d22c420e8c21f0da60efc1da8bc91bc20fbc5e7413396a62d7c75383f51609045e58d824b160502be2b3859f052a147c76f8ee1011a3fba053c5670aca0a4c3e48117014e040408180af05ea052c15b813316f22cdc5a68e751c2e17645bb85670ad20f0c78390aa826702bc053813182960446254908e815f045c05780df16b102be0538101022e159c3e48b6d015e008c0148edf07f601cc018801d0ad2055c5d881d107122eac08883bf1ea102be0538101167a040c5a885670f922db408b802f0aa60a340578199176a11f45ac80df02662eac08881310ba606942ff8b811cea0adc75141338ace15a47834131822e029c08085670f922db40818b5116b2037c59e8087007a018c07981110ba617fc2df8ce306ae2eb47118bae82231b1c5d840af967a153c2aa82e5175207fc5c08209034a305a053c0af0aaa154c09881110aca064c0538569094a11c4146802f015e15542a98131022206442a782930aca045c039814f05ea0bac2858200815f029c08b85670f9200bc2b4828d015e04cc0a2810703fe40745b68b8104122002057c0f30ace1f2408b80a7004600a476f8155006200742b480af16ee2c7c59b803b0c3e0ebc1e6807916e6174c2ff8ce316f6104c1c58b7507d22dc230fc3fb0ace15a41c48b71077e0dd67a886c6815f15542a9811101e6159c08b80a7051a008c0148edf02aa286c018801d005e15a45ea81d107120fec2b385650a7e144c1ba80af0ba641d476186c707722e0c27d8bbe815f15942b3851309b60fec2ff86710c3e1ccc057841109f62e1c1f48b82815f136c2a8854f1aca0adc09480af03160624299864d14d20ee482a4a698ace159453488f103922682399c4db178e2e3c60a84fb1799187e73985ff04123d8c8268623177a0c0c5cc437589b62d2c5a08fab0d8e13ec2e98b391ce6082482641d1822e00f41fd80f30062007401785670ad20a3410f83af079a01e42e985d50bfe39cc1c5853f0a1608040e88b4b16862ce42708faa83a307445c28b8319c60fa45c68413170d074630f803d00c615a410481a503a22f445df83750e66170a5e8cce3012e2f1c5ee83e908262f425eac117007a03cc053828d004600a476f8155006200740178b45217e174c2ff8fdb079a2f246718bd50826142c5e7820101160d6c7ef8b889fb70fec03185670aca15a41c48bc30a7e144c5eb84db182a2f24208841709f62f3c5ea8b89031609947ed50bf822e00c400e85670aca15a483a8ec3075e2e241c4851309f62f0c85dc3b51791055607180df16bd029e50d811700e6159c3e480f305262de401e8cbf056e04cc0aa8b47014e04a470b85d9217601e40718bd2a177045c018801d0ace15a41d78389178a0efc5e940a7856e02bc05381891e662eec1658b8a997f159465f4a1b822e0a4c22b84a914353d4e0718f52943701cc22b85670f9215948478a1b16d9045e2b387c9003a008c014802f052a0a34149811701060ebc29f87690a160f647b2820121763b7c1fd90bf21873bd4860d08f16d942fe2b387c901e6159417a8141056e3bd485e8bd317962d1c5ed8b8b16c2138413280e702fa0e342e450bd94ea423c59b844516e542ee2b387c90a9e15542b28553026230fc17a814721760baa61fc56716da2eac5db8bb3167a2eb45c08355088a138461f89bb03922aba85dc1910221421e20c83ac822f2be4149801d217204cc57082b70ace1f2457380f3006215942b48ae5022e0ebc1c485130a7e05f40948af309b62bfc30383b11cc22bd427d8ae904ca06940fc4117852a045c84350b98aca0bd45774117822e00c400e85670ad20e2c04f8af307ea2b72843c567052a00740188023005215a414690b907162bcc1f483f515ee2b742099087013d42e657280e715fa1b9434690b78c3606040ce50b59fd63f9c12750b387062f0a64fc0330042327a858c38316193a5602b8e94a15f159c2b48382a15b2c345df8de107d62f02855c0e320ea1b1c5b850a99cfe1b7c853c013073922f645e8bfb11c53f962bb8fe4a14b03bc851c05101053d1600f803307112f9e22f84a897cb02340488f4493a7274c3ea4be384be1722112c3eb1b09088e5f2822317c608845f34223844608946134c3d8122023c1978e96984b19dc1cf4be597ca30941138c3ca143147c790436d8b0e) (ReplayFast.packedGroup 6 0x2be1fa80a787d2324a000c13300022b9400085650526029c17a8b58814f01ac000854f0aaa02bc0a6814116c22cd41188a75088a110c1758b5d16c6066405340af80022d62053c417015d00060998565052a0a4c00082b705ea42e4053804d0276020c0a48b3d075e32fc0be8bb101ce1bf430e868f0d9e107c5d683fd1bc22eba053c2930aca000415b82f5164a087c0538b0b0496179430d81332172159c5d88111167a050c25490c10dfa05e47f14111808205f465e40a78526159400082b705ea04cc85c823f21861d8a000c1330526087c000813102a242e457080a7029e2b7c1658f6d0da22bc456e8601046a08fc31b8aeb0bc22b9a053c54f0aaa04c4149813302a242e4088814b05ca2b8457c80a70242000409981510a3e167c85a8add15f20444037850b03c20664057841307d62bda090c17d01ce15a4090816b05d22b8a0a8c111029200040a88111029a04c42cf851f04323f047518b3d16da2c941278b910346019407a86d1008a1d8c0448601079e0f542e18bad06aa2eaa10cc00102a204440a6813108ae01bc2b3854f0aaa167c2a982950a3e0b9418d8de70096093c0bb830307b207842418199015e104c240832f2112193440588331e6a22620f0c5650ad20556252847082a3013c0aa4131822204cc0a18134822312a4088813100022ecc84b807f02aa4302098c13102ad044600081330ace159414982f5059e07840a88f6f02222b9a0f0c14700020a4c2b282f5059e08640f08b308433051c2b2829300020bd416582cf043e08c45a3821917761b4411a823f0c022e5c5bc86370bc3069c60442318526159417a82cf03c315942b484a91c5601fc0aa83d12179045e20c811682ab159c77e41179d16140401983ac800304cc10f800115d2045c5c58b81028e05045908b3914ea3db42228b09170a0f443b14117829a2e02000c1330002045c0988135828a2bba098c06d052604cc85c8135015e0fec2b28569043e2bec2548e2b075e2be4073841f15de1a2409e85e115be092c8478add047e2b9a08bc001027605045928001052604ec0a184a9028204cc146859f04fa087c8478b6d1d4e08c40bb8b0b1722036412580410c7a42142f186271cbe20347ff4001843e04c43698001022e053459e8f6d029205345924117829a2c2a000c6d302aa04c4149821f12c200040f08117161e2d0c7b68b2a822f039c367868b0d12180c2f08117160705f4222812c8003051c5858b3d175a2ec40be8001197925862a78555197e08640a382e68da7055409881330a9e1554149821f21722b8457a8add05ce05f406c8f6d15be052c57d8445025a18243478af90d9f0ffc1db841e82ab04c409985650ad2087c0aa86cf15c22b747b68adf02962bec2548af907ea423471546cf826205540a3814d0b3e05dc2b484a910cd086658a8b471eda2cc20f0cb13165e3db45a241558266153c2aa82950526087c17390b916162cf47b68b25009a020c1e58bb107ea2eaa098c23f046a04cc29f8155043204c40f08ae6843314fc11f82350266153c2aa829305ce42e43b186cf07b23d9410c83af187d04c60aa82350a7e2c0c11f8133026207867b2821903c104c609886d28433012c84841e19606159c2a8854f0aca140c2898ef504321b4c1ec90bd03c11b4e5708aeb15f22b7c0be808901ce100c31ac0f50b9107860338b9717962f4c5a380890db60ffc073817d03c108660a3814b07b5055629f823f046a04cc57f804b0ec642441ec8ef5217a2f6a099c0a70aca0a4c09986d3046a18d417a82b702aa0b2c166821901be14fc4b08f33160709741328b9892c3037c0318b7d16722c0c5c48b8f011205f470b8960960715a459c86d11cea2c845a7816b0241086631a82930aca0bd40aa82cb056e1b4c11a813316ae2d5412e8f3301c62d7a0aac6350aca0a4c582814504322cd40a58b1d01ea2d6c0c48b1105ea0adc29f8b5f02aa2d942018b0284332c440448635160a05143698133007a018c06f8219167e05fc12f853f168a2d2c2018e891d2201e436383af07722d0474a8b428433037c0998b11034e18d4582814b0da6087c0be8b1b164e097c04480630a7e2cbc59984030bd63a2431b8e9104321b1c28a8b2903a22cb258dc17d01be04cc58881a7011215542a782930aca18d417a8b05028a0bac03782b70da6023401e8063014e159c07a86d10c02385c2e185d906a601e41d785130a7e07f427d803500ae2c6c5dc8bd7179210345814b1b8d8e0ee45df4b118aaa153c14985650c6a0bd4582814505d6052c15b86d3046a04cc01e856716762c8c5ab86d101be385c2ec8079075e144c27d8b9507722e4a582c11102652c0e0448be294d3100c7a947c9a1362f4a31ac13316b218d406f8bb1167a05f40ce8e9314d118d603687c90da608d4099806317222d640d380df176212940cb80af07f6106c20b8bb7175a18d41dc85d320e918d61308089043e18d4350821902f2060428a80af176a104c5d74a698ace15a483a86c7075e0e0c5d547c9a11e04ca369c133007a0a4c53487c901c601e42e985ff0da62c2c2b282f502620adc5808111028a2c143688b028da729a436947c98f9229a609985670aca15a41d7853f0a26136c5888b1317ae29a45c484fb16332f2458bc3b5216529a606b8a68962315942b383af0a2614fc09980e30772))) (q (q (ReplayFast.packedGroup 6 0xe8c1b483a68747054c64b8c7d025a324422283a307420b1c16580cd03261b9c0da9052874303340ff8fc1036e0e840cc86e783260c321d0c12d1f8203340ff81b7164632441d08c7d1916053464b84450747128448143a1832a063c186412d874231f411a812c87430e8c1d0812c8747033410284fb019a081427a8c91019a07fc00f80bb025a020c7e08c87011205e464d840d04c20ebc64083d90dce325a1d0c3a109b613d427d8c9b192202ec7048c8f056e320464a840d06aa039c1d88bd1073e323433c81910332385c7e185c719310e8605d80cd0402081400f8033056e020c64083d91c120e9c64b8c8f192232545818e191e3d04b60668bdf025a3f841028c83168631f464582cb074104b65ef806302f2136c27a84fb19363244206812d18fa06540c78197191a31fc64c8c8104ce169c04380df0be104b627a8c9b09f632442068bdf074604b464c819907410e8e06681ff035a320c64583a30a120bd21d1cbdf19160834644834507432f5c640412d9922112c64d84db02f20adc09686090cfa0e841d18075001e004c2e4826704c22c1c6464bdd819a3baa5edc40319290e8622583a086db0adc7e08c8704c2022406681ff035a320c00f820502f202ec645836d01062c8c0a683af1922325c20686e7888a42a40738c9486db2f7c373840d06d92f5e5ef80df191a05e4066806317ae0adc3b98fc1040a320c64384fb09ea324464d840d16a23a4483a83b919292f5e5ef80df191a033c5808bcd190608346448c8b0a7e326c5e88c9109f63d725e8c17904ce10345e8844b1932064c63f8fc317ab021c2e44bd18dbe332c0448bcf801e321c1d184db1fd52f365ef80df019a06b48238fe11922136c27a8c9b081a30547df8c8e9797323c64983e919292f1e7e08089190d2eee15b81fe8df3385435080070df10db627d8c90824b06d46438089035a320c63e8bbb04ee112c64c81990346136c5808bc706da324c0928c9486db02fc0fe81b5036e09dc0cc836b06da3be423b8694978f320c63e8445192e112c64c81a3005600940698413192a324c0928bc18da62f7a092c35b00d200f476985cb0cea04942e14bbd89ea06d464381ad190600cc0158025210e32442258c991c1a2d8c0784bbb836a321c0d68c83006600ac012826119362eec7068c990896324428090869777098464d8255191213d45b14bb9832a04e2583cb07190d2ede367868f0c112ebe1358fe7040a2d0c6414b9980920d5407383ff00d21a2c34786771e3e413c1cf8c7d0882136c64c8feb032e321c04481a704c217142f980f305b604e25cbc257172b14fc6444b9384e2321c044826b1912019412986a10c2a3bb4640412f8312019415d812f1d123a3c313801103f104be005800d025d2e4613b82e919092e3e19d86a11717185409842db82fa05fc63e82db19192df612a8221050d2dd616d813902122faa5b1cc9516ea03540778bdf192a32045b18c85017a2e2c6488b7d04012e2e0778bdf192a03541dc8f5120e92df601980bf07592dd61fe83ff16cb324c7d18c9096c702240be825d04123ccc3738df1056e10042018c8b191a326464d87b1868a1ec25b0c44b164d2d7e0c08c808937100424d4b5d8d161a1c3018d76874f0f4427d8fb9074d2d6e00d8093016e324c0418c9507a22ccc6484b5780d603bc0694b55990201fc031807301aa325c0ac82cf059a3214646826302fe1a840018f5296a705fc12c86a096a3022412f8e8880ff01fc55b8b5096970ff42018c911926326c2798fa2956f0514645407f992a050403683ff07fa100c6488c931936024c1b28fa31c1e2d2c2c5850100fe2ada5a8c3fb1602056416982c9192a0ffc2018c9119362d3e279902c969b07cc731807c96970fec04983ff0802100c6488c9919360d941d280811c192d0e1048c8b059e321259fc3631f752cee0378b0120ba01dc6418037035a00fc01a8363191d2ce60c48c8b059e31f2599cb391666322259ccf651f952cd629f8c9a96672ccc0be823518f92cce597806901160ff407386a10d0e1b4c07386cf192d2cbe129825504ae096c6438c8520d2326a595c25707fe01a4074841b082a3264649808b19020604744867716562cb61db880c96573c44225844118fa050c64b4b2999120834074825b1fd60a1c1108c86964f04e463e4b258806326a591cef3017e0f4401983a496430e9405f8082963f038c03d4b1d81d2107a58dc2211e1519c607486710d0e10347634b11859e322a587ccb101052c2e13090329613032c209836a960f3f04582c2cb19152bc673a8c7e95d702247ee4ae3990e29d61818c7e92c33254174c4e1081a03a43688bdf1916053464b86cf076e1a2c33b839f07420d4c1ad844105d1203664b86d3829a322a368c0e904ca082c344c3b91939193623b83e28c7b0ffc64a411584ae019c70a8819034606a410f8115190d18ae64080f102fe38346464601800600347af45e59c1e324a2f1c62b18f9178607483ff0bc2381c1cf45e186a63e72278cfeb190d13ae19d8c8c85d3324c7ce8c9885cb322c127c141028a2f7c1dd8c96847f32040bd8fb718fd08d60a08c8a846313c42754219879218820f0cefb1f662fb20cdce4d0a8505460a88bff18cd05461d883b518e504ce5bb8b7107ea2c1a098c0df033504867e58cde822302bc67383ef1929) (ReplayFast.packedGroup 6 0x19c043810b021202ac58080b5192a0ffc1fe8c91192613f47d1421b84360db61d08c948437326c1b68267190a00c410d84e119223e8c1d48c9307923d9c64a4393881a10245b2436d9936136c10dc10718fe061418d8267190a0424055802f06da321c0d483931812086c645821f0a2a05046498bdf0c762bac1048da5190518ee01883fb07c10e4e079863b0c0a057a1b6d0510439099e588802f03fd02ae0558253005e07fc05583931936099c1b6478187722cb45ef43938156094c0178eea815b41441c9830c8157094c0118029005e0304642825704ba322464380ab1dbe0872055cc8504ca326c20a8c93083232441ad841b1932008c64a825d190e095c6448263191a02b405580f30062007401482ab06060bdc63f8c0b0c1e0fa46478781190606942e2803d1eca2f7a5dbc18d047e0b346464baf80c610041d08e891d221b1a3b4c0331f460ea43b48c929733060424d476987923f2a0fec1a3003e136c5cc82b703fa32143b4826503f22f7c73985d3192a0e843638ec3191e320c26b83c91e452e6601780c102712e5e19b85a50a6529a60be80051d6113c60c48065074229a45b185d31d2219cc2ff81290016004c3158c9b022e32441ff86c316a2136c2784b6387422c043638c8f06c601e41d783b9192213ec1d44a69831201941d080030012001401e8129190618243018fe70cfa136c3618c910a02326c315c40304ce3a22275cc8d02fe32021b5c20b1da906ae64883af0356136c2708c8507b23f9c64b8c8317321b920d5cc9106aa0ffc1d7839f0cee1a2c372405f991e32441aa83ff00d2024c1d783a10182104c29f8c9b1902017c03580ef16ae3b64770826d190a321c64684e102fe30945a8405f8126104c29f8c9b1922323c0608b0117be13ac26d84e1190a3f9c1358ed91906017c7f588170402321c0178b6306d606ac63e44eb87fe0e8460a40af874202bc3678c90815f0ebc05786e5193102be64783d1015e2f7c64d803f14d102be1d0841900e209f41e884f31e362f7c0788c8f0d8e176430d80af012618ac70684eb03410e8e26d83a2972b1064060826f16ae006c3b44b4b80ce060412b8e6a8c5b325440683a1190a32440d280970c5a1a3c3674b3f81be01e2130cb5f07720e84206806904c2022405a86a10be6385c2e9867d16962cfc2708c851fce205c64182b7007a01ec5d78c7d0896429c2e34b3f811209842068069074217cc33e86a10ba60ee459f4b4b80d20e842f9867d0d42174c1dc84db167f3b3c36147b99fd6080464381a30dcf098468742218112088440c46df8dbe0e722f4cf3703230d941ae8bca82a70304129825b16ae3222060c15317be03041d78c950176322c0a68c9721460ef46474153818232540a98c91019e0f0c1df86e7192d063e3638c8e818f0f3c70740c1992a03040a98b4a818332540bc8c81018232340ca8191033231f47e18c99018e325c221812b167e1822063c5e91781030664a83a1018e17a45ef818f01823214033817904c61ee463e8197093632623dcc0c1190a019c64a83a1031e05e41318e890c4e0aec0fc80110b91063e64a83a102a632440608c85019e022c04380ab192631fc1b2818f0322064c63e8c8d193204bc22183a5079e325a2f4cc950742030464285e9010e000c0058c7f031e064463e8c8d0f723d8a5a1c5dd167f1a3c37245e98182321459f8c9b172e2cfc64d8c950742031c0608c8502f217a41058b94967f32541d0815319220304642806702f2033c1328e891d221b1c6478b0386ba3cc2578cb3519110e860738c80818f136c0a98c91018e2f7c1d083cb191e054c64883a39f4604421d0c1531922033c1d540c7818e0e820f8cfcb1925031e0608c8504c607c40f58c8d15e2031a1d0c4db02a6324406783a11e36323a1d0cc95018232140338179007e1b1c1d185d303da17fc3508087001631fc094818f18f9054e64a80c1190a019c0bc815318fa06540c78197191a31fc64c8c8104c6021c07383a117be0ee424d43a182a631f41d0814316052c8e1d88f40960732540a98c7d032e326464b84a7076e110452843a1992a054c63e818f18fe021c0bc80c1190a019c64080e7032a3234131819719320ebc24d4153992a0ffc0608c8502f232040738153089632640cc8193191a31fc7e1826305762f520a9cc9519020ffc07382c517be20346408c9501ce2edc0608c851606054c1d04b07846a2f7a203c40b1922103c2038c9b19260d943104af19cca01f2373cf73191d0e8e0608c8500ce05e472d808718fe063c0c883a2874f174c03e43a38bc632321d0c2bb19190b660728c8082a705e40ca8191033231f47e18ca5193104b6070905c818f06540c88af118f903060a980c117be2c441d040c18182054c64080df00c6065c64c8195191a04b40bc80771d22031c7e08c8716a204de2008c94818f2c440a940c182a6033406380c1160200f401f8c83191e06b410081ff0b160b6409b8b3e86db2c14646428589f608020a9c2850da6054a142cc8118fa2f7c09680df06da326c5ee81ad036a320c643803d00ee174c2ed85ff0c9e0e8c646828517290e8e0bc8191177a3f0c095436d97be2f6c1b6803d179a320a1b6c12d06da037c0bc83a300ee002c7f443a380c604b40bc80df06da39e472d8c7f04ce0644646415387422c040a982c705a2)) (q (ReplayFast.packedGroup 6 0x2d6017801d190a025c63e80ab01e609ec13a8c8d190e062415d8ee8805f0db404b8c7d04ce007464280a91922042c646802f04da09ec6448961193500be0c1809718fa0074642802f19160adc0858c8d015232442228c97014a326403280ab01823a242f98e910cce043c0ae80b519121ec41a28b97193502d610580b482bb007464280af18fe02ac575815c821f07b41cc807d1781042e04b8c7d003a321415d802f812e31f405580f303061722011c10b1925007600e8271190e0224055826b19120b6404b8c7d00ca09dc64681890d421854640833b0312068200ec0af18fe043c018801d004600a40178b0103fe08042778c548307029464c80af18fe00c40458c9302db104c085c47707cd029601780a5190a042c13b8bbb0216025c63e818b0152324422580af18fe02ac079836d1d1e02240aec303190d042e64680a9192203cc04b8c7d0216171c304867d0c060294642818b08960194055836d1d1e2d445e7410b814a32141018c8905b20adc04b8c7d031600bc5c981fe814b02a4648815d1936138404b8c7d089602bc63f80ab021602240528c87025e0c0c646410b86da042a0aec09718fa062c0548c91089602ac079836d1cfe04560578c7f0062022c649841502ce0f9a085c09718fa02ac0c580a91922112c0798e7e815f02a4648863d015e322416c809718fa060c0438065015603cc0ae40b5829a2f7a057c0b5193602bc642809718fa060c04380a9192202ac079836d192a0ffc64587270b92326415b82bb0f62323205ac0af190a02a4648810b016a02a464880af190a025c63e818301e609a41368c87191a0aec36d81850c4902d61b680a9192202bc64280b50217258464440b5812e31f40578c850216322c15d8c8d0152324420681830156021c0328e9b0d3a02d427080c10839042e0548115192102d60548c91081a025c63e8183010e02ac07982b706da1722057c02f015e02d416c816d191102d60578231005e02d40854231815218f464840af86da13d405780a91922326c08ac40d0217025c63e8087030603cc05585c8815f02a46488c9b081a025c63e8183010e019405580f30406322416c815c8153025c63e8267012e31f4054824f190a322c15d8c8d04622f7c08580af09b60adc03280ab00620074011802901822c04139811519120d1464a8337074216942c382ab09da13cc2b18c9b021e31fc04385f0822b02ac16c810b015e136c1188bdf04162bac643809718fa02a415d8c8d022a021c53a427384da09cc6448c8705b2082c575424f89f602ba118c3d100620074590418f817e0e92085c0af192a100c2798c9a815f00c41d6809718fa02ac07983fb082e104464c8c93192a062c04583a11cfe32541d0809718fa01941fd84171932062c05584111926022c35085d30062110c1d48c97078e0f3c64786c717bd02a605484171932025c63e83fb031632541d080f301561044649808b0b9102a601883a5049e385c2ec80af17be02a4642810b1912325416c86c71eea323a085c02f021609ac11840a9815e2f7c1278e170bb2181c73083af01560b940c78c890152042a057c24f0c121a3c1e583cf1902325464b80af1912042c5ca8b24831f0f240c78c94800f001c03d42e584160dac003c00703e5093e04b8c7d049e099e0be8c80849f025c63e80f30251042e04b8c7d00ca02ac018824f04d609b41348c85191a321c0c4808902160db4744424f812e31f405580f30062008c01480c11602034c5ab80d517be32040be81290b92385c04380030bb231fc03c810d021e0ebc375423197b6326c2808200840709ac0178bba8217189c78b87b4816b0adc10140978062025c64d810b0c7602d404b8c9b04de322413c8c85046209ec64682d90156322c0a08bdf049e01f42eb8c808463082c583410b812e326c0858109160208c204bc267016a041c63f8087021604240558b01012e322413582e505ee0e4c7098c9087273214033840d06da17aa17bc2e5016a025c644826b190a019c0838c7f04ce021c05583930bd608d45ef80df19010b960838c7f04ce03cc0c2c60d02bd025e04b8c85005e04240858b0119160b3c10184f920cd025e05a80bd003a025c105896117be1b24648409797b6019c16c8267016a041c63f80870216042405580311d36193c7308097191a1b8c640409781a209cc64381a9012e06146484267820e31fc0bd8c80830b2c0413340b5821604240188b01016a061464882679c260eb2128cc9309b63e8a0c2c0290046030405a80d301aa099c6428067020e31fc04380ab01e6061464d840d190205ec0ae4185805202d401180c101a60614646810b02122c0411882e5190e14ec084810b046200c401785b10ac6087425f82f7052a147c268825085cb00c40838109021602d401480230182034c5808267190a08c427e80d5030a32340338c7f010e02ac07982150c0a16d4172460581821a54166c2cd191502d61b680b485cb32640c3815c8437104c64940b5830a323405a8c8b059a08fa05ac0b50826032a05ac10718fe021c05583fb04ce321403380b50c0a086c64d8e890cee03cc6498c0b1932105c64884e106b60b941cf421b81e6106c6058c98830b041c63f818504361814079815e89fb13f464c840b0c77421c64844fda10e32447ce84051925086e10d836d020e31fc0c28267190a) (ReplayFast.packedGroup 6 0x2df20c1c05f17be083464181ad1f7d02a60548c80821f2ce42f640b1992a00bc02f8bdf01822c040878c9107fe02c426d84f509f213bc64d825b022a04c41068c83191619c43088773059e14cc64682c718fa169c2b181891932172c649841308e63aba098c2d900be2f7c0ae8037001200fc01e86c3191e320c33d84d7035a193c77781da822b0ffc02f8bdf07720b647a840b1821e3244017827d00be2f7c0608fe1190600f4106815d0bb6193c5948201022a40ba017cc89005e32540588c8504d6043e27d810e81633254644802f00e203040c880b108060ff464d8c9304de024c06940b199122cd464481310306321c12e8c950742017c5ef80630162022474486270f6a0adc0c8802f00e2007406081851926024c069826d036a32320c2cc890262060c643825d192a0e8402f8bdf00c60614058c1910306321c0d48c8b191200bc0388131018202c4275826d068a034c29f82990126326c10f8c930a2a2c2a0c8c183190e097402f8bdf191632541d08c89005e04c403183fb082e104420c8c991926326c0c28bb7031631f20c2c515011240020c1c05f17be060c6458209190632541d08c89005e01c403180c11dc206443a68417082210641a28c8f1932324c64d8c81191a0efc045826502fe126a0c1cc950742322401780710262030464581851dc2060c1fd8417082210646418c991926326c0d2808b209a099473081ab1c2906166458c950742322401780710262017c5ef80630182321c044825d0c46189c73081a1030a034c1fd84171d3632640d5cbb7207e31f20c2cc8701261d040c28c928343321c04483a100be2f7c031826f04da326c64684eb0c5506162798c9b0a2a1d0a0c1cc95191200bc03880c11dc21d3420881f0805f060c648805f17be030464a81a1192600bc64380911db2321429f8c9b1f9609940c2874d0412320a017cc910262017c5ef8c950342324c769867b1cc2080c0178c8504ba1ed40d585cb04330adc11f8c7c805f3244098805f17be32540d08c931da619d43418183018200bc1ef8c9a840706846498c9100be2f7c64a83b9030603041018c8504d640bc0178ed90a161ea464d42038262017c5ef8ed30cea18dc0d4825d0b9614fc64d84eb0dce09b475c41b585762c9a0d5c3ff00be2f7c1d0806319160d1464684eb0576069e5a886270f6906860c180c101263b646428c951922017c5ef853f193609940c282091906068414987c3052d068602f8bdf0a7e326c64a8265030a082464185411602064464382611932168c11e8e511f3906461349064830b017c5ef83a10d11060e6488b01030a369c2a08182830b150410f813107f6017c5ef8b010a7e326c64a85a3046608f46438c83034e09845858c990a2a086a0c1cf55191505761dc8b1e8263325429f8c9b026232142708c9109b605747d78c9307d2394c647415d87920e8c64741538792323c02f8bdf16be2eba098cc9509b63fac64380c10a7e326c135902f0262324402f8bdf04c232642098c9302a6369c10f87b90c7e1a141ef4153902e3fac7d8413184d6043c64a412f84b63a2202fc1311936017c64883d10322188202fc05f19122cbc11a8c7d192a32041d0880d001f0ffc0be83b7088a04bc00790a88263017c6448b2f192a0e84640823518fa05f40328403026232443698c970d9e11145ae412f876e04ba098c3d102ba04c464283d10bca017c6448c9516963202098c3d109f63ee41d5405f99022d6c0988c9b00be322a098cc95190203045ca813119222ccc649405f99022d6c0a98f65191e325464083d1192206ac5998c9900be324a0a9cf65191e08d463e814d192e054c2228443192205762f48c9882a7325464b83bd1902100c1d0823518fa05f452884a70bd2324459983550dbe324c2098152826310541378b56825f05f422286de800f32446428007190604bc64d86d10c5a2f7a003c25700d20e841fd80bf003a03041748c9b082a106c6498c9901160d6c3c08b5f1d361a847448e610ba619dc1ce8b6108820adc64b80071bde2f7a097c257082a324c20d8c990f02022c1d083fb16562f7c01e8b5f0bd9045664d841b193201a41d083fb035a06d46418c8704aa2d7c110410f8ed20a12085c417016b02d41d640f3874209dc1388279191a321c64d8189011218aa05ac35d06ca07c2054cc8b016a32240548c94816b097c10a808905b6037c0378063003a09f405a820d19062e3c0d683fb01e6045403c810b191e0174087411587f601bc00e8037007e323c087cd951eea324c2028c9081e70cec079410b875e0ed42038c91193213ec79d40f38bb2186c09840b585b60adc64482d9003a2c14646833b016a322c16782d1058e31f459d8a691fd102d60478e96815f205c64a80ab991602a615b82cf05960b441638c7d09e23232052c20b05b23a4403e409798fa06242f14031992e0eec30887c1191a0b3c63e8445031242a2017c27909ea40ba011c35d0431007601880a9192202bc63f801d07f6102c202802319310076640801d193604541b6802f012e31f405580f302fa39fa00ec0a5193202d41b6802f0152324404b8c7d015603cc01480c1003a322464a8c8102fa0b145ef8b570826324c0458e7e803b02a4648801d12c2321205ac02f003a32140548c91012e31f4055836d016a326c270812f191a09b46448b911929))))) (q (q (q (ReplayFast.packedGroup 6 0x106c0b1849e83070ffc1624175862605d20a9c4f50a8904de1b483a482631a5c22d412f87823c247498b3e824b018c3b341159dee3354182410f862a164a059c1c901660ad2085c51f1e99040e32284c681e7066433140c1937e23144978adb138102a62b8856f153e02a42828a9c815315c4054907b136902d618c81728167401426440af8392243a055cbf1060902a62b88900814b0c3c1a54097832640d203fc151077e31ba03ec4290ada1fac21e845706e2427a03dc2290c8e0aba02fc31f1df500de18c85928063066424e401d88020634350401582063e32008c0e5025d003618b834c8017039c7ac400980ae3652003c0070012321412b826515e1002600380b300be2f7c0048c8d04b2322464a80ab0061002600380b30019001e004863d1922001c05f8bdb192a0ff464d8c9306ca3cba004c00b00123214006cb05002a31f400380d5017a017c5ef81ff040a13ec64a8c811922049416240098012002c01b801518fa001c640817d192a035405f805f17be018c3508e5b0ba600fc03e801d001a323a004c00b002a31f400380d5017e017c5ef8063192a32040be80370d423a242e986770d8e00446478009000a17240f686c31606324201bc089010e2b8a008c00701aa02fc02f8bdf0d8e01e464783c3001b0ee464b8f731921002e00a8c7d000e035405f805f17be018c6468189001a322464a8011190a0aec799800b190500460068c8900223234018c05f17be3964641803d000e02bc00a8c7d192a062406a80631d463f040db8c8709f22d447488b62801b004402f8bdf001a08341058037190606b4642400d800e035402f8bdf002a31f46468189001a37c4642400d8022017c5ef800d007a320c0d68007005f02f40ff400d802a31f4646818900be2f7c031800701aa396c0088c8d002a31f400380bd0112000c0068c87005e320c0d780370062174c739807b0ee6321203dc2bb03e500de00380bd00be2f7c10581ff190900c600380d500be01dc5ef402f8022005463e8c8d00be2f7c106802f190a0aec394402f978e00460088c85192a017c00380f100be02ac5ef4011856e005463e8c8d0312001c06a80bf00be2f7c0318df11e66082c6418c89192a002e00586a11d1217242e98627000a0044363807903f2323c1dc84db1e363242005c007192a005463e80d500be2f7c044800b190e04a43a68e17191e1764363401d878601f200ac015003a030409c802f059a3232017c02f19220074060813900fe0adc0188c85006e138459a4037800e035402f8bdf04c63ccc6418c8102fe018c60a8c8f0e9a069c6434031803a03045888138805f2adc64a801d018204e400380bf00be2c040178c9b02b20b4c1648b4e805f00bc00ac015191100be02f8bdf192e0f0c00e80c10272001c06a80bf017202dc580815905a60b245aa902d06d2174c0fe8035006e01e200ac05f000e09f40784007800e324400a802f082e2d7c64c402f800e324402f8bdf005e00c4642820b002a025c63e8189191a03040388fc7190e095c16c807b0ba6176c739864f0c460a1c58d84db043e320c72883ac812f32540038c91005e00c4642825700be2f7c105801d018204e415b807b0ba639cc0fb84db016901ee64a80071922017c5ef802f0062321410582d9012e01f464783af1e51005664a8015000e32440178031190a095c02f8bdf04160b6403d8c8f007e0efc2f686010116094203dc015000e32440178031190a095c02f8bdf04160b64031835d00f63a240458c93014a136c30080a7875e383a052c0071922022c64984111e3501ee0038c91014a0e94052800719221044649808b0752136c03d40a580be2f7c0178031190a0ebc0524097807e0efc58f407b802a00bc0188c8504ae017c5ef820b05b2018c37c4015992a04dc64c802f0062321412b82d900be2f7c1058015012e32340038c9100e2100c1fe8c9b1926024c7064015803a030403f8138800f32541c7802f0062321412b805f17be082c16c80c10da2001c1dc83ff19360054643809104ea034c0368c7d04ce1bd405340158062321402f8bdf005e082c12b83ff05b20ee400a84db0da2326c1c7800700f6323413d80a904ce31f47ab808f18fe061c64c80b18b6a3352054c031190a02241ff805f17be0ee4017825704160b64053c063014d01ee0188c85035202241ff805f17be0ee4017825704160b64031807b014f1a841d3407b80be2f7c1dc802f0062321412b820b05b22d340c48218806300bc02f8bdf0162094c13c827104ee326c6438c8d192a100c0538c91077219c401884db0a6614c42d3851519321784649403180be2f7c01782d90162094c13c8c9b04e2321c64a80a719220ee403d8c8304fa02a42018089191600c42cc89cd0a25029e0548c95016203447ba84fb191e3ebc05340a9816209e464d802f192a09c4643808904ee323412980c305b2017c5ef83af00f6320c054810b01e63242085c3af08060b6402f8bdf0216136c3e0810f035a01bc02f8bdf003a00dc01f8035191e0dec0ee410b822a04c2054c02f0162094c1388c87192a02240798c91030602a2079c4fb02a6042c64c40a9991e017c5ef802f19160b640588271190e09dc64683af00f6320c64a838f06aa0f6c07980a90f8103ce02f8bdf00c6136c36181450cee03cc63e407b807a083403d85db0c9e) (q (ReplayFast.packedGroup 6 0x1b3407d83590bf63f222f8c91d113a25e22f6c1c91d0117ae40b85450a85155e1058556884f109c4718947113a264a213cfff17f622f40e38926802f01247bf84af0ae60a7480181c30dee0b0c1ac80fb084e005a293c4b30a4e0e6c2714529896614a475244c393f20b5449d44798dae391c36a8a8b1e1d0d9e63d8371098611e2196c3a906ce10e2056c32d01590c060748ea8833f039c0cf418381be060a16bc55b0601047e16b811e8bd303fc69c41af84ae06ba2f2c0631cb504960708124832b06545ba45bb81ca2d4a005c1810015067e0c0819e8603158418087d882a302140a8455784ae1e32245cd9903b5032e065847e85b70a4c16d42918aae0a42180c48b060216ea0b4c19302d1178e22c8a6e8523157424582910049016602a805902ed17860cb82ea86670ccc29c90428baf1af4241902a882310442e7c1191cdd172e1bf84668b933e7406545c78972046225fc589066a12fa29dc0cf0a75160e40f88c48a6702ec7da4219862a0862290c5690852158a28cc49d03261202280d06d087506d621481b4814b0c9405244ed865e02e20dac569036913ae089900303b50f9e27683e7061a13aa056c2a5032e064c05682ea89d7146428084ea8a3313b41f3851588d212a2280c8ed13c62994820899c89fb071c78c44ed89da0f9c533806d14bd13e601b837289db13ac27684f1933a41ec47644ed95320f9a275c3e709c32a6453144d18d461ab428c44c9882210ea1f7c3ef09920fac1f48cb4899336dc1fa8cb687df32e46e483ef1b7112fe24885ba88df11bc45f449b9ac63fda23cca8b0ded11be0e688aa85cf0aa417342ad9536076a0b4c74f02d20ab46c6434b838e2b6c1408764803300641a5436b80320daa1b4c01906d1094600c82508233006408c4009803200220cdc019033510c600c8f94885b006472642a980320aa2155c0190555107600c8ede882b0064706429780320a5a069c01901a500d600c803488230064216440d8e7e0582203c48b1bf50f9e5238e3714910f7e0e484ad053a3c3c68a43ad865207fa1d1c45707430bc4705430989060c22036c48b1f1d009624585b68033006401282f3074101861da8d90804b00940308d2a80d70c540f8406180c200946614061804a1f7401285710e6e0064035806d206e0bb408980610ec230043bd4331840e2ba2191c66506450b8661c8c2f040e3122166c3b51a7501b6231806c81931cfc73e406d80da01ac0ab40b9862634da038c31b1a1901be1ff839c804f148484040198032009639b8be7004d0066030872f0ec200640e487a50ace07143a585211f21006600c851f00c20c441f2879e80330e8403082cd05e234ac170876106620b543d280b901920a64012801903ae01bc39782811a8201b4679806b184e01c46a886fb056e14143d381df0ade07ac36b85cf1c8e062415a8d531fb203d476842cd8746018416687ab0ef61d840308019004a1e8482c83a10b320184397807100de01b428685090f4a1e9c0e481ed1a8a1f4c67842d3853a0b4a059c4ad0165009e235850f004d0e8e78183a0859b0b341d0c737074201b4035846b02ad0d0606f80e106810e86036806b02ae330c231873686db160c2cd42e18f0e0b84285879485c30e84038806f05c20db41d18d591a8613846b043a38f0e143c3f0872a86db0064012836d0f0d0b861d1806d074201bc1d6831b05c21de4291856f0f0e143c395879103da077c2568f88875b148c1d6877918f20e8c700879c875b1e1c1d0872b03da143c29f905b20bd0e8e1d6878687430e843ce83a318f20bd21d6c5110f310e9e1068c3a874714443c343a187421b5c35287870eba1cdc235878700e201ac1ed850f0a160dc43958791066e1e521d0c7870a223a7c3cc43939a9e16646aa428f9f5a0a3a026c04d010505960b28fce81b7036c65c80e91965036e06d80dd1b3d063e1ae83cb031d02ae15280aa86f7100c12d853286db143c0ee436b8ac60da6218842f00690c361788585203102ae055830c8697024460c4337895a0724264430981963e4a017c02f01050bde7a388cf038e072449b42e98836150a172c08904aa3a2216dc3270019040e14081c702050b662318438835306a419f42d38ae63a82168cd5f1b42081c6c342cd8b1a0bd2164c05d09ae3b32163cdfd1fa90b160e48eac852340c423d411f82122ee208cc119023e00d2127c17b049d06ae2ba81aa850b05ec743412f807e04ba007c0e7001d09ee07386ce84f30c5c148427787fe2c8a139c0ef161d09c606b803884df0a4c786426988823d3a130c58d04c1099e0358e8284c70c5471842618ada1eba12fc30f061109761538478812f11dc04b425180b238fa127c0d9033908fe02b835f070d054606d8e8c80ff01fc0a883bb076e0ecc632407f80fe08fc1e083bd18d908fe6ed83c318c501fe03f8ddc846b351c6e0423384ee0812118c65f057d08a62bf8399095a08860f684e6843714d45f042198a3e0a4c0c38d18840712b481041ff862e3a620fec6a5095613120fcc4631f1507de2568c0c83e3159c23741db905e270c4e58df5135d06de25684e280ff01fc6f441b59f063c520d7c2071c4106ae259852509c906a633482be834f18bc10841a18d6230320c8c1cd0d4a391c0c6d093098d061e0ec81dd0a3e3ada0c2c3d5070505d60cc85b502ea) (ReplayFast.packedGroup 6 0xa9431f855905c6078c4368871035621aa31fc63f10e119a61cc863d868618f461643258a1e0c92332cbe1065214fc3344325864a147418783e4864b0c94149866488fb12047cf847c8ccb0c940228fb11fa23de42f842e985d212722d5c1490b550c960228665061e0c941a4466985da0d3a332c2ed008b33fc33488370a3a005c2b38e1b0cca011428286691ec2200433d8810808b19a428780448ccb19a433886650a0a3d842c786d50cb61b743598017100221b443581f91d820c6c1938f5b03da2a52332c5050cd23d842c786d71c8e19944004671904a19a600b810f0cd22a6441488150ce215cc41e46718b223924338467b9d0a2272338c89d107919a654c88048ccb2094408889d106d191e0e290948c8b3d944b890a28c7f3e6436a8dfd10ca21b44358f7708f50dae218836a8bf714fc2fd463d868630dc1038c468bf703c4216422b8456380c77d44d189a23ffa0b9c51f02e5109e2148291084d130e65d85fb098518863108a4c82bb00f40ae463b9126341444a462d89063e4a166cc1317ee0efc1664627952e33ba312c0d11a99188e25684e30e36131a2d5cceb02ed0f8e010803301260dac1f142318af216ac11886ee836f1c6c0db462186ee2a32308c4d70a250aee6848db105763612303c3b51ad5179630385e5076a0efc6ea46079ba631641dc8dd08c03315c66f83b519c117ee1df83b91b4504865fc8bfc822304440908cdc8be3147425c84d88bcb316c1d88c5c897b12f42f8448d8bca30ca212c48d084a1b1460745f19b8641ac62945e59b020ee46c2439598d20e5463845e39d463f141a643a7874e1dfc618820b1aa90e9e6bd83a71a9114a66188d6f077235b227bc05b071113ae1c1807e80ef095c03b428b9ab20ee46ae407781c2082c1458ebf00ed018603084ea826f13dc09b4527985a30bc1d88c2a89d713ac61c428f851e3ffa275cc35076230da030c061077e0ee46c7406180c2364a261cc450762311a212c3bf076a344a11ac235084a366c62844bd897a31441db8c4e897b0eec72244799e763f4c76244258f0a0ec462643f38c5e084a1e2cc1b18450d9e42c80a9110e21cc6768880868310a4304835f0901026e1f389a2802f005c04d88430682026c00b8a011bea27ba1a0c0171412026e04d8341002e20da04dccff01350d0654c83668137026c00b89eb0136005c1b3883f1bea27fa04dc367002e026c1a086d70d4a408c1b8860108c61f3421f811d1075026e300846301360f142b88838878b39741b887cd10750d9e00b836713d220f44fe811d1b7e18421b3c01713d220f408e89f70ae227f43f58fa508ae0dc484f8a04868316442b884c31301005e00b8341078a33fc54c886c8683005c1a08366878b0d0400b81db078a225416a881a878b0a742b98ea10226164436b8e471a1617c416a896a86cf0dcc4464341802e0d0443683670ae6164436b8e47002e076c80181130682371c44143678682005c44643418682005c2b985910dae391c27580b51532005c0b18a7c8683005c01b8a8283f312cc2928c0c8387147c805417397ca107484180d2808b265c22c89a4802f05cc022801703f22a640e141f993523e844ce85cb105105ce0fc8017008a05cc287822190aa116443141f9808a05cc54c85730b221b5c72390030226219c22b87eb10f901160b98045002e141428785730b221b74359886b10020884431886b07322152022ca99008a05cc4144045953205cc2b981f90b22005c287850510b6222c259847906e221d42b985910dba1acc29484b3212a1b5c7239003008a0a7436a865b0cfe049c1cc852709ce0f140f683410e0617920b9ccff002f0d9c00b81730387269422c89971dea26a20b9c5fb15023bd42f18a4a802f0d9c0b98825002e21a20b9c36702e626ac0b981c306ce3bd42b985910dae1a9418ec489132d05ce2c681c30ae6164436b8e472006044c77a831302e605dc7db83f28387070c1b38a8083870d9c4d480178ae637ac84f80490b221b5c35b8f7f095e1b5432d8e47053a400c0e186f70586005c21184251e39026e08e8ef50135049e18e812705810d9e1b38a990ae6164436b8e47097a25b4488889d138d12f62b984af02ca38121b3ca990b1a0bd41b384bd08ae15cc08e8a99087e0dc40ac8e5d07ae18121b3ca99006e222401b85730b221b5c723909f06ce20a2302caa508b2298a25ec8890bf620a2213c58705af0b5c2b14221896608820fcc1f9109607e421386050c0e15cc2c886d71c8e1634231850f097a212421582f50ffa18844c7889d1289188622c85050752370c1cc88528c0f173442544bd9c8e39bc08984bc8c0b18140fc884a8c0b109c0fc857308c61814089843f06e2397442846058ae6164436b8e47097b400c4104427909e07e667f81f887e70bd471e41f98c0a3bd40fc8a99097907e62b986211dea07e42c786d70d4a391c21341f9813612f41f9860681370c640bb809b03f2118c81346078c0e287a310c57302260474600898c8c0b181450e460789122852302c5730c0e37e4302900e8c0f181c08e8dbf146618460b186098852328c38946078ae6163c36b86a50c0e28642448a388c0f3e5c302c46706e21a9481185cb147118064f5897f20f623422fdc5730b221b5c7239003212a1b5432d829d058601142c886d70d6e12bc7bf8e5d0386))) (q (q (ReplayFast.packedGroup 6 0xab2237c1e5002d0d9e1b3846e8b7b0c4c6bc80590e6916ce25684e68b0713cc7e945778a1a0f9a2b1c589093d15162ff86730896102c8538ce28a7700fc03c908b01be34b2115c2810455140611985451c6513362c2859a89730ea46e144b78972355a258ce85056910c61d58fd31b790e5638b839507720efc6ef44279b52369c24f40a3803e028a1f6c57719821bc467642fd885215a47c18a3c85cf10a43e6850106fa0aa417e42c1809e050c17341ad835a0b021b3c1c9038e24a2195c583103e071c497431d83b6073445a41218c020482161cd671ad20ee429342c193e23f9c2a14221819a14ea10cc3a5082e1292070c0e901c231420f4c0331a05079611084c103ca0b6c18441e5898207942b48ef106110796110831d0526009400681c106360864543856d1d3e380477386d70daa103c3528e470cb63ffc48a81db13de0a747ad8d251e32381426682c3058207a40f2804701ea12c429886c10f76171210cc31d05260884006802509820c5c0e18059043202647b5841509490c76260830983b2009216bc58d0a250b1e40f81bc85233dec16386a2844308840fe81c1037908861108833104a20a42b481fd03823c644168427104d08862b681fd03823a7c70286d7095e1a9472381db108613346928371022621b47d2888283fb07f4022888903fa011418e886910fe101c44a88991d3e1b546fe830910d221fc21485690e323304449825d0976173a0fec221063a07f419783670b120a44054904311060b5c2c88523095e0fb47934221863a08840fec31d054a1044195843103fa0b5e44180a91cb907f605082d71146226c74f858b0dae07f4290443185aa0dc41bb85cd102620545f4880e865720cc41488271d3e10a436b86a506560284262882d0956162c290432b86e20ddc804882285af21ec72e42918ad210a414882d6863b009400b4279854a1482137c0650bd1066e0738b98804b09bc012831d0a3e0a4c7f88279001a0cac0cd431d804a0c741b9436b86d62422012c31d004a10c418e8828886341ec402431d84de0c741938662863b16340228ef50a2500960228889008a09bc18e85870a6a009443f431d808a21a42c68be70a250b7e29f85bc84df0c74022843104de2b4c83d891884df158c16f826f1a023b0418184b68ac70b7c087843110e112de18a895c88ff2bec5d2820d16f110c616f82930a3e3b0418d8e010a46150a18ec31d139e0c7454c89b2863b0b7c2188e9f0dae1a9436e83150a3e0a4c0ed810f0d6a14944d6850b063910c602289c7153201144d542df85be10c423f82d520f622e223fc431139e10c416f8a990ac5118e7ff81da88630b7c2318431096e11fc27c44b788fe0d9e1b3880488ff119474f86d70d4a41ec5f388ab091222d2218c46305be12dc23f8431118d11fe16f84631d3e1b5c35285b317ce11fc45f45b3886212de4988e9f0dae1a945f3892908ff12240ed446385be01142318465115a119423f4463925618fc218ce9f0dae1a9483f81da8823118c40042df808a0b7c56982df008a2a6454742df85be10442c58c611f61104616f841108622a6427c4411808a104474f86d51bfa1b5c35b8e47100e20ac5f6829b061e18ea218c04510d239a453d441192b210445f3896c882325dc4a689791d3e1b74359856d19da258a16fc4b7008a171c16f8411086222c216fc045096e171c16f897505aa262435381da85bf011425b82df0c8e171c74f86d70d4a40541b884650b66267423388288c8f011425b85c702ca06f449845c79222171c74f86d71c8e05944e38e8114090b7e25b804505be104474f88f90dae22b40c888c685bf011416f84b7896e011454c863f11fd19168028c4a8c7f23e44568465118112de54c84b68b8f2754508864712f912de25b8045151e158e4af82d5136512de54c84b6897330a41da8d58896f011474f86d70d4a12dc25c84651dea16cc4cb44b99d3e1b5c72389eb113a26aa25bc95908ff41ec4954463a0f62092218c465118d104645c892105aa233a1b5d07b13790d9e83d88288683051c21f4325994e1b9216fca8120f626a20dfcf471345011628280448357387c00c404599fe06ac02281bf05be2a640d542fd8ace158c2e3843a85bf16242b382a5187a0cbc6fd9043015a106c24c84291ae21484683836b096e0e0408c41bf837e0b7c287885b08b221d20fdcaa914c906fe0fd804503560c9439081bf110d07ee0228e9f0dba1acc0d5850f05be115c0fd8ffb0f9a06fe2b3851d0b46143c1c0837d037d0b7e16f889103560bf4192c51d09b2157416c42fd84c2163c36e86b30a1e07ec0d5837d070214741f28567008a143c7fc81bf82ce10c401a8645037d0b7e0d5901105be12e425b82fd064a21f408cc1191f490c961c0843102ce21f217ec4b70972157480885ce85bf143c130858f0dba1acc16f885b111a222c676887482cf059c1a042df8a3a13640d5850f0c8a0df41c0901108220f940d5804504c2163c36e86b30ace06fc0fdc367110506fe152846308520d0429082fd037e07ec16f907302ad088611088668357339443381ab008a088620388648357143c192851d04420c940d5851d0ace0c6c4328cad0b460be423f84831dce21c20d5c1ab064a1474110c4d90aba12dc73d82210c7d06ae433851d064a01146568261044212a42c786dd0d66) (ReplayFast.packedGroup 6 0xe0018caf044a0202001cd850012362420080030cea035407580ed186635d469480630016047c6be834f067609640cf861504720074772878e801736140048d891a5203b46ba80eb186619d406a80bf19f61cc430c86150c3a3a442a2868f0a7636041808d7f1e3613cc6c54009801235fc6c28683001235fc0018d29002a19d406a8c331d7614ea004c009186603ac6578d850016008c007400b9b0a34a40018015001230cc0758caf01de35d465e800b00470fac1af8d82802b05fc0be8d7d023e33ea007c0eb195e000c2ad8561016e2e0402180411a86333c0828266801301cc00781571a52003c67d817d00e6018c0018d8501aa301c6c083ff04aa03b402b8d7500463a441728d730376005404580871b0634740868008802b000c0398d29180e360412a80ed1aea018c0078cfb02fa36141ff80d500ae008c74882e51ae6005417f8d7c804701cc0018d85022a06c47de401580e634a46038d8104aa03b46ba8d8507fe003c67d817d00c60cec2dd8b8a801f01cc0318d29000619d46c280d50176047c08481391afa0a9c0078ccf02b200ec60380791b02174c1ff825501da00246ba8d83011616ea007c0030176042409c82a7023e35f46948d85027e40f46c38d8301160ff40bf8d850dfa18fc30c8d75004603b4657400b800602dc1138d4300ba0aaa001c0391afe0f846c3818f18660d4c6578d291b0a03b46ba8063001619d406a80bb016e2e043098d8107fe191c6c5825b0602003c7a9868719f6000c01d803d0b761a842e08ccf1a8635f40bd810105ba34741b1825108ea0052323cd850c2636041ff8353195e0f846c3818f186634a40768d75001619d405f8647167e000c31f8d7d0b6a12a4018463f80c616ec31f46479b0a184c6c083ff07c2361c0c78c330bba1a3c3be4613807235fc05f8b028073063c6198353195e36140768d75001619d401c853b0bba1a3c18083e91b16360c1b284f31e790d4e1a9800a831f36140758caf07c6184c0c78d808c2703ac6578d2907c2361c0058d850c8e35fc1f58d8306be05b468e817b0c26056c0af8ccf01fa19c2309c6130d1e09ea344c4450ce304ec67d464781d616c60cd8cae87c70fd46bf43e1801604dc65783539b0a0fac6c183f51f3e35fa12accaf18663614011861907ea35fc11dc24f07d6347437f8d82826f04dc6c086751b0a035407580ed186600e46bf823b022a01e401d8ccf07a6191a11dcd85026e36041ff867501aa3d4211cc31b067616ec1a78788807303ac6198d810cea035401f80790bba1a3c6c283ff0cea00e209bc00b017e2e0409b419b87ea361209bc3cd026e3cea040c0811b0505761f58cae801736140058caf0d0a02066c280bf07ea349c6bf40238cea3a44138400b804636046c4800b1b12360c0458d2901da35d40348d850cea02040cd8d72810303b40758d85017a020408a82391f010456619895b02ba350a040c5dd0d1e0202005cd85080219d406a800b083d020633a8d85080200e606a841e801734a40758c331b0a19d406a868b0cee002c0768d7501d630cc6c280bf1702096412d82551afa362c6b983e1183a40c41a983e304761b0c2d884db0229008e6c480390046360c1b28081195e03b433840819b1200e40118d8306ca020461980ef0ce335d412d8a1b1b1502066c284010cea03547a8867504e1008e6c284010cea02043458e91004635d407680ef0ce232ba011cd8504b6362c0119016810319d46c283eb195e03b458e8d74807336146c48401007232bc07580ed1aea02046198d291b0a19d406a800b80c61a2c3438e910016000c03c40818cea2c746c240399a5202146c28d890072002c040868587d6360a040c0631866020470740398cea361406a85d307ea0fac6bf8d831c1e0f2c01c8c328ceb361405f83af0cea361c1de83b71afe3ca46c046758cea02fc3428f731afd1a166c283bf18661a0e075867f87ea32ba33ec3e91b0519d66c2848d1b020ec46bf80eb0cea32ba33dc14319f519d66c280bf07d6349c6c1467184e230ca323c4370b8918fe343877c8c7733dc56d422b86260a940b180b906160c6c10a822a8c63406c56d44ed89da087c1b9886689db13b44ab88671f4e2a1453c88671cd207944f48a81008a070484a89a889db219c3188a8514f218ec27680b9150e0c6c77384831f362c24635463b8c62005c54246378b0a24e2318c9571f4e219a2ebc5d70f45188e22b840c833709540cd460195aa2a6454945e981be39b2275c4eb07cd171e6cb8dab041631ca2e2c4d707051176220845c89cb00ec7a9445d876609a433c869108b913460448f4a82eb10540468174868f185c3068f1285df22dc1778987068e24d2177c91f130e25ea052c2ef0149131e2bc82bf12a638ea10bc281038a1dc20f5c1ed113a0a0431841e79332079c5298cff10ad079e2e284c107ce296c7f28a55095a295c29288eb0392131c268828f0c461a8c35582151e221a7c31986750cfa07e427286370bba277c0f581e71f62085c50b8281020609c410945c591d626642828a5314ae12bc0e483e714b6331c2848a588a530cbc2dc436b8a5241f41e183b718590c762f284c306760b320fac0f50e1906be0d281af040e07d203ec11d153200dc03e84570fd60daa03ec2ad09820c740b2832b00fa38dc17b431d83b641ec18e42ad837a)) (q (ReplayFast.packedGroup 6 0x1bc30f86788027004c00740278286361a00ac03b167e3a4c380400f8012360c00783fd1b09003e0078d87000a333c6c2801509ca30ca00acd850012360c80b83d70082009a007cd89001e00e400a8041004e123201ac6e30b76192a013c763195d00560028ccf1b12012c619803b01be01e42e9860b1d22009c0078d81008232bc02b801519f605f4026819302b6347200acd89004e01046578057011a00e40f3800f1b0200246c1840506b60014667804b186600ec06f80790ba619cc1cf857b1d2201a422b808b00062e040cb804d02f600540bf8d1d1afa041c7db841505ba362c1b184dd006a068c2df80f901f61534229404d811a00246c1840500d2022c00186a104a601340698d750836362c2688fd71ae5012e040802680730f4c013cd7f00170024005400f8012360c603800f1afd008e28c8496801300e46948d8501ce00242098052801301746c28d2900460014667804b00123604707903b079e34741428c3280130174002800918661d6c67580cf016900266c280271afe422c2ec861b07fe01a402e8d2901ce024c001800901a6094c043864d1a39021e043817b0bd101766948d8501ce014e6c48181033a009c6bf80230c323a448458c3300a6031c6c04053804e35fc30c8e91211630cc33b8d89002609da025c0271afe0ebc1d88e0f1b01009e0138039808232ba013c02307a6015c001809f1bca0d7c1c28027047d008e0028041195e029c025802300a635fc1e58096804703546c48d871b0211040538005199e032468e80f7007235fc6c2805d0045029e06a80a71b1103567cf8d7f00a734a40028ccf0192347407b8fc90bf2014a064c0c91b12033e23b8fec819336146c38d290302039c0ce861d0d1e017437240a79b0e00146678c3300761ccc6c2409786be1134711405d876e029c6c040419b0a0f8c6c2868500ba029c6c28d29008230cc1e58e0e80bb01746c38d851b020fac6c1835f1a520fac6c180dd04f61a3430d819d049e060468e816d1b1101766c283e300ba020600183d5214501766c280dd18660fd46bf805d04e217741f5868f1b06020476e8d8081030f1c707405d9b0a1234053868480a7001466780f702f6183c0af403984d217dc7e4401d99f603d467140138882112c33d8d868013065c0048cfa801719f46c24005802600146bf800b1b09003e1f48d84800b36140078013000600141af8d831ee20572002cd8100a630cc0028d87076e007401c8cae80a736040028d87076e1a24011c3d703cd003e6c2801d195e0fac007401d8006004c7a44005800a361400e8d7f086e00746bf801300063dc473b8023195d00162358004803b002c009cb81002632bc00180530191004e002819b1afe004c6198d291b0a0074020c0d704e201742ec90b71b11007625484a5180e1232009cd291b0a00140cd8d7f003a05246c384a7008236041db83ff0ce205f4398844500261852020c3cb1e71007606c8d28801f37846c140098e6234a2002c00f1afe01046c38d8500120ebc6948005079604ec6c08cfb088a0ffc0be80130d0e09ea009c6730bfe0e74009812a800b3614694801d1b12003c6bf8009075e30cc002809700ba32ba002cc331b0a34a400e8d89001e35fc00483af00ba0014657405d84e2176430d823a800b30cc6c28009075e05ac68e817b0dfa186430b8e910c1a2cfc002815e803b3614004801d19f604ec6198d29075e0c94784401d9b0a10040208d8700120074619808100b900766c2800f1afe00241d783cb1b020074694405d875e0172040c44303161a6c243405d81c6100476d400f8082361c6c2800f1b1234a402e8cfb027604bc619405d81ce017468e80fd19510176005816b0cfd003e694837100823614004800f1702020467d8197027630cc1ed908b1c3a176479f861b07d201746c187b31a3a0d947d18473049e384c6578053055102066c280810015025e0018f48810305f46c286fd07ea32bc0b583471a3901060048041079a360202ec0970cf9010600483d300810136001801104b2362c20a8d7c808304fc67d8d291b0a052461983ff01ce000c6bf803f21160d5460a85d30baa3a442ff83f5195e010468e816b1e9101060c18449089e05f403180e7010e03f473a85c3054612d43668ee30cba18ac15f401d81ce151430a87308017000c0054009803a000c0048f490b6235fa00ec01d001235fc6c2867f000605bc0b5810b1e41007600e800f08e100766c3800f1c5600246bf80031c1600746c2804d07d2360c2098a97093900766c4858d1b0e00246bf800308ba14246c083a90756166c01080cf0b0a020c67740098006016c00e8d810082361c02e8d890882002202ec041001e361c715801d1b0236141db81e70d1213343134041801e11c428683828013079c1dd8008803b003c02d8f24801f36140078d87003a010400183bd078635fc619805b0105010608e885a803b003c6c38d85008235fc3e6805d1b020f6c344801c80bb0fa47118d82803b003c0208d7f075e361c6c2805d1b020f44619801d211501760208d7f075e003c6c38d85026209da020c3af001e361c6c28003086a0de41eb83c91866360401c8caf0a563d2201cc2710bb2186c01c84411b1234a41278d1d07d605b46c1403984e200762ec869108b5003e21b8d7f1b0a000c08e800b9e9219fa004c0831865) (ReplayFast.packedGroup 6 0x1ec21487ce810b1f6c03dc039001a01ec7bf403980721f9402e87da8073003401c807b8d721b640ad4039801a004c19c801700720e342c5808b0112141428d84ab0f960a9429087b68073022c04484b30a35004e0068039021e004c0b6816680270034009803900f607940ac8e9f010a1fd2009c10f001a01ec0b5803900f6003474f816d002602143bb416d801a00e474f810f00f602143f440138392073400680391d3e01ec3a480130e45043e01c810f001905ae0f2803902cf1e0c2b98166810b086c04241678b220032087c505010b077c1c6403980f61b5c68881670c860214044816b021e05b43b78751007208b20b6c6b70c8602140448f7f0eaa2fd4392822c82d71adc3db8f7f001a0794734871c82cf1b5c00687cb03ca059c0e086b70d4a3dfc231819104c61d520b3c025001901ee0b3816b0f2601ec3af416b8382011400641678f2e05643c98cff0e150576006815b810e16520accfff1f5a3dfa03dc1c90e5900e60e2873a801b0034384800d0072056c02e870680730c44850871f001b00e403d800d0c821ab402e815c801b00e40ac875700f600343cd808500ba1f9c80f874482b300e42e687be80f71f7c01cc64902b100360ad800d08da0052006c71f00f600340ad851f052600e404c84a502ea150a03dc7570fe61dd40ad807b00ba1f9a03dc08501121db2006c7751d82003413e808501121d5c3a281c500f60a6c68687d082bf005423484ec82bb1f9c7bf87f282b71f7c38a81599f4e0dca0abc2d5016904fe1ae884682630bd41f7412f8586149c1df8606824f08246b44109887e014426440c98c8a3aaa029c4d50211002602980091371014e0e48126802b0bcc00a8649019100562cd8559002a19240ad4015827e1444286801501b20db472984bc802b05641b685111ca6390409f812f09820764029830f026200544ad836b01c500561878014825f0a740ab84ad06e204bc15886570d52131209fc30f027d055e2cd85590c92055c0adc43909d9055e3248157025e0db4720837102b214345038acf12de0a740e682b282b31594778415786da032454c89ac825f04bc32484ec825f044c097413f9eca0d42098c233102e0d22097c59b0ab210ea095c02500ba0762093c1c512c502a62c4831114260cbc49f8dfb032606ac2dc408788ae12a4043887d010e13b422b8ff90fd61f340898371015207ec05a82d31bee336c302804505ce07042b584b0815313b43e6837108521fac7fc856906f20dfc44681fd02ce2224128856b1cb9021e27684571c5e13b422b812703f6047421f8371015239740438604824f13b42e58467157e02a41b88e5d1579047e2148fa5047e120208ac42d01a616e41368542821b300c628410b853a412418f9071040e131a084c51f03b1041625685ed0392401a080c281038e18c207ec63b1df503e635281c90ca503de18c817281d715fc09340e381ba192447640df8a1a036206ec7ff117e037c0e080dd11e1037e47788f1008a0f9c06c88f3095e15b47028e5d11d215a439f836681bb06f406c805d11d903662708a4a81af1fb450540c9918e14444ce85091392143406440d58a4a076a064c9c7136e12b481086a30d3e08a4276830d130902d627680b5006e20a2063c28b1851030e1978662816b0dcc41440b18f9a18e47d240ab99b2166467440a783920a040c883f2813f0c34276409786ee07247b485ec80f3391c2f6406d83ee1c6c6f9405d80f238dc286806d0a0a18042878cff00f20174450885f114a21e467686af0d6e1af443783dd0c5a0fb2036ccff008a159c28e80790b4601b404b8505013e074c0ea8315002e101c4388e9f0dae1b54387886b0d6e37f41b485d6813f141404b806d00f2344400b8407013e128c22b80a70ada15bc44f40a7808a14140e0858f0dae190c43888011022212c4358281045e0fc468b409f80f2344400b84070a0a025c036848304c2164436a887110d637f43d1409780f210a416c808789ae0112036c07910da01b403c886d085201140e0850509ae098421c843d08ae044c245407980f21292040c52503f21bc4690407999ca143403c851d0ace3e1444240798a3a14146888079084e021c2a140799a22005c28280450102147424784910666034c7c080971e5601e42a140979b4a02aa043c2211dad02067fe850f0a1a141400d802b010e36b40eb8080810f159c39f87108103030c0158201005a03141d280b70036020c02287ef0f8e1d1c33487ac80f3011428e856700f208f42d1407980f2369c00b8da90ac614a424f40799fda011426b85670a3a3d0c7aa83ee80df15d467c405d8aea15ec55d4053924a22ec45381cd11a9013617b892112fa07144ea404b85de2db2020c55505f6168a01dc59f0aaa0c2a01cc317049a0c0c837402783da000a00ec8790732217a00ac5411e41004e1948ec0801f0f24729400b8786354a004c8c3038e24b2001c0031a51001620d80b080070014667800f03023614073819d0c32180c0018d8100120072001c041195e002c6bf80031ee2015c73e8319002a0d740f88386801336146c08009091a0edc01340098012360c1ad8e910cee36140738005199e01bc0098c43186500566c280091b06405c01c8d81075e003c0c08005199e0f2c00a8c3280730ebc0078d85030200246c1835b001635fc1e98d870882)))) (q (q (q (ReplayFast.packedGroup 6 0x40a04cc509007100ee2d080390076028426083e70132254406e89e5053a06fc01c856514d612bc39e8a4f06e2079c71284210872115c230840d10b50376050809909820f9c01c88611cce0dca04cc0e301420d9c04c80dd0a2a00e206ec08d1292215403a8a4705021dc411589dc811b00e4179808c814316848508038811b168482b403b99fa036201cc039011a028406c815b0dae1a9401d81db20462a64013403b8072028401d80d881af021c0b040a180ba023604680d919fe216a04cc37310b502362788038807741ec06e403994be2684046894f10be026406c81cd06e6058c05086210706035c01c803a81af1ba420640a18ad2188c24d409999fe217a046c51f10be0c641f28a4c80573394015405989da035c046815b0dae046419984bf014238e402e831901ee1cfc0e1800101a6016404c81868233017471b89a714f606444aa40d79c6e2192060c46b07b502862768e370b0229fc2c4808d802e0216046806b011a33fc04680a1064e16e46978567061e02140b4825e8143035c046c0850b4a02341d7810e811b0b5c29a8f6b0611021618783270109022e2c1854280ab162402a4029806e00a203cc07914e200dc43b407981162abc4dd8079120e14440f38aa71cce028203cc9bb01162abc046860100f22abc0ad86d70d4a3ffc55a40a1812e27ea046c1c9120d022e43b805d06e501e602e8aa680eb13b446d805d143e01d40e4898c80eb01d4512815b0dae1a9402e8a1f011a3dec510407580ea144450a407580ba287c46d808d0182399c51089d703da26340e4857d043e12b43c5808b014201e451380750c5e1974357820f1c6a303412d83210a5a055a060c05d143e250c4c680c1144a023451088db15b61aac32c889d1cce275a060ca1f1286023451084fd11b5024636b815a811b0234331832f0a0a287c2378509144902365118a27131a141450f84af0a1202346638a24811b072446d408b895a15f403c865d0d5e38d48068c0c80c307b42bd829d1d02195c32886b30cb613a202ac3350bc237b2015c02900ba13b2014c50f0362143406b8d110a3a159c28284310e0a00a40d5802b05fa150c0d6808b00aa06cc030807f068201fc67583ee80c33fcc219806119d60534160813080c3048411a84c300c2051417a907904ae0b3421285fd056e05f40cf800509fe0e5202acff30b4a075c35f8055009e01fc0908235098601840a282f504ae17ec21282b702f20cd407a81290bca0c74191402b8a3a141468884310e0a00a40d581b10a1a011426c85f10aba30140158091011a297a048cff9023102362a189f1011a33ac0a1814d0abe04c2046c12f0986018410388088057157421c40299a2214340d880d70a0a1474218838106fa18440228029099e01740158a5f05561482015c60112e6245c05a8a3b155607140b540298c02184401580910052023405b87ad0e8e1d643e380c11c120e641a182228363035c688851d00ba14fc3828da71b5216e42db849908520f9417c848081af14742c38d110b12005c2c0805d0bd60bd406b8002835710ac1b7403583b207f2006c00d0069069e0068f2c833f003431a419d801a39b2092c00d02490046006801083370034137418f801a39c20c1c00d04fd05fe006903e82eb00347ef4173801a332a0b7c00d1cfd05b600685be82cf00342f94159801a20620abc00d051100c620d85b5006104566dc84d71ab9031e05b90a281831f8c10040a78c4a00c2013c377132d002e260815703b21424195800b0b4a05640ab8dad1b52369c0878581004e029c2a0811501de031a053c5810a82166408a80ef06d5009e2d2810f075e11e2005c15902ae169408784c10a12009c4c8892f03b20cac06088c50d560a04319800b0425009e0b381570b4a0cac053810f004e3dec3558659098207642848159075e11e475589d911a605ac4fa41678746059a0b5c281073235420b3c5a5021e0ebc28481570656029c0138479098207640ac839302d6059c6b6416b82ae13042d281d906560e4c08783af0a12029c013847902b216646ac8167873224041408a28804f160401383a10b32404c78284ec804f16940ab88af065613040ec80a7095a043c2848501127a01e4013857d014207b4357859909ce0eec6a440a78a1227040ac81570b4a043c2608a3712d207340ec890d014e0a04005c00b072505760e68ebc81e703cc81441598b02056472784ec82b3160426541578aca3df2087c0890117022c08783e70a2229fc5f38ac0821f143c2bb8a5e8117022c087815700d6266c2c6894b01ba071484a866513c1055e045850f021f043c43e83ad03ca242c4ff8e9d137e0a7436b8e4717da0b6c4b3410f80ba3bd41f340af80ba21fa054c9bf00ba26f2045c08b01520f9c02e8a5c8153143c0548a7b17ce2af2054c2c7125e055c54c89a6811702a477a808a81530f9c02e808b8152005a044c08b159a02242888a6081172714057808b159102be05781bc8113243c0448acd01162b2483d89c4814307b403c81c9034d022648780891406022c5648aa30a122b2c11486af00f22712045c05d158502267338ac2810b3ff41a682df00f7124c24a8296807316f45b84013872e0e6c0f3400d80f6057436b87bb007201ec00680130672005c352808506e20284262838d0956162c13c87ce810b022416c80848113) (ReplayFast.packedGroup 6 0x161de80388003001400480010b3a154c2a180190902008c2da81991dad008e2a980050032120400480010b3a150c20d8049009a15542cf8565069a3bd424c8023032e015485c82f517362ea4001805716b100660008049006216742a180090b6a024c20d8019092a14e4069804d0116153c2aa859f0aca03c41a681d107b60b8c85c82f517562e6c5d4813716b200fc19d8076806300042ce85430092002401d8ef5006100ee01d80090002167402684830a9e15542cf856505d20d340cb82eb05ea012a01dc0190092022c002855308fa030200cc0090092006477a849680330024000859d0a8600142aa859f0b6a0c1a002c009019e00240c980010b3a00142a1801901e202540248005007a013404e803b0002023410f859d0a8609d477a821d06e6028a04ec0050012064c75a8009000216742a180f1003100f62b385691dfe013401e8371000a0854024850b001200042b4859d0a86148c20d809d00b23bda04ac005009a0854024850b001200042b385690b3a02541b885430a46106c77b8059013a3bfc01e409d8ace15944918d4b123d025657b80a115f100162cf85550092142c0048063000a0c12031c0010b3a150a026c08b00920ebc00484830002159c2cf85690b3a150c2858f010a4627c42f58feb0492007c019804d15ce2ddc5b58b731fb22da45b6806307fe0b3c1658b3716de06241728e91071642aa026c5670aca15a417780590f7a0132046c049075e00040468b9d0aae2e0a046c049075e02342ab8b8707d22e22045c0490002159c2b4859d0a86025408b81e9007a3bd447b40498092022c57a8039215e2bcc1d88af880930124045c0010b3a022a024c03900920efc85d40498072159c2b48383013900260048049000203741d780df2132038c5a28b49168e10041e983751681038e06f80dd075e038c1e9814517562ed45d88b591686422a071c00101be426406e83af00922f4c5d98bd9080204f4598841f1d96310a06fc00900922b8409a8afa81bb0124000859d0a8615942b4858301ba055457d40dd807215942b481550f9102765df8bc307722bca046c00117460fa45d04009809200042ce85430a4600240e0808d013a15942b38ab10aa62ae414783dd08f62a8204ec5670ad229bc2b4809d0ada37ac539409d8ad2016453b408d800216742a18567001207a404a81d9043e3c0429185650ad2023457e8ba7171a082c47e856900b21ef447f408d80ca062c225808c812b1064797408d80022f245cf8af5170a0234200825704160562004c049000216742a185230ace167c2b285690012025401e84f51fd6045c124809d05de0164026839108962e7c1068af4813b2dec2258b72812b15942b488fd000216742a185230246025404e856900b209842c786dd0d6623ec47f84ad0722112c271409d8ace15a447c4095800216742a185230ace15a429a84f511f215942b488fd0a9e15542b4846f05d60c6c72a88fe801300042ce85430ad2002427a803d11e900262b488f5000215942b3851300ca01242ce85430b3e00f47f58117049202541e9800915ce2ddc5bd8b6b16d22dcc5b8909903161004172867704ed00262b38008812b000423f408d800242640748aec8093115c02440578b5e2cf2024c569094213b201ec03d00922b9c1058b6680930834198403d80022bb45b5820916fd00ee01e8af300922b9a000c53f011a159c2b2851300ae025404680390ace15442a785650ad200040ec803b0a060e3c707809d15fe2be45738ae915ee1024177806704ca069402c8517009a2bec577856d028a052c3408ae115ca2b7c1ab804901ea039c0be818e813b159c0ec808d0aca03bc8528763010600841d281331b4e0c24177403b811a159c000826b09f60274077827305320c24176803a813b159c02b808d007215a457c8af5076240e202bc08d013a383c2b385650ad200040ec8057070604cc17781fd07de13b42cf89b102ed027604680390ace15a404e838320c1027604680390ace15a41dc8b16812b159c10f81d9012900f601f803d16e1025604a821f011a00e42b3859f0aca15a404e8f650ec62c345898621077a07f42d58b14813b087c04a809d011a159c2b2853f0a2615442a78add15ce0bbc06e850304d60c2475940dd95f202347078e9515ee02861f48af2813b023401c85670ad2015c58983bf2161015e04685670aca14fc289856900ae2ddc04e84fb1d2a2e245e1820911d1027604680390ace15a458c405781da023401c85670aa2153c2cf856907720efc1e180a120c2140c04e805704d60e247598033175a0d140ff85e2814303b404685650ad23a545e28e7d08e2008410c4095812a087c06e80a107ee2ec206ec56901b312a427640a1811a15942b485670b3e052c0bb838303fa0bbc3108b70813315a4276408d8ad23bd4276404b8aaa167c6f18bb48077159c2b281d9009500e604c803900763b24046885c81370c7c32e866b0dda389c075833d0faa348413280e5090a0672046c08d007600e42b28f7d1e420c4c407408d811a00ec01c809b1e420c4c411409b81c600e428680d915b61aac32c8bed053600ec6208f21062620d442480fd02020c6c0f18636811b038c01c80df007600e4082834b1882262a01dc03b0072143404d81db0132267c29284b3011a262c28f892901b2038c1b3828f07e2)) (q (ReplayFast.packedGroup 6 0xe2032c3bf0071018e1e0803880bb0ecc01c4059878600e202bc3990071002e240800a808b0d8404e403780ca069a015c31f0cd6026c19f401d818202e405885cd010a017400b84291ff2007404381c700d602bc01b80590056018c2e7403780ba005c14e873d00890076058805d016202e45f380cf002e00dc00e85250089007601c80cf006e15d4101801d036d00de05880c11c6e01c2015c42f00ed006e015809300ae01f403d850d147201f4039803d006e006c049850d016a20fc05481eb12d901f603e8039012600dc0398829012e20f203ec0930a2202c2039c093016a01cc03dc093016101ce0398037007a024c28687fb100e12b40ae88b080e700dc01e801b019e143428888b311ae246c465803906ee032202bce1120c6150402b40378126027c0584031907e201c0f68892805b34c42cc8d3c8037198c19385050036142404984ed006e02c200dc50b005a14240ec801b0196353c29a8d61002e40a426d80930b4a01ec03987631956150c6ae80310b42100c03e837b1ffe199c3558633042230443b18cab1a4605ec0be8d1b19ea041c044823707d6356a044c763027605da03dc5090196076400d86630a6a024c01c858700fa256c27784fb011212dc1b0809d0116053a016c50901860bd200dc50b04fa03cc814803900361414005807b0926107428480170196198c18d809300620ddc7e686ab0cde0cf4050401b8016031404980b7005a0e94282808f0c12006c28486cb08e213aa051c543083201fa00bc0170145007600b801c819f005c30040cb802e0bba060c017110902e600b886e8163005c44740a1802e28ea043c0171011021600b881c80fb005c48b4071802e2292035c0171061016600b8844808b00f400b8ad900ba005c450801701462b6401ac6e902c100c600b809315b100ae0058e370001005e00b8cff0062005c02281c109da21f401588288063017400b402b89ae02c200bc03d002e00d2012c0710015005e00580251d3e1b546fe803d02c60c2400b80590171009601e802b004a01f44be800b010e2acc2b8858f0dc219bc018807d017239a418d8efb1485016618d8e4b019500c6184801680570164015803706e62a6402c402b80560214018402581421414050806b00ba009405a815b0dae391c0fe81c1056a143c01c82af053e151c2a585491226240c0ad86d50d261b7435982b708b20e6422884e309ce115413281f30c5207d2050c06b00fa201a035c02500d60c4c03e800b11f2164c152811a80d7017403e8911016a056c36b8e47008a070415a81131a162422012c0c1002e01f4012806b12210096050805d004a070403e909511a9030600b80c102562012060c01719fe0c22050c07d00ba232203ec07d014202b6214800a814301f406081fd023a02b403e80c103fa056c36b86a5098210f421d83712046076c0e489150016058c05040c1838202b604382ac80fb02b428f807d082102ce23d800a815f0dc41bb803917d2002a056c0d7098200d2054c50d159d0296120803a8147028c56840a188be0282051ca991519028608f8170813b10d427b40958fd6002a048c377007101fe03f83db007101e6515898f012a01e42848090812b1434048c84d0122025436b86a5007233fc5168489145d02560ad8a30812328c4048809500ea119c1b8850f145a1a948118a2e812b28c42878a2d02b61b5c72386a5131e07f40e0818c80f323745168079012a28c40ad86d70d4a37fa04ac079145a002c04a807508c21f3404cc37101650256089875300e9024e71b800a800300043eb408d80021cfa045c0010329022600081b8810300047c3407d80023e1203bc0010975018e000825c80af00047aa404980020d8a01dc0010b4500660728158801700642868057001628d4005805711be01d401d800b00ae276400c8049208a2644284842107be28da02bc05702be006202bc6490031013611a803880770064052800b0032399c519400b801600ec054400b8016006401d89831cce00ec05a400b809a0064005808900ae020401d81da80af015c01d89c080af142400c404d918a00ee02b804d003200ec0058089065600a44708771209232840728181081e096c032819c809b006402680559cce027a026c9fd1532279a01dc0190a1a015400c850d14f500a614e831f0ca90066024804d0076022402c80290032015654c8abc803300ec087804d003215bc2c886d70d4a080a00cc04900760224026805900fa0064024803b0112013402c802913fe030c5624019809a015400c403b809a012401d806308ca01f44d340638076087c024837300ba2a6453d403b8076015e000873f009100ee026896500ba259c0ad86d70d4a13041958fff0076118a02ac05519fe012202ac0011efa0c24026ca7f15322b02025c6511bfa2fbc3ea404990fa017443f8827100601244428509110221f4733810510750126432887d0092056c36b81fd0382209c72386a51b8a0abc0898549209641da024c0af10f900f60008f7c807725ac2328ac6802b0054236815e8063016400b832f1bda410c2c480ad0a6e07f454c849900023df40da40238cce1a740b3817f00ce0af200cc2b7002d0026072818102b100060318009000215a40a680d88013026400084a907b200245d684f31e761292004c00109520f6401c8bb10ace15a41d881851755) (ReplayFast.packedGroup 6 0x400c07d87d5067e0cf40e581810506060c0c786990846121a020c31f053a0784713807d098e197c0c0866d067a0a0c39c819c80570a742928523005600e418f88970cbe19b419e827d003a25e428f85428073007405a402b80560074053402b8056028200cc33f00320cf2015c31f053a14b42978575003a1ce40048e2719a2137c01b84470d9a00aa01bc9d3003241c201ac01f0aea0c7c01084ad053a14b4297802d00ce07b40f7800919a200dc3b89071067a073c0c5866b0d4a391c36682b101f600d201bc52d003e15d418f80210a5e00b403381ed0012334400c89d303160a7419f866b1c8e0ac425686cd01f600a435281cf03de00d601b8359098900660be80188013174432f86f30cda16b419f8009067900b6256829d063e15d403e82bf098e060432e86610cbe391c359866d0bda139c19e806900310086256815c8007051c0014017817a000a00acd5100ee0332005c02d0015003e00180b707ae0d02006c0910095000e0018005816e0102001c093002e032c010800d00060014704853300a201342ac801d1e463fd4007400580ee001402680b9019636d404d801500a9008604b8048801f38a4059400d812e032c00e8093009a02e40108da1006a160c0a980031b860ffc0078069007236ec7048051006603140ee8d351b660b4400640218126000c00780ef214a020c6dd8021007212e2024c00f000500d600e85430a3e014c0b28d5e801f015c024800f006a370a02bc057000a016462640579b760194629405580ee36d420c84171b5e015a024c07700e2314a022c049008a016403b8c5a809331746ea806b1bb1011662f80711bad00ce06c80bf006602ec00d84a90b921274047402d810a0164038802c807700ec05783a68077171c31e806b05c1002e61080871a7d001e00b80070006052c03f80070076016c0018093017a0074022838706be002c024403b8006001c0a5803b003601fc02a403b808200740498003000e051c0a58063000e028c08e880706e23ea4052803b06221fda052c0070006052c254807f812e01fa051c11d0ff101fe03f800709da0474402407f8006001c04985a10182028c03f8003028e014c05284d3070604fc2a0851f09f2171c31e82b900d630ba03fc0930006001c0a3837100fe02c402040a39fd608cc3e2830480c701fc04b80b080ab024c0018007028e01fc04b83ab0006030404b85eb028e01fc20b8419002a028c0648055014a018c62e8c7718ea169c02b406380c6373a052cc65024e364202ac3110149000602a8000805b00b40004085810a000200ac0150c4903361c980008197382c00040c9802a369a062c0150541030e822800081830bc400040bd8b2e000205cc585000102d600a8a408157005452240a7802a238a03ac01500e9027e00a8994813b00544734079802a28fa039c01513b5017600a8298809f0054472404d8b360002023c015128d00be00a88a88027005452140078002144400080030b320254000800301560134670806b17fa011c0a08cc5199205f43b1800705e23d9466b8069005e334c12b85c5199a081c0d7801302a100be0008e09017a014401782050a0e3d12026c047012e394a023c00119be02ac0318bfd0ec6017467085091f5e0442020c01709d900fe00a80a6803f005403c40178c920002001c0010a22000c00b8dc08007005400080b91c1e0274001801f08d2010406880bf07f6105c2f78dcd18a20b246dc803f008e04946cf8ea707dd011e0c08d32802f000400f8041017e17bc62881c1017211a41c78073002e04543f8404180021434000809d0006019c00f80b908d21fc40f481d91b720e9410f8dc1009a0d540a181490ec6013c6848cd9197234cc0ee80f5008e092c0d18040813b000400f850900a606b200fc0010a1a00046ae80b908da007c0b24043803602d200fcd5d0172087c00f8d9f008632e406d8247013a31440a181491a1233646998f6d17e60adc2f38fc10c9e000c12b8f0a813b083404f4043843e1d8c0008c51025a176c327820d01c214245be82871b3a095c7f58002803f007c65c8245048600ea00fc001043e357405c80430a120a54146809d0286052485280831a1233646998db9003e008407a824b04020ea42ef80031b820d540ba409d800202e4234809f021a000c10080331e8a027204fc001017211a404f40b9800214246e580c1018602e462840c38182026c1d480bf119903066e58dc100d631443b18001002a372c0358c5100ba36e47b28d9f1c16036c286859b1fea38242c280bd017602fc69984a90542081424e81391b62373468482bb04b2102c22181728173018c7298db8816f11a400040b58002202c47f80ad20890246236800080af00042868ad3012200042768aad016a1434569830d0a1224645068ad701f22a4402b81ed0d5e16ca058ce53065902be03b863c8153000428688f8814300744824015802a000204fc38311d236e204ec3a90099026e00085090755025e284800081271444000401d8a1a000600e8cff0001023e05680b281170334721400180020072044c1ed0461021e0358d3a810b0f146108077183d01f614e8579035100d602c8c4e802f36e462880731b8100060008017011a00d203dc4ad0a7901060b685de801701040054039876200e203bc3b7007101ce1da803880e30ee401c406b8776))) (q (q (ReplayFast.packedGroup 4 0x2a6427c8019022602b421c8029007e14cc045800b008a001c02e82b9002a0cec0158081007500ae0898807014600bc03d804e8053347c0474023816e000c084843f0066428a010c1c900462382006c09700420024006803d0055003601e800900420034014809f053a002416280aa80530024011893300be19ac3528643203e076c0e383f91f99008e18f8009053a17b40e4810b0ca200a43b8840f0cb6060412d80e500460b14298400d9196013c4598eab001a244a015c9d1123601e410b89768043002404b801193da02b406188408013007429280090002001446c89ef03b6283c05680950872044c04c400981aa14b42978575053a0044256802100560c7c016806703da0022015c01100560f7c292809c80570014008829d0a4a108403a843b0872044c1b89025066e027200cc0b7012900260048cd1006e006433586cd088e00d2010c0210023149401c801d00560a74296852f0aea010403384df03de0124668804b1c5a1aec7409003039600448388447031603fc2fa4011805615d4297852d0082012c7168e810396019c26f81ef0092334414e86bb01fe400c141801113a6062c223816e802305f40cd8010809714bc296802b00ce0c7c33686ef067e0cf43ea828303020672024c31f053a19742e8865f1c8e1b34379866d1d02) (ReplayFast.packedGroup 3 0x10c0068007003a006c4be801303d62842007c0030012001c03a8015001e0a7418f8088802b000c00680a8801f00340018075001200744ac89eb05020a94012806e801b003c00480070aea00546ff800d0d4637f472b85a8802b000c0078007100200540468a6c802b000c40080750012238446882a500120094148400f8006001c021801b020a00044f9400d800613b2003c0031182000c003801d1355002e00481ed063e348411886ef0a920682003c003003626cc00084c1001a000c0498097004e26b4036897e800b01d4001c005000e003c0018023018e10fa003c093000a007400080170036025c01e80b103b2)) (q (ReplayFast.packedGroup 2 0x2a52004c00300ea00740008007001a136c0058031107e0a74004801b11310026004876a80170234001800f1002003400e801b002625f4023800b00022502009c00d001e00740038001002620fc14081c5003a006c3b888988027000400381c5001a007400d801300e6007c0048061096602d2007c001001e) (ReplayFast.packedGroup 1 0x7404b8007000a0024001801b0016000400680210021000e0018a88801b000c47d400b8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26131 : (runProg 6 (evenMask 217) (s26131,get4 s26131 0) p26131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4911 u14 14) u42 42) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R (R Z5484 u45 45) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),Z6745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3424⟩,⟨⟨(R u76 Z185 76),(R (R Z5031 u14 14) u45 45),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1193,(R (R Z5768 u42 42) u48 48),Z1193,Z1193⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6886 u80 80),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3658⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1485 93),Z6030,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2658,Z7224,Z2658,Z2658⟩,(R Z3947 u48 48)⟩,⟨⟨(R u7 Z714 7),(R (R Z5318 u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z6410 u28 28),Z1758,Z1758⟩,⟨(R u121 Z3045 121),(R Z7590 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4939 u14 14) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5612 u42 42),Z1077,Z1077⟩,⟨Z2083,(R (R Z6788 u80 80) u104 104),Z2083,Z2083⟩,Z3495⟩,⟨⟨(R Z296 u102 102),(R (R Z5052 u14 14) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u57 Z1245 57),(R (R Z5794 u45 45) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6925,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3763⟩,⟨⟨(R Z491 u90 90),(R Z5182 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1572,Z6118,Z1572,Z1572⟩,⟨(R u126 Z2816 126),(R Z7338 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4120 u14 14)⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5361 u90 90),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1790,Z6510,Z1790,Z1790⟩,⟨(R u126 Z3208 126),(R Z7693 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4961 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R Z5639 u117 117),Z1115,Z1115⟩,⟨Z2194,(R Z6824 u104 104),Z2194,Z2194⟩,Z3527⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5078 u42 42) u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R (R Z5821 u45 45) u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2560,(R Z7030 u104 104),Z2560,Z2560⟩,Z3821⟩,⟨⟨(R u76 Z580 76),Z5216,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6202,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7490,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4172 u84 84)⟩,⟨⟨Z864,(R (R Z5392 u45 45) u90 90),Z864,Z864⟩,⟨Z1833,Z6606,Z1833,Z1833⟩,⟨Z3318,(R (R Z7749 u28 28) u104 104),Z3318,Z3318⟩,(R (R Z4594 u48 48) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5001 u14 14),Z88,Z88⟩,⟨(R u7 Z1145 7),(R Z5686 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,Z6853,Z2280,Z2280⟩,Z3577⟩,⟨⟨(R u7 Z340 7),(R (R Z5120 u48 48) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,Z5962,Z1388,Z1388⟩,⟨Z2632,(R Z7153 u104 104),Z2632,Z2632⟩,Z3864⟩,⟨⟨(R u93 Z628 93),(R (R Z5278 u48 48) u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1694 65),(R Z6334 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2963 121),(R Z7530 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4266 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5446 u45 45),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6714,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3373,(R Z7808 u104 104),Z3373,Z3373⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4919 u14 14) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,(R (R Z5490 u48 48) u117 117),Z973,Z973⟩,⟨(R u7 Z1993 7),Z6751,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5036 u14 14) u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5774 u42 42),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2429,Z6890,Z2429,Z2429⟩,Z3690⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5165 u45 45) u48 48) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6050,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7252 u28 28) u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4059 u14 14) u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5326 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,(R Z6430 u104 104),Z1762,Z1762⟩,⟨(R u121 Z3057 121),(R Z7594 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4423⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4945 u14 14) u48 48) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1097 u30 30),(R (R Z5617 u45 45) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2115 121),(R Z6796 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503⟩,⟨⟨(R u7 Z306 7),(R Z5060 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5798 u48 48) u107 107) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6947,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3780⟩,⟨⟨(R Z514 u12 12),(R Z5196 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1586,Z6138,Z1586,Z1586⟩,⟨Z2838,(R (R Z7413 u28 28) u80 80),Z2838,Z2838⟩,(R Z4131 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),(R Z6534 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7714,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4979 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1124,(R (R Z5665 u42 42) u48 48),Z1124,Z1124⟩,⟨Z2204,(R Z6834 u104 104),Z2204,Z2204⟩,Z3534⟩,⟨⟨(R u71 Z328 71),(R (R Z5082 u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1370,(R Z5827 u45 45),Z1370,Z1370⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7077 u80 80) u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3830⟩,⟨⟨(R u76 Z587 76),(R Z5248 u42 42),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1654 u128 128),Z6222,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2946 57),Z7497,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4187 u84 84)⟩,⟨⟨Z879,(R (R Z5398 u48 48) u90 90),Z879,Z879⟩,⟨(R u116 Z1847 116),(R Z6634 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3324,(R (R Z7754 u28 28) u104 104),Z3324,Z3324⟩,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5015 u14 14) u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z5696,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2284 76),Z6860,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3614⟩,⟨⟨(R u7 Z344 7),(R (R Z5128 u42 42) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1392,Z5978,Z1392,Z1392⟩,⟨Z2639,(R Z7163 u104 104),Z2639,Z2639⟩,Z3880⟩,⟨⟨Z647,(R Z5287 u45 45),Z647,Z647⟩,⟨(R u65 Z1701 65),Z6354,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7541 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4283 u45 45) u90 90)⟩,⟨⟨Z922,(R (R Z5466 u42 42) u48 48),Z922,Z922⟩,⟨(R u38 Z1925 38),Z6723,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3382,(R Z7823 u104 104),Z3382,Z3382⟩,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4927 u14 14) u42 42),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5498,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R Z6759 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3446⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5041 u14 14) u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,(R (R Z5779 u42 42) u117 117),Z1222,Z1222⟩,⟨Z2437,Z6894,Z2437,Z2437⟩,Z3703⟩,⟨⟨Z436,(R (R Z5172 u48 48) u84 84),Z436,Z436⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6078,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7267 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R (R Z4092 u14 14) u45 45)⟩,⟨⟨(R u71 Z745 71),(R (R Z5344 u45 45) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1767,(R Z6454 u28 28),Z1767,Z1767⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7607 u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4950 u14 14) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R Z5623 u107 107),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6802,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3512⟩,⟨⟨(R u7 Z315 7),(R (R Z5066 u48 48) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5805 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2515 57),(R Z6966 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3787⟩,⟨⟨(R u76 Z520 76),(R (R Z5201 u48 48) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u93 Z1595 93),Z6154,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2848 u56 56),(R (R Z7446 u28 28) u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4150 u42 42) u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5380 u42 42) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R (R Z6550 u28 28) u104 104),Z1819,Z1819⟩,⟨Z3255,(R (R Z7736 u28 28) u104 104),Z3255,Z3255⟩,(R (R Z4563 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4985 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R (R Z5673 u48 48) u107 107),Z1128,Z1128⟩,⟨Z2210,(R (R Z6843 u28 28) u104 104),Z2210,Z2210⟩,Z3563⟩,⟨⟨(R u71 Z332 71),(R (R Z5092 u42 42) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R Z5841 u48 48),Z1376,Z1376⟩,⟨(R u116 Z2590 116),Z7100,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3840⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5257,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6254 u28 28),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2951 121),Z7515,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4231⟩,⟨⟨Z887,(R Z5403 u90 90),Z887,Z887⟩,⟨(R u116 Z1854 116),Z6670,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3339,Z7769,Z3339,Z3339⟩,(R Z4643 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5020 u14 14) u42 42),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5756 u42 42) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2289 u107 107),Z6866,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3620⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5136 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u76 Z1430 76),Z5994,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 Z2644 116),Z7202,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3884⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5294 u48 48) u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,⟨(R u57 Z3021 57),Z7561,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4294 u90 90)⟩,⟨⟨Z935,(R Z5471 u42 42),Z935,Z935⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6734,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3388,(R Z7843 u104 104),Z3388,Z3388⟩,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4932 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R Z5591 u48 48),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R Z6774 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3471⟩,⟨⟨Z287,(R Z5046 u14 14),Z287,Z287⟩,⟨(R Z1229 u84 84),(R Z5788 u42 42),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2449 u107 107),Z6898,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3729⟩,⟨⟨(R u76 Z470 76),(R (R Z5177 u48 48) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1546 126),Z6098,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7283 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4100 u14 14)⟩,⟨⟨(R u71 Z751 71),(R (R Z5354 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z6490,Z1773,Z1773⟩,⟨(R u116 Z3117 116),(R Z7624 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4957 u14 14) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R Z5632 u48 48),Z1108,Z1108⟩,⟨(R Z2183 u110 110),(R Z6813 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3521⟩,⟨⟨(R u71 Z319 71),(R Z5072 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1355,(R (R Z5812 u107 107) u117 117),Z1355,Z1355⟩,⟨(R u121 Z2542 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩,⟨⟨(R Z545 u107 107),(R Z5212 u42 42),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1606,Z6182,Z1606,Z1606⟩,⟨(R u120 Z2860 120),(R (R Z7463 u80 80) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4165 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5384 u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z6582 u104 104),Z1825,Z1825⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7743 u28 28) u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4570 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4994 u14 14) u45 45),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R Z5678 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2250,Z6848,Z2250,Z2250⟩,Z3570⟩,⟨⟨(R u7 Z336 7),(R (R Z5098 u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,(R (R Z5848 u48 48) u117 117),Z1381,Z1381⟩,⟨Z2611,(R (R Z7132 u28 28) u104 104),Z2611,Z2611⟩,Z3860⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5271 u42 42),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1668 1),(R (R Z6310 u28 28) u80 80),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2956 121),(R Z7524 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4248⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5435 u45 45),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1864 116),Z6690,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3355,(R Z7787 u104 104),Z3355,Z3355⟩,(R Z4655 u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5027 u14 14) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1174 71),(R (R (R Z5761 u42 42) u45 45) u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2339,Z6878,Z2339,Z2339⟩,Z3647⟩,⟨⟨(R u1 Z395 1),(R (R Z5151 u42 42) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u93 Z1476 93),(R Z6010 u104 104),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u116 Z2648 116),(R Z7210 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3923⟩,⟨⟨Z705,(R Z5299 u117 117),Z705,Z705⟩,⟨Z1740,Z6386,Z1740,Z1740⟩,⟨(R u57 Z3031 57),(R Z7583 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4318⟩,⟨⟨Z943,(R Z5475 u107 107),Z943,Z943⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6740,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,Z3415,(R (R (R Z4905 u14 14) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4913 u14 14) u45 45) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R Z5487 u45 45),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z6747,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3425⟩,⟨⟨(R Z190 u84 84),(R (R (R Z5032 u14 14) u45 45) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1196,(R (R (R Z5770 u42 42) u48 48) u117 117),Z1196,Z1196⟩,⟨Z2401,Z6887,Z2401,Z2401⟩,Z3663⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1487 93),Z6034,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2665,Z7241,Z2665,Z2665⟩,(R (R Z4051 u14 14) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5319 u45 45) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1759 u102 102),Z6418,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z3046 121),(R Z7591 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4940 u14 14) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R (R Z5613 u42 42) u117 117),Z1079,Z1079⟩,⟨(R u57 Z2097 57),(R Z6789 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3498⟩,⟨⟨(R Z298 u102 102),(R (R Z5053 u14 14) u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 Z1250 57),(R (R Z5795 u45 45) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6931,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3775⟩,⟨⟨Z493,(R (R Z5188 u84 84) u117 117),Z493,Z493⟩,⟨Z1578,Z6122,Z1578,Z1578⟩,⟨Z2825,(R (R Z7401 u28 28) u80 80),Z2825,Z2825⟩,(R Z4123 u84 84)⟩,⟨⟨Z811,(R Z5362 u90 90),Z811,Z811⟩,⟨Z1791,(R Z6514 u104 104),Z1791,Z1791⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7705,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,(R Z4486 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4962 u14 14) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,Z5642,Z1116,Z1116⟩,⟨Z2196,(R Z6829 u28 28),Z2196,Z2196⟩,Z3528⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),(R (R Z5822 u45 45) u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2570,Z7046,Z2570,Z2570⟩,Z3823⟩,⟨⟨(R u76 Z581 76),(R Z5237 u42 42),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1633,Z6206,Z1633,Z1633⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7491 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z873,(R (R (R Z5393 u45 45) u90 90) u117 117),Z873,Z873⟩,⟨Z1836,(R Z6610 u104 104),Z1836,Z1836⟩,⟨Z3319,(R Z7750 u28 28),Z3319,Z3319⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5012 u14 14) u42 42) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5687 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2281 76),Z6856,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3579⟩,⟨⟨(R u7 Z341 7),(R Z5121 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,Z5966,Z1389,Z1389⟩,⟨(R Z2634 u52 52),Z7154,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3866⟩,⟨⟨(R u93 Z635 93),(R Z5279 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1695 65),(R Z6338 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7532,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4267 u90 90)⟩,⟨⟨Z917,(R Z5447 u48 48),Z917,Z917⟩,⟨(R (R Z1921 u102 102) u117 117),Z6717,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3375,(R Z7809 u104 104),Z3375,Z3375⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4920 u14 14) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R Z5492 u48 48),Z976,Z976⟩,⟨(R u7 Z1995 7),Z6753,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3441⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5037 u14 14) u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u56 56),(R (R Z5775 u42 42) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2430,(R Z6891 u28 28),Z2430,Z2430⟩,Z3691⟩,⟨⟨(R u65 Z428 65),(R (R Z5166 u45 45) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6062 u28 28),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7254 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R Z4071 u14 14)⟩,⟨⟨(R u7 Z723 7),(R Z5340 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1763 u102 102),Z6434,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z3059 121),(R Z7596 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4429 u42 42)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4946 u14 14) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5618 u48 48) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6798,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505⟩,⟨⟨(R u7 Z309 7),(R Z5061 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5800 u48 48) u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2507,(R Z6949 u28 28),Z2507,Z2507⟩,Z3783⟩,⟨⟨(R Z515 u12 12),(R (R Z5198 u42 42) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1589,Z6142,Z1589,Z1589⟩,⟨Z2839,(R Z7416 u80 80),Z2839,Z2839⟩,(R Z4138 u84 84)⟩,⟨⟨(R u1 Z827 1),(R (R Z5376 u42 42) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1816 u107 107),(R Z6538 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7723 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4981 u14 14) u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,(R Z5666 u42 42),Z1125,Z1125⟩,⟨Z2207,Z6835,Z2207,Z2207⟩,Z3545⟩,⟨⟨(R u71 Z329 71),(R (R Z5083 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R Z5831 u45 45),Z1372,Z1372⟩,⟨(R (R Z2585 u54 54) u58 58),Z7088,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R u76 Z588 76),(R Z5250 u45 45),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6230,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2947 57),Z7504,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4206⟩,⟨⟨Z881,(R (R (R Z5399 u48 48) u90 90) u117 117),Z881,Z881⟩,⟨Z1848,Z6638,Z1848,Z1848⟩,⟨Z3326,(R (R Z7759 u28 28) u104 104),Z3326,Z3326⟩,(R Z4627 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5016 u14 14) u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5704 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2286 76),Z6862,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3615⟩,⟨⟨(R u71 Z361 71),(R (R Z5129 u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,Z5982,Z1393,Z1393⟩,⟨(R u116 Z2640 116),(R Z7183 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3881⟩,⟨⟨Z683,(R (R Z5288 u45 45) u117 117),Z683,Z683⟩,⟨(R u65 Z1703 65),Z6358,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z3018,(R Z7547 u104 104),Z3018,Z3018⟩,(R (R Z4286 u48 48) u90 90)⟩,⟨⟨Z924,(R Z5467 u42 42),Z924,Z924⟩,⟨(R u38 Z1928 38),(R Z6726 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3384,(R Z7824 u104 104),Z3384,Z3384⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4929 u14 14) u45 45),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5502,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z6760,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3449⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5042 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5781 u42 42),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2441,Z6895,Z2441,Z2441⟩,Z3716⟩,⟨⟨Z440,(R (R Z5173 u48 48) u84 84),Z440,Z440⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6082 u104 104),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7273 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z4094 u14 14) u48 48)⟩,⟨⟨(R u71 Z746 71),(R Z5346 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1768,Z6466,Z1768,Z1768⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7613 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4447⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4951 u14 14) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1104,(R (R Z5625 u45 45) u48 48),Z1104,Z1104⟩,⟨Z2166,(R Z6808 u28 28),Z2166,Z2166⟩,Z3515⟩,⟨⟨(R u7 Z316 7),(R Z5068 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5806 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2518 57),(R Z6982 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R u76 Z522 76),(R Z5203 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1597,Z6166,Z1597,Z1597⟩,⟨(R Z2850 u56 56),(R (R (R Z7448 u28 28) u80 80) u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4151 u42 42) u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5381 u42 42) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z6554 u28 28),Z1820,Z1820⟩,⟨Z3256,(R Z7737 u28 28),Z3256,Z3256⟩,(R (R Z4564 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4986 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5674 u107 107),Z1129,Z1129⟩,⟨Z2212,(R Z6844 u28 28),Z2212,Z2212⟩,Z3564⟩,⟨⟨(R u71 Z333 71),(R (R Z5094 u45 45) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,(R Z5842 u48 48),Z1377,Z1377⟩,⟨(R u116 Z2598 116),(R Z7102 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3854⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5268 u42 42) u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1659,(R Z6294 u80 80),Z1659,Z1659⟩,⟨(R u121 Z2952 121),(R Z7517 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4235⟩,⟨⟨Z897,(R Z5406 u90 90),Z897,Z897⟩,⟨(R u116 Z1858 116),(R Z6674 u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z3351,(R Z7771 u104 104),Z3351,Z3351⟩,(R Z4650 u48 48)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5021 u14 14) u45 45) u107 107),Z141,Z141⟩,⟨(R u71 Z1169 71),(R (R (R Z5757 u42 42) u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2332,(R Z6874 u104 104),Z2332,Z2332⟩,Z3642⟩,⟨⟨Z387,(R Z5137 u84 84),Z387,Z387⟩,⟨(R u76 Z1439 76),Z5998,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u116 Z2645 116),Z7204,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3886⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5296 u48 48),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1715,Z6374,Z1715,Z1715⟩,⟨(R u57 Z3022 57),(R Z7568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z938,(R Z5472 u42 42),Z938,Z938⟩,⟨(R u46 (R u38 Z1935 38) 46),Z6735,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨Z3390,(R Z7845 u104 104),Z3390,Z3390⟩,(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4933 u14 14) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1049 u29 29),(R (R Z5608 u42 42) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2023 71),(R (R Z6783 u28 28) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3472⟩,⟨⟨Z290,(R (R Z5047 u14 14) u117 117),Z290,Z290⟩,⟨Z1235,(R (R (R Z5789 u45 45) u48 48) u107 107),Z1235,Z1235⟩,⟨(R Z2450 u107 107),Z6900,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3750⟩,⟨⟨Z473,(R Z5178 u84 84),Z473,Z473⟩,⟨Z1553,Z6102,Z1553,Z1553⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7310 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4103 u14 14)⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5355 u45 45) u90 90),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1782,(R Z6494 u28 28),Z1782,Z1782⟩,⟨(R Z3120 u128 128),Z7627,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4958 u14 14) u45 45),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1110,(R Z5636 u48 48),Z1110,Z1110⟩,⟨(R Z2185 u110 110),Z6814,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3522⟩,⟨⟨(R u71 Z320 71),(R (R Z5073 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R Z5816 u107 107),Z1358,Z1358⟩,⟨(R u121 Z2547 121),(R Z7004 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨(R u76 Z574 76),(R Z5213 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1614,Z6186,Z1614,Z1614⟩,⟨(R Z2877 u117 117),(R (R Z7469 u80 80) u104 104),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5385 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z6586,Z1827,Z1827⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7744 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R (R Z4575 u42 42) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4995 u14 14) u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z5679 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6849,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,Z3572⟩,⟨⟨(R u7 Z337 7),(R (R Z5117 u42 42) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z5868,Z1384,Z1384⟩,⟨Z2613,Z7145,Z2613,Z2613⟩,Z3861⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5273 u42 42) u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u1 Z1672 1),(R Z6314 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2957 121),(R Z7525 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4254 u90 90)⟩,⟨⟨(R Z913 u84 84),Z5437,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1866 u104 104),Z6698,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3357,(R Z7798 u104 104),Z3357,Z3357⟩,(R (R Z4659 u48 48) u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z5028 u14 14) u107 107),Z164,Z164⟩,⟨(R u71 Z1175 71),(R (R Z5762 u42 42) u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6880,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R u1 Z396 1),(R (R Z5152 u42 42) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1479 93),Z6014,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u116 Z2649 116),(R Z7217 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3927⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,Z6390,Z1741,Z1741⟩,⟨(R u57 Z3032 57),Z7584,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4322⟩,⟨⟨Z954,(R Z5476 u107 107),Z954,Z954⟩,⟨Z1977,Z6741,Z1977,Z1977⟩,Z3417,(R (R Z4906 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u84 84),(R Z5488 u48 48),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6749 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3427⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5034 u14 14) u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,(R (R Z5772 u42 42) u48 48),Z1203,Z1203⟩,⟨Z2418,Z6888,Z2418,Z2418⟩,Z3670⟩,⟨⟨(R u65 Z421 65),(R (R Z5159 u84 84) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6042 u80 80),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7243 u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R Z4053 u14 14)⟩,⟨⟨(R u7 Z719 7),(R (R Z5320 u48 48) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u102 102),Z6422,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z3048 121),(R (R Z7592 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4942 u14 14) u42 42) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R Z5615 u42 42),Z1082,Z1082⟩,⟨(R u57 Z2099 57),Z6794,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3500⟩,⟨⟨(R u7 Z302 7),(R Z5056 u14 14),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5796 u48 48) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z6939 u80 80),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3776⟩,⟨⟨Z506,(R Z5193 u90 90),Z506,Z506⟩,⟨(R u93 Z1580 93),(R Z6130 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2836,(R Z7404 u80 80),Z2836,Z2836⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5373 u42 42) u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),Z6518,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3211,(R Z7707 u104 104),Z3211,Z3211⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4964 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,(R Z5643 u117 117),Z1118,Z1118⟩,⟨Z2198,Z6831,Z2198,Z2198⟩,Z3530⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5080 u45 45) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1366 u28 28),(R Z5823 u45 45),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7048 u104 104),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u76 Z582 76),(R Z5238 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1637,(R Z6214 u104 104),Z1637,Z1637⟩,⟨(R u57 Z2939 57),Z7494,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4183 u84 84)⟩,⟨⟨Z875,(R (R Z5396 u45 45) u90 90),Z875,Z875⟩,⟨(R Z1842 u52 52),Z6614,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3321,(R Z7751 u28 28),Z3321,Z3321⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5013 u14 14) u42 42) u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5689 u48 48) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2282,(R Z6858 u104 104),Z2282,Z2282⟩,Z3609⟩,⟨⟨(R u7 Z342 7),(R Z5122 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1390,(R Z5970 u80 80),Z1390,Z1390⟩,⟨(R Z2635 u52 52),Z7157,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3868⟩,⟨⟨(R u93 Z641 93),(R (R Z5285 u45 45) u48 48),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1698 65),(R Z6346 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7536,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4275 u42 42) u90 90)⟩,⟨⟨Z919,Z5453,Z919,Z919⟩,⟨(R (R Z1922 u102 102) u117 117),Z6719,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3376,(R Z7818 u104 104),Z3376,Z3376⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4921 u14 14) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R Z5493 u48 48),Z982,Z982⟩,⟨(R u7 Z1996 7),Z6756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3443⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5038 u14 14) u48 48) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1212 120),(R Z5777 u42 42),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2431,Z6892,Z2431,Z2431⟩,Z3692⟩,⟨⟨(R u65 Z430 65),(R (R Z5167 u45 45) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6070,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7262,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z4082 u14 14) u42 42)⟩,⟨⟨(R u7 Z725 7),(R (R Z5342 u42 42) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u102 102),Z6438,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z3071,Z7602,Z3071,Z3071⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4947 u14 14) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5619 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6799,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3506⟩,⟨⟨(R u7 Z312 7),(R (R Z5063 u42 42) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5801 u48 48) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2509 57),(R Z6954 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨(R Z518 u12 12),(R (R Z5199 u90 90) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1591 93),Z6146,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2842,(R (R Z7418 u80 80) u104 104),Z2842,Z2842⟩,(R Z4139 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5377 u42 42) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z6542 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7724 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4982 u14 14) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1126,(R Z5670 u42 42),Z1126,Z1126⟩,⟨Z2208,(R Z6840 u28 28),Z2208,Z2208⟩,Z3547⟩,⟨⟨(R u71 Z330 71),(R (R Z5086 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R Z5837 u45 45),Z1373,Z1373⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7090 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R u76 Z592 76),Z5252,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6238,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7507 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4226 u48 48)⟩,⟨⟨Z882,(R (R Z5401 u48 48) u90 90),Z882,Z882⟩,⟨(R u116 Z1852 116),Z6650,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3328,(R (R Z7760 u28 28) u104 104),Z3328,Z3328⟩,(R Z4631 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5017 u14 14) u42 42) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5754 u42 42) u48 48) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2287 76),(R Z6864 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3616⟩,⟨⟨(R u71 Z363 71),(R (R Z5131 u48 48) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1426 76),Z5986,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u116 Z2642 116),(R Z7195 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3882⟩,⟨⟨Z686,(R Z5292 u48 48),Z686,Z686⟩,⟨(R u65 Z1704 65),(R Z6362 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3019 57),Z7548,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4287 u48 48) u90 90)⟩,⟨⟨Z926,(R Z5468 u42 42),Z926,Z926⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6731,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z3385,Z7827,Z3385,Z3385⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4930 u14 14) u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5588 u42 42),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6761,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3469⟩,⟨⟨Z247,(R (R Z5043 u14 14) u117 117),Z247,Z247⟩,⟨(R u120 Z1224 120),(R Z5782 u42 42),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2443,(R Z6896 u104 104),Z2443,Z2443⟩,Z3722⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z5174 u48 48) u84 84) u117 117),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R u126 Z1541 126),Z6086,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2735,Z7274,Z2735,Z2735⟩,(R (R Z4095 u14 14) u48 48)⟩,⟨⟨(R u71 Z748 71),(R Z5347 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,(R Z6474 u104 104),Z1770,Z1770⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7614,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4954 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R Z5626 u45 45),Z1105,Z1105⟩,⟨Z2171,Z6810,Z2171,Z2171⟩,Z3517⟩,⟨⟨(R u7 Z317 7),(R (R Z5069 u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5807 u107 107) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2522 57),(R Z6993 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3801⟩,⟨⟨(R u76 Z525 76),(R Z5206 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1598,(R Z6174 u80 80),Z1598,Z1598⟩,⟨(R u120 Z2856 120),(R (R Z7449 u28 28) u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z6558 u28 28),Z1822,Z1822⟩,⟨Z3257,(R Z7741 u28 28),Z3257,Z3257⟩,(R Z4566 u42 42)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4992 u14 14) u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5675 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2213,(R Z6845 u28 28),Z2213,Z2213⟩,Z3566⟩,⟨⟨Z334,(R Z5096 u84 84),Z334,Z334⟩,⟨Z1378,(R Z5845 u48 48),Z1378,Z1378⟩,⟨(R u116 Z2599 116),Z7121,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3858⟩,⟨⟨(R u76 Z596 76),(R (R Z5269 u42 42) u45 45),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1663 1),(R Z6298 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2953 121),Z7518,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4239 u117 117)⟩,⟨⟨Z909,(R Z5407 u90 90),Z909,Z909⟩,⟨Z1859,(R Z6678 u104 104),Z1859,Z1859⟩,⟨Z3352,(R Z7777 u104 104),Z3352,Z3352⟩,(R Z4651 u48 48)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5022 u14 14) u48 48) u107 107),Z160,Z160⟩,⟨(R u71 Z1171 71),(R (R Z5759 u42 42) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2334,(R Z6875 u104 104),Z2334,Z2334⟩,Z3644⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5148 u42 42) u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6002,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u116 Z2646 116),(R Z7205 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z3903 u84 84)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5297 u48 48),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u38 Z1718 38),Z6378,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u57 Z3029 57),(R Z7578 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4307 u90 90)⟩,⟨⟨Z940,(R (R Z5473 u45 45) u107 107),Z940,Z940⟩,⟨(R u38 Z1937 38),(R Z6738 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3412,(R Z4719 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4935 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R (R Z5610 u42 42) u48 48),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z2031 38),(R Z6785 u80 80),(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3475⟩,⟨⟨Z294,(R Z5049 u14 14),Z294,Z294⟩,⟨(R u57 Z1239 57),(R (R Z5790 u45 45) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2452 u107 107),(R Z6912 u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3754⟩,⟨⟨(R u76 Z479 76),(R (R Z5179 u84 84) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1559,(R Z6110 u80 80),Z1559,Z1559⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7322 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4107 u14 14) u117 117)⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z5356 u48 48) u90 90),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1787,Z6502,Z1787,Z1787⟩,⟨(R u126 Z3204 126),(R (R Z7647 u28 28) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4466⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4959 u14 14) u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1113,(R Z5637 u48 48),Z1113,Z1113⟩,⟨(R Z2187 u110 110),Z6818,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3524⟩,⟨⟨(R u71 Z321 71),(R (R Z5075 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1362 u28 28),(R (R Z5817 u45 45) u48 48),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2548 121),(R Z7011 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3809⟩,⟨⟨(R u76 Z575 76),(R Z5214 u45 45),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6194 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2908 120),(R Z7470 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z6598,Z1829,Z1829⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7745 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4582 u42 42)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4997 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z5680 u45 45) u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6851 u104 104),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3574⟩,⟨⟨(R u7 Z338 7),(R (R Z5118 u84 84) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,Z5954,Z1386,Z1386⟩,⟨Z2625,Z7146,Z2625,Z2625⟩,Z3862⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5275 u42 42),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u65 Z1689 65),(R Z6322 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2961 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4262 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5444 u42 42),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,Z6706,Z1871,Z1871⟩,⟨Z3359,Z7799,Z3359,Z3359⟩,(R Z4666 u48 48)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5029 u14 14) u45 45) u48 48),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1182,(R (R (R Z5764 u42 42) u45 45) u117 117),Z1182,Z1182⟩,⟨(R (R Z2344 u110 110) u125 125),Z6884,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3651⟩,⟨⟨(R u1 Z398 1),(R (R Z5155 u42 42) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1481 93),Z6018,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2651,Z7220,Z2651,Z2651⟩,(R Z3935 u42 42)⟩,⟨⟨(R u7 Z710 7),Z5302,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z6402,Z1746,Z1746⟩,⟨(R u57 Z3033 57),(R Z7588 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4334 u107 107)⟩,⟨⟨Z958,(R (R Z5481 u45 45) u48 48),Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z6743 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3418,(R (R Z4908 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4915 u14 14) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R Z5489 u48 48),Z971,Z971⟩,⟨(R u7 Z1992 7),Z6750,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3428⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5035 u14 14) u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u56 56),(R (R Z5773 u42 42) u48 48),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6889,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3689⟩,⟨⟨(R u65 Z424 65),(R (R Z5160 u84 84) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6046,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u116 Z2694 116),(R Z7250 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4055 u14 14)⟩,⟨⟨(R u7 Z720 7),(R Z5321 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1761 u102 102),Z6426,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z3055 121),(R Z7593 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5616 u42 42),Z1088,Z1088⟩,⟨(R (R Z2105 u42 42) u45 45),Z6795,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,Z3501⟩,⟨⟨(R u7 Z304 7),(R Z5058 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R Z5797 u48 48) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z6941 u80 80) u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3778⟩,⟨⟨Z512,(R Z5195 u90 90),Z512,Z512⟩,⟨(R u93 Z1583 93),Z6134,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2837,(R (R Z7406 u80 80) u104 104),Z2837,Z2837⟩,(R Z4130 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z6522,Z1814,Z1814⟩,⟨Z3231,(R Z7713 u104 104),Z3231,Z3231⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4965 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1123,(R (R Z5664 u42 42) u45 45),Z1123,Z1123⟩,⟨Z2202,Z6832,Z2202,Z2202⟩,Z3531⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R (R Z5824 u45 45) u117 117),Z1369,Z1369⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7075 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3825⟩,⟨⟨(R u76 Z586 76),Z5241,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1643,Z6218,Z1643,Z1643⟩,⟨(R u57 Z2941 57),(R Z7496 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4184 u84 84)⟩,⟨⟨Z877,(R (R Z5397 u48 48) u90 90),Z877,Z877⟩,⟨Z1846,Z6626,Z1846,Z1846⟩,⟨Z3323,(R Z7753 u28 28),Z3323,Z3323⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5014 u14 14) u42 42) u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5691 u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2283 76),Z6859,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3613⟩,⟨⟨(R u7 Z343 7),(R (R Z5123 u84 84) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1391,Z5974,Z1391,Z1391⟩,⟨(R Z2637 u52 52),(R Z7158 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3875⟩,⟨⟨(R u93 Z644 93),(R Z5286 u45 45),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1700 65),Z6350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7539,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z921,(R (R Z5465 u42 42) u45 45),Z921,Z921⟩,⟨(R Z1923 u117 117),Z6720,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3378,Z7820,Z3378,Z3378⟩,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4925 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5495 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z6757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3445⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5040 u14 14) u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1217 120),(R Z5778 u42 42),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2435,Z6893,Z2435,Z2435⟩,Z3696⟩,⟨⟨(R u65 Z431 65),(R (R Z5171 u45 45) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6074,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7265,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R Z4084 u14 14) u42 42)⟩,⟨⟨(R u71 Z742 71),(R (R Z5343 u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z6446,Z1765,Z1765⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7605,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4443 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4948 u14 14) u90 90) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5621 u107 107) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z6801 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3509⟩,⟨⟨(R u7 Z314 7),(R (R Z5065 u45 45) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5802 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),(R Z6961 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786⟩,⟨⟨Z519,(R (R Z5200 u45 45) u90 90),Z519,Z519⟩,⟨(R u93 Z1592 93),(R Z6150 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2843,(R Z7437 u80 80),Z2843,Z2843⟩,(R Z4142 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5378 u42 42) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z6546 u28 28),Z1818,Z1818⟩,⟨Z3254,(R Z7733 u28 28),Z3254,Z3254⟩,(R (R Z4554 u42 42) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4984 u14 14) u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R Z5671 u42 42),Z1127,Z1127⟩,⟨Z2209,(R Z6841 u28 28),Z2209,Z2209⟩,Z3550⟩,⟨⟨(R u71 Z331 71),(R (R Z5087 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R Z5838 u48 48),Z1375,Z1375⟩,⟨(R u116 Z2589 116),(R Z7097 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3837⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5256,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6242,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2949 121),(R Z7512 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4227 u48 48)⟩,⟨⟨Z884,(R (R Z5402 u48 48) u90 90),Z884,Z884⟩,⟨Z1853,(R Z6654 u104 104),Z1853,Z1853⟩,⟨Z3333,(R Z7763 u28 28),Z3333,Z3333⟩,(R (R Z4635 u45 45) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5019 u14 14) u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5755 u42 42) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2288 76),Z6865,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3619⟩,⟨⟨(R u71 Z366 71),(R (R Z5134 u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,(R Z5990 u28 28),Z1427,Z1427⟩,⟨(R u116 Z2643 116),(R (R Z7197 u80 80) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3883⟩,⟨⟨Z695,(R Z5293 u48 48),Z695,Z695⟩,⟨Z1706,Z6366,Z1706,Z1706⟩,⟨(R u57 Z3020 57),(R Z7557 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4291 u90 90)⟩,⟨⟨Z932,(R (R Z5469 u42 42) u117 117),Z932,Z932⟩,⟨(R u38 Z1931 38),(R Z6733 u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3386,(R Z7834 u104 104),Z3386,Z3386⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4931 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u29 29),(R Z5589 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2021 71),Z6771,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3470⟩,⟨⟨(R Z268 u14 14),(R Z5045 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u120 Z1228 120),(R (R Z5784 u42 42) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2448 u107 107),Z6897,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3725⟩,⟨⟨(R u76 Z467 76),(R (R Z5176 u48 48) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1542 126),Z6090,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7275,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4099 u14 14)⟩,⟨⟨(R u71 Z749 71),(R (R Z5353 u42 42) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,Z6478,Z1771,Z1771⟩,⟨(R u116 Z3106 116),(R Z7623 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4956 u14 14) u42 42),Z35,Z35⟩,⟨Z1107,(R Z5627 u45 45),Z1107,Z1107⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,Z3519⟩,⟨⟨(R u71 Z318 71),(R Z5071 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z5810 u107 107),Z1341,Z1341⟩,⟨(R u121 Z2541 121),(R Z6995 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩,⟨⟨Z531,(R Z5207 u90 90),Z531,Z531⟩,⟨Z1604,Z6178,Z1604,Z1604⟩,⟨(R u120 Z2859 120),(R Z7461 u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4162 u48 48) u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z6566 u28 28),Z1823,Z1823⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7742 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4567 u42 42)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4993 u14 14) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z6847 u28 28),Z2242,Z2242⟩,Z3568⟩,⟨⟨(R u7 Z335 7),(R Z5097 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R Z5846 u48 48),Z1379,Z1379⟩,⟨(R u116 Z2602 116),(R Z7123 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3859⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5270 u42 42) u48 48),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1666 1),(R Z6302 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2955 121),(R Z7523 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4247⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5433 u42 42),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1860 116),(R Z6686 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3353,Z7778,Z3353,Z3353⟩,(R Z4654 u48 48)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5024 u14 14) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1172 71),(R (R Z5760 u42 42) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,(R Z6877 u104 104),Z2336,Z2336⟩,Z3645⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5150 u42 42) u48 48) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1475 93),Z6006,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u116 Z2647 116),Z7206,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3915⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5298,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u38 Z1724 38),(R Z6382 u104 104),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z3030 57),Z7581,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4311 u90 90)⟩,⟨⟨Z942,(R (R Z5474 u48 48) u107 107),Z942,Z942⟩,⟨(R u46 (R u38 Z1939 38) 46),Z6739,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,Z3413,(R (R Z4904 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4936 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z5611 u42 42),Z1076,Z1076⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6786 u80 80),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3489⟩,⟨⟨(R Z295 u102 102),(R Z5050 u14 14),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 Z1244 57),(R (R Z5791 u45 45) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2453 u107 107),Z6919,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3756⟩,⟨⟨(R u76 Z481 76),(R Z5181 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1560,Z6114,Z1560,Z1560⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7335,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4115 u14 14)⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5358 u90 90),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1788,Z6506,Z1788,Z1788⟩,⟨(R u126 Z3206 126),(R (R Z7692 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4474 u42 42)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4960 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z5638,Z1114,Z1114⟩,⟨(R Z2188 u110 110),Z6821,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3525⟩,⟨⟨(R u71 Z322 71),(R (R Z5076 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5819 u45 45) u48 48) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2556 u117 117),(R Z7028 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3818⟩,⟨⟨(R u76 Z576 76),(R Z5215 u48 48),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6198,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7479 u80 80) u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4171 u84 84)⟩,⟨⟨Z859,(R (R Z5391 u45 45) u90 90),Z859,Z859⟩,⟨Z1831,Z6602,Z1831,Z1831⟩,⟨Z3317,(R Z7747 u28 28),Z3317,Z3317⟩,(R Z4583 u42 42)⟩⟩,⟨⟨⟨Z87,(R Z5000 u14 14),Z87,Z87⟩,⟨(R u7 Z1143 7),(R Z5685 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2279,Z6852,Z2279,Z2279⟩,Z3575⟩,⟨⟨(R u7 Z339 7),(R (R Z5119 u45 45) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1387,Z5958,Z1387,Z1387⟩,⟨Z2626,(R Z7147 u104 104),Z2626,Z2626⟩,Z3863⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z5276 u42 42),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u65 Z1692 65),(R (R Z6330 u80 80) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2962 121),(R Z7527 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4263 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5445 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1897 u45 45),Z6713,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3372,Z7800,Z3372,Z3372⟩,(R Z4667 u48 48)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5030 u14 14) u45 45),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1184,(R (R Z5766 u42 42) u45 45),Z1184,Z1184⟩,⟨(R (R Z2345 u110 110) u125 125),Z6885,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3656⟩,⟨⟨(R u1 Z402 1),(R (R Z5156 u42 42) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1484 93),Z6026,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2656,(R Z7222 u104 104),Z2656,Z2656⟩,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z713 7),(R (R Z5317 u42 42) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,Z6406,Z1752,Z1752⟩,⟨(R u57 Z3034 57),(R Z7589 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4342 u48 48)⟩,⟨⟨(R Z964 u84 84),(R Z5482 u45 45),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),Z6744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3422,(R (R Z4909 u14 14) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26131 ok26131)
