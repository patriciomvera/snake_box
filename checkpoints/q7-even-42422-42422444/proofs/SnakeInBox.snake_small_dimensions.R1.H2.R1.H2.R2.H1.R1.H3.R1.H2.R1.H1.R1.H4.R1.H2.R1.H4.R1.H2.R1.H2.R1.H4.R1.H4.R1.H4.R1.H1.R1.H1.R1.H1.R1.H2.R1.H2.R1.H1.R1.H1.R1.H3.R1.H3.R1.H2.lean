import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37108 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490125) (lf 1044925280483049492) (lf 155653)) (node (lf 6862972516324592599178) (lf 1053928081825431576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 112162400469046) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638249672) (lf 1130525562596212762) (lf 15638249672) (lf 15638249672))) (node (node (lf 42334217805837) (lf 3187075) (lf 8781623039076013375510) (lf 42334217805837)) (node (lf 532529) (lf 126450683117592) (lf 532529) (lf 532529)) (node (lf 1712209) (lf 116561118134336) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 1130534360165761072) (lf 974947) (lf 974947))) (node (node (lf 48929945346057) (lf 981879282806915083) (lf 855785095410728998) (lf 48929945346057)) (node (lf 9224227824150619963546) (lf 11543150636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691792317210304249880) (lf 8634085152666482901082) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056429) (lf 6272568599774962565128) (lf 2056429) (lf 2056429))) (node (node (lf 1335331) (lf 109957874253835) (lf 1044946176573243466) (lf 1335331)) (node (lf 55530505150531) (lf 1035930175722176564) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321437) (lf 1130494775330652172) (lf 15101321437) (lf 15101321437)) (node (lf 3375389) (lf 8560289124092278980616) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3440987) (lf 936845484885409812) (lf 1597579)) (node (lf 11068532859376786243596) (lf 109955995041816) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8634058124478159274122) (lf 1116992771199893558) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 1103500666968145956) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 139271) (lf 100064886702104) (lf 1044936278955327514) (lf 139271)) (node (lf 12550824099) (lf 981870486713958428) (lf 12550824099) (lf 12550824099)) (node (lf 123159329734856) (lf 112163608428616) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023651) (lf 1130517868430622782) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 119852807651339) (lf 7969930279830390702118) (lf 120409073885339)) (node (lf 11732417495893667069982) (lf 7822284272944942678060) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 50033349713947) (lf 15435874404) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 7674584199774221926408) (lf 17248821441) (lf 17248821441))) (node (node (lf 6778429477) (lf 1008922871206674443) (lf 8191291225207982391364) (lf 6778429477)) (node (lf 7822338331541218279556) (lf 13422362676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 134701180551188) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 7231799293808627335180) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 972891874627551252) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 102261292744728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 8486421110491804434490) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 1130531060959739942) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473609) (lf 774704900767711243) (lf 7453232293481722200100) (lf 3288473609)) (node (lf 105015777091751) (lf 9150485866255372320796) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308436063486623812) (lf 136352864600136) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147495) (lf 1103509466014089296) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684861595) (lf 1008906381418037302) (lf 8560199070791429079082) (lf 12684861595)) (node (lf 21475369022) (lf 8633995055385167888428) (lf 21475369022) (lf 21475369022)) (node (lf 9224362949183415074970) (lf 1130488177992351752) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 7010555456314998652936) (lf 3260681) (lf 3260681))) (node (node (lf 126455515504802) (lf 1117012562409111563) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535120437257) (lf 14630469684) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257891) (lf 134705744510996) (lf 15638257891) (lf 15638257891)) (node (lf 3473719) (lf 7453277316283856453644) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13422895236) (lf 3342703) (lf 8781397859094644441110) (lf 13422895236)) (node (lf 11879702695) (lf 112156897542168) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 8634112156672061128762) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 1130534359763107882) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801155093) (lf 85771235917852) (lf 936849888569327652) (lf 46732801155093)) (node (lf 16644513974) (lf 1116978477548732444) (lf 16644513974) (lf 16644513974)) (node (lf 1728663) (lf 8634112166567665778764) (lf 1728663) (lf 1728663)) (node (lf 141303956054201) (lf 8559919828922833928200) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1826975) (lf 102263910334522) (lf 8191264192615101841456) (lf 1826975)) (node (lf 141300197695665) (lf 1116987273641754668) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 1103496267042521096) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277077) (lf 7453367386077380771848) (lf 3277077) (lf 3277077))) (node (node (lf 1400875) (lf 1053968765970890854) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 7527109351664846848054) (lf 14564270217) (lf 14564270217)) (node (lf 8121032807) (lf 1130525562327777302) (lf 8121032807) (lf 8121032807)) (node (lf 3506497) (lf 936831191234035732) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 909818389160312852) (lf 155659)) (node (lf 8633913991695749628042) (lf 819749693805658136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416455883) (lf 8634031089679745056822) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030211084331) (lf 1103475378200330276) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 7453223280784909303834) (lf 81000834017453136398098442)) (node (lf 105564995961004) (lf 1053968763756265496) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 8634085138372831739968) (lf 6510223437) (lf 6510223437)) (node (lf 1007699) (lf 134704134553680) (lf 1007699) (lf 1007699))) (node (node (lf 1269787) (lf 94564711235595) (lf 972878685722574886) (lf 1269787)) (node (lf 12685107373) (lf 7822239236948668891180) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 126458467762266) (lf 14564368585) (lf 14564368585)) (node (lf 2105581) (lf 7453160220494521352200) (lf 2105581) (lf 2105581))) (node (node (lf 11476967587) (lf 13422911560) (lf 1071975470918910040) (lf 11476967587)) (node (lf 55531042086981) (lf 918839882200645684) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821471) (lf 1130500272888872972) (lf 17248821471) (lf 17248821471)) (node (lf 3490077) (lf 747674506507747340) (lf 3490077) (lf 3490077)))) (node (node (node (lf 873787397950750852) (lf 3162463) (lf 107764488110100) (lf 873787397950750852)) (node (lf 95119232770189) (lf 123151745187864) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 128655075131446) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224435015574619766954) (lf 1130496976098770982) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 253963) (lf 112155286503435) (lf 7674728324857902694426) (lf 253963)) (node (lf 1387172460461703188) (lf 10469408796) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107586579) (lf 8634058121173113978952) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 1130534361105285182) (lf 2056403) (lf 2056403))) (node (node (lf 8043492070650799079562) (lf 9328951348) (lf 7453277332776530870314) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 8486367059599694495788) (lf 106115691405471) (lf 106115691405471)) (node (lf 12765696388194831515674) (lf 128658296356966) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 6494001586253917896712) (lf 3195139) (lf 3195139))) (node (node (lf 94569074278532) (lf 1053958868151468043) (lf 8560289157077627813956) (lf 94569074278532)) (node (lf 954875284611965060) (lf 1117004865827602484) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 59930430972003) (lf 138000118136852) (lf 59930430972003) (lf 59930430972003)) (node (lf 3440941) (lf 6272586616372495335436) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 1044953867785797652) (lf 13221798021)) (node (lf 1433647) (lf 954868679756480536) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 954865382295502906) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307833036972) (lf 101166479269930) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1543675923) (lf 819740903416971292) (lf 7010528450110397169700) (lf 1543675923)) (node (lf 105015642742935) (lf 9150503880653881835548) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 9150539935839179931724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2040055) (lf 1103509466550960216) (lf 2040055) (lf 2040055))) (node (node (lf 14832345229) (lf 1116992772475125814) (lf 909828291610361904) (lf 14832345229)) (node (lf 106115691421873) (lf 954857685714108460) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832853149) (lf 1130494775062216712) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 7969786148149640167432) (lf 3244301) (lf 3244301))) (node (node (lf 3288653861) (lf 123152013983755) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852041) (lf 15033172020) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 1130488178931875862) (lf 16577798375) (lf 16577798375)) (node (lf 3473723) (lf 972878683977744396) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106507) (lf 3482023) (lf 7453277321781414592534) (lf 106507)) (node (lf 12819226795) (lf 1035944469373550616) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 7822320312737077985344) (lf 7449731147) (lf 7449731147)) (node (lf 7449944145) (lf 1130507971886301232) (lf 7449944145) (lf 7449944145))) (node (node (lf 83418980840614172431630340) (lf 10469212171) (lf 7674728330355460833316) (lf 83418980840614172431630340)) (node (lf 34638576050203) (lf 136349911810076) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568621060246) (lf 128656551526476) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 9445854497302812229816) (lf 747672307484491784) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819095703) (lf 1116994970222805003) (lf 8560226095687728234544) (lf 12819095703)) (node (lf 1597507) (lf 9150638997438796218412) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 1103509461182251016) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 8560172030501967134728) (lf 3227927) (lf 3227927))) (node (node (lf 90068884532267570048622602) (lf 15704342539) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455598217) (lf 102266795671606) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032805) (lf 765696606900404250) (lf 8121032805) (lf 8121032805)) (node (lf 3195205) (lf 792718200033984532) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 1044926379994693652) (lf 548899)) (node (lf 24741897609229) (lf 954857684640038936) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 8634058111277509328950) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261609002) (lf 1130500274499485732) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552835717) (lf 3539325) (lf 7453250302382673575962) (lf 112711552835717)) (node (lf 3691421747) (lf 6862963500321660567580) (lf 3691421747) (lf 3691421747)) (node (lf 114912858317001) (lf 126456722931776) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 138003608961118) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 1116987274916986924) (lf 7453340380972290916390) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 8633895976193365557292) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 1035951066443448416) (lf 16711885001) (lf 16711885001)) (node (lf 2007261) (lf 7453178234893030866952) (lf 2007261) (lf 2007261))) (node (node (lf 12013854883) (lf 981896878281670732) (lf 7969903271426765963326) (lf 12013854883)) (node (lf 112713432342723) (lf 1053947873035026484) (lf 112713432342723) (lf 112713432342723)) (node (lf 17248821457) (lf 909804098797781004) (lf 17248821457) (lf 17248821457)) (node (lf 3260711) (lf 855760899175251980) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 909831583300042772) (lf 2483101701)) (node (lf 97318390243469) (lf 426008) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 8633941019886220738618) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742821) (lf 138001058676774) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695883) (lf 119852807421963) (lf 8191264180520473935898) (lf 1695883)) (node (lf 34638307680295) (lf 8043618171436002656284) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916691) (lf 9150593976835685220424) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1130517869235929162) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 837769595577647158) (lf 1044936280029069354) (lf 1286173)) (node (lf 7084410014100092207262) (lf 7822320301741961707564) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 121510733373595) (lf 134705744666728) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 7674593206973476683784) (lf 3260675) (lf 3260675))) (node (node (lf 6912532515) (lf 14227767307) (lf 8560289163674697580624) (lf 6912532515)) (node (lf 1892553) (lf 116554944118836) (lf 1892553) (lf 1892553)) (node (lf 107598678076773038304280612) (lf 16845832212) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 8560027917512914272268) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3391851) (lf 7010456384819777716246) (lf 319495)) (node (lf 7449485359) (lf 918844280247222296) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 116560715481146) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 1103492970789290026) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 918820090991050763) (lf 7010555471708161441828) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8634031075386093895708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854716100) (lf 1008918473428697164) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2023607) (lf 1130534363923857512) (lf 2023607) (lf 2023607))) (node (node (lf 4228112411) (lf 900822189384204346) (lf 1044936280431722544) (lf 4228112411)) (node (lf 141300197744825) (lf 8634058105779951190060) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832804045) (lf 1130500272620437512) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 909828288926007304) (lf 3211535) (lf 3211535))) (node (node (lf 7046832167) (lf 1117015860944044043) (lf 7046832167) (lf 7046832167)) (node (lf 14027399365) (lf 819252) (lf 14027399365) (lf 14027399365)) (node (lf 16577847527) (lf 1130500273559961622) (lf 16577847527) (lf 16577847527)) (node (lf 3211583) (lf 8560199054298754662412) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1155211) (lf 3252619) (lf 1044936278686892054) (lf 1155211)) (node (lf 16040583343) (lf 119853479051288) (lf 16040583343) (lf 16040583343)) (node (lf 14966989007) (lf 7822338327135587500096) (lf 14966989007) (lf 14966989007)) (node (lf 7315726385) (lf 1103496269726875696) (lf 7315726385) (lf 7315726385))) (node (node (lf 10256632912558071889926) (lf 837764092583575563) (lf 8560226089090658467876) (lf 10256632912558071889926)) (node (lf 105016045559963) (lf 918828887084269612) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332377) (lf 123159530176596) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007707) (lf 882780298318872584) (lf 1007707) (lf 1007707))) (node (node (lf 15100797085) (lf 954868679756480523) (lf 1044939579503476798) (lf 15100797085)) (node (lf 14161584323) (lf 918834384642424884) (lf 14161584323) (lf 14161584323)) (node (lf 14967070927) (lf 134699569807372) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 8191264170624869285896) (lf 3408153) (lf 3408153))) (node (node (lf 129204361732267) (lf 819740897712504856) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311039013001) (lf 8265042165009354391606) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121032805) (lf 101165405528090) (lf 8121032805) (lf 8121032805)) (node (lf 3408201) (lf 747687700647411732) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 909820588183601172) (lf 1335429)) (node (lf 59926403915789) (lf 1035922479140667416) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043708269824413548682) (lf 8634085132875273601078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307900137643) (lf 1103489671851704356) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 918828891447050372) (lf 85771235328024) (lf 882806692369694746) (lf 918828891447050372)) (node (lf 3959840787) (lf 9150359765465805717532) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229322191048) (lf 7822338331533634011208) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007267) (lf 138004682702958) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 109955995041803) (lf 7674755353052736733222) (lf 102815008792731)) (node (lf 35738356244511) (lf 837764095402262572) (lf 35738356244511) (lf 35738356244511)) (node (lf 1117015867454554312) (lf 128657893703776) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1810621) (lf 6493992579054663139336) (lf 1810621) (lf 1810621))) (node (node (lf 8338730055520019054755) (lf 1053954472319729740) (lf 7674755369545411149892) (lf 8338730055520019054755)) (node (lf 112713432342661) (lf 954873077803057204) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181475939) (lf 1103509461450686476) (lf 7181475939) (lf 7181475939)) (node (lf 3522857) (lf 972854491231715340) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 936859778536783892) (lf 4630618117)) (node (lf 103915460010125) (lf 1053942375476805656) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301387) (lf 9150485882748046737466) (lf 121510062301387) (lf 121510062301387)) (node (lf 893005) (lf 1130517866820010022) (lf 893005) (lf 893005))) (node (node (lf 113261375897738) (lf 6711083019) (lf 6272640672762163413028) (lf 113261375897738)) (node (lf 65425170161687) (lf 7822284264148849655836) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698569923) (lf 9150620998433449492552) (lf 14698569923) (lf 14698569923)) (node (lf 958549) (lf 1130531063375659082) (lf 958549) (lf 958549))) (node (node (lf 156132597514252) (lf 954863185889493046) (lf 7969876238833885413418) (lf 156132597514252)) (node (lf 864796144030826654) (lf 8043699245025388494892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 120410684874907) (lf 137997836255240) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 7231889363602151653384) (lf 3383707) (lf 3383707))) (node (node (lf 127005338427555) (lf 119853479051275) (lf 127005338427555) (lf 127005338427555)) (node (lf 126457663258818) (lf 14227767348) (lf 126457663258818) (lf 126457663258818)) (node (lf 1892455) (lf 114357464334356) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 8560036924712169029644) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4899151881) (lf 3539307) (lf 7453223278585886048278) (lf 4899151881)) (node (lf 4228243495) (lf 1053952271081603096) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 123157785346106) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877774) (lf 1130522265135022122) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 945853788618670227) (lf 981870486713761803) (lf 7969786163542802956324) (lf 945853788618670227)) (node (lf 136902151184567) (lf 119857237147676) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967054487) (lf 1035940071327170636) (lf 14967054487) (lf 14967054487)) (node (lf 1693419988264583256) (lf 7231754255613330292744) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6375858207) (lf 981886979388424203) (lf 7674728336952530599984) (lf 6375858207)) (node (lf 106115557171377) (lf 8634085127377715462188) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690034767) (lf 1130507969201946632) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 1071957875511640072) (lf 3326223) (lf 3326223))) (node (node (lf 7046733833) (lf 128652189450340) (lf 7046733833) (lf 7046733833)) (node (lf 14564335817) (lf 1117021358502264884) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 1130507970141470742) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 765694402843820052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3449251) (lf 7674728322658879438870) (lf 1155085)) (node (lf 3288702993) (lf 14630469656) (lf 3288702993) (lf 3288702993)) (node (lf 16040714443) (lf 8043735284817523802176) (lf 16040714443) (lf 16040714443)) (node (lf 1657385143260479536) (lf 1130525564072607792) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12282224791) (lf 918828887084204043) (lf 828759099599880230) (lf 12282224791)) (node (lf 105015911211163) (lf 94564711301164) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 9150621005030519259220) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056379) (lf 1044909887320129544) (lf 2056379) (lf 2056379))) (node (node (lf 15033680028) (lf 918844284475113544) (lf 999906881764573252) (lf 15033680028)) (node (lf 1859779) (lf 100062269456436) (lf 1859779) (lf 1859779)) (node (lf 53332690018385) (lf 1130488178260787212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 8560226073697495678984) (lf 3244315) (lf 3244315))) (node (node (lf 102816082649251) (lf 918820090991050776) (lf 102816082649251) (lf 102816082649251)) (node (lf 50032947060803) (lf 8043699250522946633782) (lf 50032947060803) (lf 50032947060803)) (node (lf 860233) (lf 909811795379175450) (lf 860233) (lf 860233)) (node (lf 3375437) (lf 855774093314916372) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3539277) (lf 792724797103849492) (lf 286725)) (node (lf 8633859947400709554314) (lf 1116978477548142616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291179273090748661770) (lf 8265096208204882935862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093896) (lf 1130531060154433562) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 6272631660065350516762) (lf 80999653353768227677749252)) (node (lf 106114751783085) (lf 128649974808600) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465229) (lf 8634058116775067467840) (lf 5436465229) (lf 5436465229)) (node (lf 974931) (lf 138001461477438) (lf 974931) (lf 974931))) (node (node (lf 48929945329673) (lf 981879286095626284) (lf 882806693175001126) (lf 48929945329673)) (node (lf 9224218816401005428890) (lf 6863008545114027376684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900403601361141784) (lf 1053962166686482522) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2056413) (lf 6493929528659879837704) (lf 2056413) (lf 2056413))) (node (node (lf 2885984291) (lf 109960491728968) (lf 972891881070067792) (lf 2885984291)) (node (lf 46734412161093) (lf 1053944574500094004) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 1103475376589717516) (lf 15101321433) (lf 15101321433)) (node (lf 3391773) (lf 675616911396077580) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3473755) (lf 972874282441244692) (lf 1335443)) (node (lf 97318390292645) (lf 112155286732824) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 12214632502) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498250) (lf 1130525563267301412) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 253969) (lf 102258473893899) (lf 7453340374375221149722) (lf 253969)) (node (lf 12550824083) (lf 85768618278940) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 954873078876897352) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1130522266477199422) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 119856096297012) (lf 8560226090190170095654) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 8043645201829859950636) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765696389844703002698) (lf 1117021358502264932) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141303889002688) (lf 7969732104954111623176) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 55528894341157) (lf 1008922874092453972) (lf 8560226106682844512324) (lf 55528894341157)) (node (lf 918844288368394372) (lf 954875276826345524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15772442819) (lf 137999715434516) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 7453160222693544607756) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 1044949469739221012) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 1053944574500093976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 9150503897146556252218) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 1130534359494672422) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957257) (lf 774704907143184412) (lf 7674593222366639472676) (lf 5435957257)) (node (lf 105015777091735) (lf 109961632350236) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308436063486623764) (lf 8265096220299510841420) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147447) (lf 1103512764549021776) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832345243) (lf 100064887078966) (lf 8781559999676346351658) (lf 14832345243)) (node (lf 175926223028272) (lf 9150503889449974857772) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305051) (lf 1103472077786349576) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 7231916385199915925512) (lf 3326217) (lf 3326217))) (node (node (lf 126456052375714) (lf 14630469639) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166948361) (lf 123152013983796) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608643239) (lf 127551604064276) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359035) (lf 8560081960708442816524) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13422895236) (lf 3408241) (lf 7453250300183650320406) (lf 13422895236)) (node (lf 12819243183) (lf 1035940071326973976) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 126456320278586) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 134702523875376) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801187861) (lf 1053928081825431563) (lf 972878685588357156) (lf 46732801187861)) (node (lf 136352328261814) (lf 10469802012) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023647) (lf 9150621000632472748108) (lf 2023647) (lf 2023647)) (node (lf 136904835801273) (lf 675614712372822024) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579287) (lf 1035930178205564986) (lf 8560199074089963962416) (lf 10671579287)) (node (lf 17248559289) (lf 11543543852) (lf 17248559289) (lf 17248559289)) (node (lf 1576312652513787934) (lf 1130517864806744072) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3326229) (lf 7674728314962298044424) (lf 3326229) (lf 3326229))) (node (node (lf 58827831877675) (lf 1117019160754192486) (lf 58827831877675) (lf 58827831877675)) (node (lf 15638012041) (lf 8043618185729653817398) (lf 15638012041) (lf 15638012041)) (node (lf 7047274569) (lf 1130534358420930582) (lf 7047274569) (lf 7047274569)) (node (lf 3522881) (lf 972859988789870612) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 936839987327189012) (lf 286731)) (node (lf 1417261) (lf 864785690750451736) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 9150539923744552026166) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076801067) (lf 1130496975964553252) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 828753601236353050) (lf 81000834017453136196747268)) (node (lf 12886352046) (lf 15704342552) (lf 12886352046) (lf 12886352046)) (node (lf 6510223433) (lf 1116998268758032448) (lf 6510223433) (lf 6510223433)) (node (lf 1007667) (lf 138002669437008) (lf 1007667) (lf 1007667))) (node (node (lf 50029725442067) (lf 1053936877918584843) (lf 999900283486847014) (lf 50029725442067)) (node (lf 12685107357) (lf 8043600165833586163756) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 9150639022727563657306) (lf 16711885013) (lf 16711885013)) (node (lf 2105565) (lf 8781325793804024987656) (lf 2105565) (lf 2105565))) (node (node (lf 12013838499) (lf 954875276826345483) (lf 1071984267011932264) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 954868679756480564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305041) (lf 138001058463756) (lf 15101305041) (lf 15101305041)) (node (lf 3522845) (lf 765688905285664780) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3211615) (lf 111063023042580) (lf 1089541)) (node (lf 130303739125925) (lf 6711312408) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 136351656640566) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444022773874507946) (lf 1103478676869480486) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 81605370723245044590002182) (lf 112159514787864) (lf 8560172040397571784730) (lf 81605370723245044590002182)) (node (lf 11363716796102272647188) (lf 819740900799725596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1745107) (lf 9150566955237920948296) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 1130514570298343492) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539944263818) (lf 136347495333899) (lf 8560081977201117233194) (lf 8043618172539944263818)) (node (lf 106115691372719) (lf 9150449846254446313516) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610379350219) (lf 136354877866086) (lf 122610379350219) (lf 122610379350219)) (node (lf 3219847) (lf 828753600028393480) (lf 3219847) (lf 3219847))) (node (node (lf 11074289796) (lf 1053958870366240852) (lf 8560226109981379395658) (lf 11074289796)) (node (lf 1646787) (lf 13690830900) (lf 1646787) (lf 1646787)) (node (lf 57731139018789) (lf 96765278027796) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 828747003226963980) (lf 3457325) (lf 3457325)))) (node (node (node (lf 882795696314450053) (lf 3359079) (lf 1071975465952673812) (lf 882795696314450053)) (node (lf 3288719403) (lf 981890277923356696) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301325) (lf 8486457139288823463994) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 138001058709546) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 837755301926486044) (lf 7453250307880231714852) (lf 1812111379)) (node (lf 135802505322647) (lf 112160655638556) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269854716114) (lf 116561923440716) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16712130743) (lf 1130534362850115672) (lf 16712130743) (lf 16712130743))) (node (node (lf 990895282651873420) (lf 12214255627) (lf 936849889374634032) (lf 990895282651873420)) (node (lf 12953575613) (lf 8634031084182186917932) (lf 12953575613) (lf 12953575613)) (node (lf 15101305045) (lf 1103475376321282056) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 8560081958509419560968) (lf 3293453) (lf 3293453))) (node (node (lf 2617548809) (lf 123154631262304) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874249) (lf 126450683117620) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1130493676490096662) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 1044936278015803404) (lf 3506491) (lf 3506491)))) (node (node (node (lf 221195) (lf 3539313) (lf 7969786155846221561878) (lf 221195)) (node (lf 16040452267) (lf 1053958868151468056) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 8043681241621995257920) (lf 7449862223) (lf 7449862223)) (node (lf 7449944113) (lf 1130511270421233712) (lf 7449944113) (lf 7449944113))) (node (node (lf 1237015) (lf 94567328546860) (lf 8560172045895129923620) (lf 1237015)) (node (lf 11585104751532957909034) (lf 819749693805723692) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777753) (lf 136353133035596) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 792708304429285384) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14966579351) (lf 1116994971498381370) (lf 8560262124484747264048) (lf 14966579351)) (node (lf 5033730115) (lf 128654404042796) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 1130531058946473992) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 8781532959386884407304) (lf 3277079) (lf 3277079))) (node (node (lf 90068884532267569981440010) (lf 16643981323) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906181) (lf 7527136373262611120182) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 765696607303057434) (lf 7047258185) (lf 7047258185)) (node (lf 3227973) (lf 101165404733460) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 1071947978161569812) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 981879282806915096) (lf 59926403964965) (lf 59926403964965)) (node (lf 129206509461699) (lf 119858981978166) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288167125515646877738) (lf 134702523777060) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112711552966797) (lf 3383707) (lf 7674611231267590848538) (lf 112711552966797)) (node (lf 3959857203) (lf 7527046286976412385308) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 9150639008433912496192) (lf 123709085573325) (lf 123709085573325)) (node (lf 111830139851395718072385586) (lf 134705745166440) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 11543085067) (lf 7453367402570055188518) (lf 85232590831888008332066826)) (node (lf 864795044787617948) (lf 100067101294636) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 136904298930389) (lf 1053965465221365856) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007229) (lf 7674539163777948139528) (lf 2007229) (lf 2007229))) (node (node (lf 15235080355) (lf 1008918476045942860) (lf 8191264200311683235902) (lf 15235080355)) (node (lf 117111478853827) (lf 1116998268757737524) (lf 117111478853827) (lf 117111478853827)) (node (lf 9445746397716005191888) (lf 1130514566540247052) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309863) (lf 882782497342128140) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 972881979022753812) (lf 4630585349)) (node (lf 130304007577765) (lf 954863182198259736) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 9150449853951027707962) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742797) (lf 1130507971215212582) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433759) (lf 119856096296984) (lf 8560199061995336056858) (lf 1433759)) (node (lf 34638307680279) (lf 9150422815860589019164) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794259) (lf 123158724870216) (lf 1794259) (lf 1794259)) (node (lf 9224480056518695862450) (lf 1130522267282505802) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15944730714125) (lf 864791188308672523) (lf 7453340383171314171946) (lf 15944730714125)) (node (lf 864796144299327662) (lf 8265042159511796252716) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610245066955) (lf 1103458883646619656) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 7969741112153366380552) (lf 3318163) (lf 3318163))) (node (node (lf 6912663591) (lf 14228217940) (lf 8781695132953935151192) (lf 6912663591)) (node (lf 1695939) (lf 1035944469373550644) (lf 1695939) (lf 1695939)) (node (lf 107598678058756990325784612) (lf 138001460477972) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391797) (lf 6494001588452941152268) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3441003) (lf 7453178242589612261398) (lf 1122313)) (node (lf 3154468903) (lf 954873077803057176) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 8634058113476532584506) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503516619794991923246) (lf 1130514568553513002) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 918820095219302428) (lf 7231916400593078714404) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9150539909450900865052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777875) (lf 8486511192379956658252) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 630578715964833800) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 918836587893719098) (lf 1071957878195994672) (lf 6375596059)) (node (lf 12953575601) (lf 9150566939844758159404) (lf 12953575601) (lf 12953575601)) (node (lf 14832803997) (lf 134702523547656) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 936849886690279432) (lf 3244303) (lf 3244303))) (node (node (lf 7046750217) (lf 15033171979) (lf 7046750217) (lf 7046750217)) (node (lf 14564270277) (lf 1053968763756265524) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 134702523662358) (lf 16040911015) (lf 16040911015)) (node (lf 3244351) (lf 693636807732150292) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1269899) (lf 3375481) (lf 7453340372176197894166) (lf 1269899)) (node (lf 8781505959783715651750) (lf 1035947767908483096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730831) (lf 918839883811356736) (lf 16040730831) (lf 16040730831)) (node (lf 7315529777) (lf 1130517867491098672) (lf 7315529777) (lf 7315529777))) (node (node (lf 10256632915856673923078) (lf 837764098019508268) (lf 8781623046772594769956) (lf 10256632915856673923078)) (node (lf 103916399648923) (lf 954857684640104492) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 1035944469373681748) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 909801896485748744) (lf 1007675) (lf 1007675))) (node (node (lf 15101075615) (lf 105559827677195) (lf 909834889216999492) (lf 15101075615)) (node (lf 15235326147) (lf 954863182198259764) (lf 15235326147) (lf 15235326147)) (node (lf 14967070879) (lf 137998104690700) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 8560199052099731406856) (lf 3490073) (lf 3490073))) (node (node (lf 102815948431523) (lf 837755296490422296) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107132035209) (lf 8633977046484216512566) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258185) (lf 138001058578458) (lf 7047258185) (lf 7047258185)) (node (lf 3195211) (lf 765702099425329172) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 972870983906312212) (lf 1597573)) (node (lf 11068532859376786292772) (lf 1053936877918584856) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8634004080183119200394) (lf 123157516910646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962059) (lf 1130514568150859812) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 918828892453707914) (lf 94560952975371) (lf 909828290133966874) (lf 918828892453707914)) (node (lf 12550856883) (lf 94568469331996) (lf 12550856883) (lf 12550856883)) (node (lf 114912791199944) (lf 8265060189303468556360) (lf 114912791199944) (lf 114912791199944)) (node (lf 2007251) (lf 1130511271360757822) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 112155286732811) (lf 7969903258232626429990) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 8633913990591875072044) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 136354475212896) (lf 1794139) (lf 1794139)) (node (lf 9445858999802391134396) (lf 828752500516749320) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1351717) (lf 13690830859) (lf 7969903274725300846660) (lf 1351717)) (node (lf 117111478853765) (lf 1008916274136809524) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 1130534357749841932) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 999876089398591500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 972888576092618772) (lf 4630683653)) (node (lf 130303739076749) (lf 12214255640) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 109963645616186) (lf 130306155323595) (lf 130306155323595)) (node (lf 892973) (lf 1130522264866586662) (lf 892973) (lf 892973))) (node (node (lf 1140957193) (lf 128649974185995) (lf 6494001601647080685604) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 9150449837458353291292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 126457259802696) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 1130534361910591562) (lf 958517) (lf 958517))) (node (node (lf 1279038238836817932) (lf 981884780365135883) (lf 7674755355251759988778) (lf 1279038238836817932)) (node (lf 860289795624386718) (lf 8265060173910305767468) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9224371956933029675210) (lf 1103464381204840456) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 7453250292487068925960) (lf 3178761) (lf 3178761))) (node (node (lf 127005875298467) (lf 119856096378970) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 1035947767908483124) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 138002668584980) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522869) (lf 828755799320117260) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760533807327459983364) (lf 3162479) (lf 828753600967917590) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 13422362648) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 1053944574500438074) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 1130525563669954602) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 981870490002604060) (lf 8191147092427720228900) (lf 29139004497941)) (node (lf 12886417590) (lf 1008892085149630492) (lf 12886417590) (lf 12886417590)) (node (lf 2023641) (lf 1053954470105088076) (lf 2023641) (lf 2023641)) (node (lf 1693419988130267224) (lf 7453115184498247565320) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302683) (lf 981886982677020730) (lf 7969876242132420296752) (lf 1302683)) (node (lf 12953559225) (lf 9150593961442522431532) (lf 12953559225) (lf 12953559225)) (node (lf 1576312652513886286) (lf 1130511267736879112) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3178773) (lf 7231979435594699227144) (lf 3178773) (lf 3178773))) (node (node (lf 7046832137) (lf 136347495727115) (lf 7046832137) (lf 7046832137)) (node (lf 15638077641) (lf 15704342580) (lf 15638077641) (lf 15638077641)) (node (lf 7047274597) (lf 1130514567211335702) (lf 7047274597) (lf 7047274597)) (node (lf 3375425) (lf 792716001010696212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 24740152582149) (lf 3473785) (lf 7674755344256643710998) (lf 24740152582149)) (node (lf 401453) (lf 123152013983768) (lf 401453) (lf 401453)) (node (lf 1827023) (lf 954868680830386240) (lf 1827023) (lf 1827023)) (node (lf 1657385143260282928) (lf 1103509463866605616) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 100066162565266) (lf 918828891312324652) (lf 7453277330577507614758) (lf 100066162565266)) (node (lf 102816351084699) (lf 1035922479140732972) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287234073) (lf 126458065109076) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007725) (lf 1071931485487005704) (lf 1007725) (lf 1007725))) (node (node (lf 123158188507292) (lf 954873077803057163) (lf 1044942878038360132) (lf 123158188507292)) (node (lf 14161633475) (lf 12214255668) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818520) (lf 1103472078054785036) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277083) (lf 8191327221019652587528) (lf 3277083) (lf 3277083))) (node (node (lf 129204361715875) (lf 981870486713761816) (lf 129204361715875) (lf 129204361715875)) (node (lf 58829979623499) (lf 918834386253217846) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032777) (lf 1130514567479771162) (lf 8121032777) (lf 8121032777)) (node (lf 3391821) (lf 909817289648668692) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 101166210138132) (lf 548869)) (node (lf 8633913991695816810634) (lf 10469212184) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385855918090) (lf 954863183272247350) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16644907208) (lf 1130534358689366042) (lf 16644907208) (lf 16644907208))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 6493992588950267789338) (lf 81000833945388945089052676)) (node (lf 105564995961004) (lf 136347495727128) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750395977) (lf 9150566950839874437184) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 134703329247300) (lf 974899) (lf 974899))) (node (node (lf 1261021641035644936) (lf 1008900880973791243) (lf 909828290939273254) (lf 1261021641035644936)) (node (lf 9224227823600260169882) (lf 7084369473998944649260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297449857048) (lf 1117012562409193562) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056381) (lf 7010438362724686807048) (lf 2056381) (lf 2056381))) (node (node (lf 2886000675) (lf 1035937874786959432) (lf 1044949475108126800) (lf 2886000675)) (node (lf 55530505183301) (lf 1116994970222805044) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490641) (lf 1130496974353940492) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440925) (lf 693631310173995020) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1044931877552914452) (lf 1597587)) (node (lf 97318390292621) (lf 116553870114840) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 8634112154473037873206) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498218) (lf 1103509463061299236) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 385041) (lf 102263909990424) (lf 7969849208440028119066) (lf 385041)) (node (lf 837769598262853778) (lf 1053928081825628188) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107603027) (lf 9150539933640156676168) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1130525565012131902) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 123154631229492) (lf 8560262118987189125158) (lf 120409073868947)) (node (lf 106115691405495) (lf 8265006130714777223212) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765696389844703002650) (lf 15704342628) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162371) (lf 8560027915313891016712) (lf 3162371) (lf 3162371))) (node (node (lf 94569074278532) (lf 116554944118795) (lf 8781587035567761784900) (lf 94569074278532)) (node (lf 954873085387358340) (lf 112156897542196) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15772442787) (lf 137999849668628) (lf 15772442787) (lf 15772442787)) (node (lf 3326251) (lf 7674521151578461880332) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 1071971067906097172) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 12482723864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 112162668904506) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 1103478677137915946) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436219409) (lf 85765396856843) (lf 7969741127546529169444) (lf 5436219409)) (node (lf 101717107859607) (lf 918820092602056732) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308434414017740820) (lf 954875277900152908) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 1130534362313244752) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914386186381) (lf 1035927979182309430) (lf 855785096081817648) (lf 103914386186381)) (node (lf 21475369008) (lf 112161729380396) (lf 21475369008) (lf 21475369008)) (node (lf 14832853205) (lf 1130493675550572552) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 7453277314084833198088) (lf 3178765) (lf 3178765))) (node (node (lf 126456052433063) (lf 14630469643) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259970569) (lf 1053965465221333044) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 138004279394324) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 882806691430170636) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1638537) (lf 3441009) (lf 7969759134248457289750) (lf 1638537)) (node (lf 16040468655) (lf 13690830872) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 128655343566906) (lf 7449747535) (lf 7449747535)) (node (lf 7449976913) (lf 101166881923120) (lf 7449976913) (lf 7449976913))) (node (node (lf 83417800140907063963435012) (lf 1053928084040663068) (lf 1044936279626416164) (lf 83417800140907063963435012)) (node (lf 16644571321) (lf 126454307012636) (lf 16644571321) (lf 16644571321)) (node (lf 1826967) (lf 126457528238156) (lf 1826967) (lf 1826967)) (node (lf 9445854497302812360920) (lf 693629111150739464) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12819095707) (lf 1053944574500093963) (lf 8781560002974881234992) (lf 12819095707)) (node (lf 17248559281) (lf 9150620983040286703660) (lf 17248559281) (lf 17248559281)) (node (lf 1576312102422429726) (lf 1130522262853320712) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3162391) (lf 7969876220142187741192) (lf 3162391) (lf 3162391))) (node (node (lf 90067113590792198824411146) (lf 1117021358502264843) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013061) (lf 837769592960401462) (lf 119311039013061) (lf 119311039013061)) (node (lf 860263) (lf 1130493676758532122) (lf 860263) (lf 860263)) (node (lf 3547567) (lf 1071939182068416532) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 972868784883023892) (lf 286739)) (node (lf 26941055131685) (lf 900814488306286616) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 116560447045686) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 1103478676735262756) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 3473789) (lf 7453232287984164061210) (lf 95118293049477)) (node (lf 12886352044) (lf 16643981336) (lf 12886352044) (lf 12886352044)) (node (lf 53331750363153) (lf 12885721152) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 134704671424600) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 1053936880133685292) (lf 1044936279760633894) (lf 50031738724379)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 15101272265) (lf 128657491050586) (lf 15101272265) (lf 15101272265)) (node (lf 2105533) (lf 828747002958528520) (lf 2105533) (lf 2105533))) (node (node (lf 15235063971) (lf 954875280517398604) (lf 7453367415764194721854) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 981890277923356724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272273) (lf 1130507969470382092) (lf 15101272273) (lf 15101272273)) (node (lf 3211559) (lf 792710503452540940) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3244383) (lf 114361557975060) (lf 872488965)) (node (lf 130303739125901) (lf 128649974415384) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531386436) (lf 7379562422871689527354) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 1130500274633703462) (lf 1941613) (lf 1941613))) (node (node (lf 1302667) (lf 116553869885451) (lf 7674755346455666966554) (lf 1302667)) (node (lf 1387172460461588500) (lf 100066027552796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698586323) (lf 119860189937736) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 936856482887630916) (lf 1859795) (lf 1859795))) (node (node (lf 8043618171440365453450) (lf 425995) (lf 909828291207708714) (lf 8043618171440365453450)) (node (lf 105015911309487) (lf 105564659515436) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610379350171) (lf 136355146301546) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 7231871349203642138632) (lf 3227907) (lf 3227907))) (node (node (lf 94569074278532) (lf 1117009263874179083) (lf 8560262142076933308496) (lf 94569074278532)) (node (lf 1695945) (lf 981901273039798324) (lf 1695945) (lf 1695945)) (node (lf 59930162274341) (lf 138000520839188) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506477) (lf 7453178237092054122508) (lf 3506477) (lf 3506477)))) (node (node (node (lf 73735) (lf 3457383) (lf 6272586621870053474326) (lf 73735)) (node (lf 3288719399) (lf 1053947873035026456) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323533) (lf 8634031091878768312378) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960551) (lf 1130507971483648042) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 900805692213133323) (lf 8560054952304818077732) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 8265096193911231774748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109380) (lf 8486484170782192386124) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023655) (lf 1130534363252768862) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 864793387331960843) (lf 972878686393663536) (lf 1302559)) (node (lf 106115691389105) (lf 9150539918246993887276) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 1130496974085505032) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 8781442887394336833544) (lf 3326221) (lf 3326221))) (node (node (lf 7046750245) (lf 1053965465221333003) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745161) (lf 128649974808628) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911075) (lf 1130494776001740822) (lf 16040911075) (lf 16040911075)) (node (lf 3522875) (lf 7453340366678639755276) (lf 3522875) (lf 3522875)))) (node (node (node (lf 352267) (lf 3359091) (lf 909828289865531414) (lf 352267)) (node (lf 12819226791) (lf 1117009263874179096) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 9150485886046581620800) (lf 14027448523) (lf 14027448523)) (node (lf 7449747505) (lf 1103492971191943216) (lf 7449747505) (lf 7449747505))) (node (node (lf 84022336846697872777953286) (lf 819749699509993516) (lf 7674755351953225105444) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 837764092583641132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287332425) (lf 119860995244116) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 101164196724744) (lf 2056315) (lf 2056315))) (node (node (lf 14966841503) (lf 12482723851) (lf 8781623053369664536624) (lf 14966841503)) (node (lf 1614019) (lf 136350985551916) (lf 1614019) (lf 1614019)) (node (lf 15101321423) (lf 1103512759717183496) (lf 15101321423) (lf 15101321423)) (node (lf 3293463) (lf 7674755336560062316552) (lf 3293463) (lf 3293463))) (node (node (lf 96218878664867) (lf 16644137080) (lf 96218878664867) (lf 96218878664867)) (node (lf 119310502109321) (lf 105565330604086) (lf 119310502109321) (lf 119310502109321)) (node (lf 860261) (lf 1130496975293464602) (lf 860261) (lf 860261)) (node (lf 3260741) (lf 909811792090447892) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 792726996127137812) (lf 1138821)) (node (lf 59926403964941) (lf 1008900880973791256) (lf 59926403964941) (lf 59926403964941)) (node (lf 129207314800843) (lf 1008906378800791606) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407546245347) (lf 138001058660388) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 774704907278172292) (lf 100064886702087) (lf 7453277323980437848090) (lf 774704907278172292)) (node (lf 3959873587) (lf 7822194192156302082076) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 128655746220096) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023669) (lf 127555697860712) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957988797898440714) (lf 100064886702132) (lf 7674728331454972461094) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 7527109346167288709164) (lf 1564735) (lf 1564735)) (node (lf 136903762026697) (lf 1117015860944076896) (lf 136903762026697) (lf 136903762026697)) (node (lf 1941725) (lf 8559982879317617229832) (lf 1941725) (lf 1941725))) (node (node (lf 12013887651) (lf 112159514984524) (lf 8560199081786545356862) (lf 12013887651)) (node (lf 117111747289283) (lf 12885426228) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 1130517865075179532) (lf 1859683) (lf 1859683)) (node (lf 3408169) (lf 909804095509004300) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 909834881834975252) (lf 1409392645)) (node (lf 103915728511117) (lf 100062269456408) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531337228) (lf 105565599039546) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742765) (lf 1103492970520854566) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695903) (lf 123151744958475) (lf 8560226083593100328986) (lf 1695903)) (node (lf 34638307581975) (lf 102265050841116) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 1117002666804543560) (lf 1728707) (lf 1728707)) (node (lf 991349) (lf 1130525565817438282) (lf 991349) (lf 991349))) (node (node (lf 1279038238836817932) (lf 918834388870463542) (lf 7453367404769078444074) (lf 1279038238836817932)) (node (lf 864796144299327646) (lf 8633977040986658373676) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610245066907) (lf 1130480481410842632) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 8560036922513145774088) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952352403462) (lf 1008926169741606923) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1892547) (lf 1053958868151468084) (lf 1892547) (lf 1892547)) (node (lf 107598678076771388835266596) (lf 134703730999316) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 828753600296828940) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1677860873) (lf 3457387) (lf 8191048005539336503318) (lf 1677860873)) (node (lf 4228243499) (lf 1008916274136809496) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 9150566947541339553850) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411994831) (lf 1130517867088445482) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013756563) (lf 954848888546885643) (lf 7453277329477995986980) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 116558702215196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564352151) (lf 9150593979034708475980) (lf 14564352151) (lf 14564352151)) (node (lf 13872496543863466164312) (lf 6124949611188743929864) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228112407) (lf 954865381221548043) (lf 7453340386469849055280) (lf 4228112407)) (node (lf 141300197744817) (lf 119858310889516) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832738461) (lf 138001058430984) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 972878683709308936) (lf 3260687) (lf 3260687))) (node (node (lf 3288637449) (lf 126453166162020) (lf 3288637449) (lf 3288637449)) (node (lf 15638012101) (lf 1117019159478976564) (lf 15638012101) (lf 15638012101)) (node (lf 16577781927) (lf 101165137092630) (lf 16577781927) (lf 16577781927)) (node (lf 3277119) (lf 738672804676943892) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1400971) (lf 3408249) (lf 8191210135125922136086) (lf 1400971)) (node (lf 1450033) (lf 1053962166686400536) (lf 1450033) (lf 1450033)) (node (lf 1695947) (lf 9150503900445091135552) (lf 1695947) (lf 1695947)) (node (lf 7047094321) (lf 1103500667773452336) (lf 7047094321) (lf 7047094321))) (node (node (lf 10256632915856606773254) (lf 864785690750451723) (lf 828755801064947750) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 981879282806980652) (lf 105015911276715) (lf 105015911276715)) (node (lf 48933972287513) (lf 1117009263874310228) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056427) (lf 936823494652624904) (lf 2056427) (lf 2056427))) (node (node (lf 15101075613) (lf 1053947873035026443) (lf 936856486981271620) (lf 15101075613)) (node (lf 1663171) (lf 981884780365135924) (lf 1663171) (lf 1663171)) (node (lf 1008928926708908190) (lf 1130485979237498892) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 7969930263337716285448) (lf 3162395) (lf 3162395))) (node (node (lf 129204227498147) (lf 864776894657298456) (lf 129204227498147) (lf 129204227498147)) (node (lf 128107668906121) (lf 109963377180726) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032777) (lf 1130507970409906202) (lf 8121032777) (lf 8121032777)) (node (lf 3293515) (lf 792723697592205332) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 101166881308692) (lf 1204363)) (node (lf 11068532859376786292748) (lf 1116987273641295896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8634058124478226456714) (lf 1035927976699265078) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962027) (lf 1103496268921569316) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046286980775231620) (lf 94567328481304) (lf 936849887898239002) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 900805692213329948) (lf 12282388643) (lf 12282388643)) (node (lf 123159329751244) (lf 918844281857867848) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007219) (lf 1103492972131467326) (lf 2007219) (lf 2007219))) (node (node (lf 102814874558611) (lf 116553870114827) (lf 8191264187117543702566) (lf 102814874558611)) (node (lf 11732417495893935570990) (lf 9150422824656682041388) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 52232909905947) (lf 1053968763756265572) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018081) (lf 7010501413119470108680) (lf 17249018081) (lf 17249018081))) (node (node (lf 3557138469) (lf 981901273039798283) (lf 8560199085085080240196) (lf 3557138469)) (node (lf 117111747289221) (lf 1053952271081603124) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 137998775795732) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 1044912086343385100) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 999910174259494932) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 864793387331960856) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 8043699252721969889338) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 1130525563401519142) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 128652189450264) (lf 828753601907441700) (lf 3288473613)) (node (lf 101717107957927) (lf 105563585773596) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 9150639012831959007304) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 1130522267685158992) (lf 2040053) (lf 2040053))) (node (node (lf 156132597465100) (lf 981884783653765174) (lf 7969903260431649685546) (lf 156132597465100)) (node (lf 1581121) (lf 918828888695078956) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029675162) (lf 1130485978969063432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 7969759126551875895304) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 1053962166686400523) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 1053962166686400564) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214782563847118798886) (lf 134704670638100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359031) (lf 7453250294686092181516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122436) (lf 3285391) (lf 7453232285785140805654) (lf 1122436)) (node (lf 7449600047) (lf 954875276826345496) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 1116994970223149114) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1076488969238724782) (lf 1103509463463952426) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46731190542357) (lf 1008892084880637963) (lf 8560081973902582349860) (lf 46731190542357)) (node (lf 136352328261814) (lf 8634085118581622439964) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777815) (lf 1117004865827799116) (lf 1777815) (lf 1777815)) (node (lf 141303956185305) (lf 7674476113383164837896) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1302679) (lf 1008908580441292858) (lf 7674755358550294872112) (lf 1302679)) (node (lf 12953559217) (lf 123156845821996) (lf 12953559217) (lf 12953559217)) (node (lf 12913153249393756454942) (lf 1103492968507588616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195157) (lf 7453340364479616499720) (lf 3195157) (lf 3195157))) (node (node (lf 1333122667527847972) (lf 136348770959460) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14027399305) (lf 16643981364) (lf 14027399305) (lf 14027399305)) (node (lf 66527500755045) (lf 1130517865746268182) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 855766396733407252) (lf 3408193) (lf 3408193)))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 7969903249436533407766) (lf 24740957921293)) (node (lf 4362477613) (lf 1035951066443415576) (lf 4362477613) (lf 4362477613)) (node (lf 1958095) (lf 8634031095177303195712) (lf 1958095) (lf 1958095)) (node (lf 1657384043480219696) (lf 1130531061630828592) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 13745439023113) (lf 954857684640038923) (lf 7969786164642314584102) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 1053936877918650412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769369) (lf 128657088397396) (lf 66526963769369) (lf 66526963769369)) (node (lf 208915397509228) (lf 6051207670890045292552) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 15033958558) (lf 954873081494143048) (lf 936859785516154954) (lf 15033958558)) (node (lf 15235375299) (lf 954865381221548084) (lf 15235375299) (lf 15235375299)) (node (lf 193520556769360) (lf 738667312957390860) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293467) (lf 8560262102494514708488) (lf 3293467) (lf 3293467))) (node (node (lf 129205167055019) (lf 1008892084880637976) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979639883) (lf 8486421108292781178934) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915977) (lf 1130517866014703642) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440973) (lf 936838887815544852) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 882796790993436692) (lf 155655)) (node (lf 8633913990596238000266) (lf 94561490010136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385788735498) (lf 8486457137089800208438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1130494776941264932) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 828752501724708890) (lf 81000834017446539126980612)) (node (lf 11879694508) (lf 819224) (lf 11879694508) (lf 11879694508)) (node (lf 5436448841) (lf 119859653066816) (lf 5436448841) (lf 5436448841)) (node (lf 1007715) (lf 138002266783818) (lf 1007715) (lf 1007715))) (node (node (lf 1261056275853246472) (lf 1008900883859898412) (lf 936849888703545382) (lf 1261056275853246472)) (node (lf 12953559227) (lf 7527091331768779194412) (lf 12953559227) (lf 12953559227)) (node (lf 15101272277) (lf 14630551642) (lf 15101272277) (lf 15101272277)) (node (lf 2105589) (lf 7231799291609604079624) (lf 2105589) (lf 2105589))) (node (node (lf 11208532131) (lf 1053952271081603083) (lf 1044953873154637912) (lf 11208532131)) (node (lf 55531042054213) (lf 12482723892) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321425) (lf 1103478675124649996) (lf 15101321425) (lf 15101321425)) (node (lf 3473693) (lf 738667307118788620) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597603) (lf 3539291) (lf 104465953177620) (lf 1597603)) (node (lf 103915460059301) (lf 119852807651352) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 126456051843126) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 1130534359360454692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 647185) (lf 105557411430411) (lf 8191210137324945391642) (lf 647185)) (node (lf 1387172460461703204) (lf 1116978477548339228) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107586627) (lf 116561655005256) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 1130531062570352702) (lf 2056419) (lf 2056419))) (node (node (lf 6862900449933387776138) (lf 6711312395) (lf 8781623047872106397734) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 864785693166534700) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765696389844702937114) (lf 16643981412) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3187075) (lf 8781388844198808289288) (lf 3187075) (lf 3187075))) (node (node (lf 11544076450) (lf 116557561495636) (lf 8781623064364780814404) (lf 11544076450)) (node (lf 954875284410613892) (lf 1035940071326974004) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1053968771877191842) (lf 134701583253524) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3375405) (lf 6051225687487578062860) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 999917870841004052) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 918839882200645656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 8043735281518988918842) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 1130500274902138922) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 85771235524636) (lf 8560036937906308562980) (lf 1204243)) (node (lf 105015642841239) (lf 8486421093999130017820) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308436063486509076) (lf 8486457149184428113996) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130791) (lf 1130525566756962392) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684861581) (lf 1053942377691824182) (lf 882806693846089776) (lf 12684861581)) (node (lf 106115691421881) (lf 8265096202707324796972) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832853197) (lf 1103473177297993736) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 7674638242969750470664) (lf 3195149) (lf 3195149))) (node (node (lf 1035927981531652258) (lf 14630871130) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333810761) (lf 1117015860944044084) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407277777063) (lf 138004682096660) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 909828289194442764) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3457393) (lf 828759098526138390) (lf 1138699)) (node (lf 11745452199) (lf 116554944118808) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 136351925076026) (lf 6375989323) (lf 6375989323)) (node (lf 7449976881) (lf 138001058758704) (lf 7449976881) (lf 7449976881))) (node (node (lf 83418980732527781374738436) (lf 1116978477548142603) (lf 7453340379872779288612) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 128653330300956) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 9150639015030982262860) (lf 2023575) (lf 2023575)) (node (lf 9445854497302812360888) (lf 738665108095533064) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14966579355) (lf 1053944576715079738) (lf 7969930285327948841008) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 126455380754476) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321435) (lf 1130525561388253192) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 8191237149027105013768) (lf 3211543) (lf 3211543))) (node (node (lf 90068884478223274941366282) (lf 1117021359777448042) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 8633913996089433210934) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032807) (lf 1130494776270176282) (lf 8121032807) (lf 8121032807)) (node (lf 3178821) (lf 747682203089190932) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 999890383049900052) (lf 548883)) (node (lf 26941055131661) (lf 918828887084204056) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 8486484158687564480566) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261609034) (lf 792723702625468452) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112710479093893) (lf 3506557) (lf 828755800259641370) (lf 112710479093893)) (node (lf 1466419) (lf 774704901304713244) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 9150620994035402981440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 118759604838488) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 1116987273641295883) (lf 1071957877524906022) (lf 50031738740763)) (node (lf 12953559197) (lf 819749696892747820) (lf 12953559197) (lf 12953559197)) (node (lf 16711950553) (lf 136354072559706) (lf 16711950553) (lf 16711950553)) (node (lf 2007277) (lf 7231817306008113594376) (lf 2007277) (lf 2007277))) (node (node (lf 11476983971) (lf 981896874993221643) (lf 7674755366246876266558) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 105559827677236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 17248821465) (lf 882782501033508876) (lf 17248821465) (lf 17248821465)) (node (lf 3227943) (lf 101164465160204) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 127555697704980) (lf 1409359877)) (node (lf 103915728511141) (lf 136347495333912) (lf 103915728511141) (lf 103915728511141)) (node (lf 12248998395249496195084) (lf 7822284280641524072506) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 893035) (lf 134702523793446) (lf 893035) (lf 893035))) (node (node (lf 1433739) (lf 116557561364504) (lf 7969903251635556663322) (lf 1433739)) (node (lf 1499191) (lf 7822257242551085383708) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1008916274405441608) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1130534361507938372) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 837769590141796359) (lf 972878685991010346) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 7527172396562072010796) (lf 105015911309471) (lf 105015911309471)) (node (lf 121510733439131) (lf 138002266234954) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 7453232278088559411208) (lf 3252619) (lf 3252619))) (node (node (lf 11544076420) (lf 14227767303) (lf 8781623070961850581072) (lf 11544076420)) (node (lf 15503843529) (lf 1008922871206674484) (lf 15503843529) (lf 15503843529)) (node (lf 107598678076773038304280644) (lf 16443179028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522861) (lf 7453223273088327909388) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3359083) (lf 828747003898052630) (lf 188423)) (node (lf 4228259887) (lf 12885426200) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 9150539925943575281722) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 1130511270018580522) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403111059) (lf 900805696709787676) (lf 828759099465662500) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 954848889621086236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 119860458373196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 1103512766159634536) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595991) (lf 900822184887795723) (lf 999900284157935664) (lf 2080595991)) (node (lf 12953575609) (lf 116559775957036) (lf 12953575609) (lf 12953575609)) (node (lf 15101304989) (lf 1103478674856214536) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 882806691161735176) (lf 3162383) (lf 3162383))) (node (node (lf 3288653833) (lf 1053965467436007520) (lf 3288653833) (lf 3288653833)) (node (lf 99135754527527676485861384) (lf 136347495727156) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15504007335) (lf 1130496975025029142) (lf 15504007335) (lf 15504007335)) (node (lf 3162431) (lf 7674755338759085572108) (lf 3162431) (lf 3162431)))) (node (node (node (lf 614411) (lf 3506547) (lf 936849887629803542) (lf 614411)) (node (lf 16040452263) (lf 14227767320) (lf 16040452263) (lf 16040452263)) (node (lf 1712335) (lf 109964048269376) (lf 1712335) (lf 1712335)) (node (lf 7315726417) (lf 1130514568956166192) (lf 7315726417) (lf 7315726417))) (node (node (lf 10256524826167014998022) (lf 837764092583575559) (lf 7969930278730879074340) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 864785690750517292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526963769429) (lf 1008922871475208276) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007723) (lf 855758700151996424) (lf 1007723) (lf 1007723))) (node (node (lf 12953313437) (lf 12483387450) (lf 909831590682116158) (lf 12953313437)) (node (lf 13624713411) (lf 837769590141796404) (lf 13624713411) (lf 13624713411)) (node (lf 15101321375) (lf 1130534357481406472) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 7969903241739952013320) (lf 3326231) (lf 3326231))) (node (node (lf 102816082665643) (lf 774704900767711256) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595131529) (lf 8043681236124437119030) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738633) (lf 1130500273828397082) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342661) (lf 972862187813158932) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 101166478606356) (lf 1204357)) (node (lf 26941055082509) (lf 94564711235608) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 8486511180285328752694) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900334251) (lf 1130507971080994852) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 918820095354028164) (lf 85763786211339) (lf 7674638252865355120666) (lf 918820095354028164)) (node (lf 3959840803) (lf 774704904525938716) (lf 3959840803) (lf 3959840803)) (node (lf 123709085556937) (lf 136352327729216) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056437) (lf 138004280049768) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897410068490) (lf 102263909990452) (lf 7969876236634862157862) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 8043618180232095678508) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930377) (lf 15033204832) (lf 136904298930377) (lf 136904298930377)) (node (lf 1941693) (lf 6125057697579801018376) (lf 1941693) (lf 1941693))) (node (node (lf 15235113123) (lf 1053954470104891403) (lf 8781560010671462629438) (lf 15235113123)) (node (lf 117111747322053) (lf 918844280247222324) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 1130525561656688652) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 936825693675880460) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 936856480001851412) (lf 2483134469)) (node (lf 130304007577741) (lf 1035927976698888216) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 8043681238323460374586) (lf 114912724082885) (lf 114912724082885)) (node (lf 893029) (lf 1130514568285077542) (lf 893029) (lf 893029))) (node (node (lf 1695919) (lf 123154631229464) (lf 8781587012478017601562) (lf 1695919)) (node (lf 65425170161703) (lf 7379562406379015110684) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728659) (lf 13422592072) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 1103509465611436106) (lf 958565) (lf 958565))) (node (node (lf 156132597514260) (lf 954863182198259723) (lf 7674728333653995716650) (lf 156132597514260)) (node (lf 864796144299262110) (lf 109962706092076) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610245001371) (lf 74775045242888) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 6494019600652427411464) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360931) (lf 1008926172627337306) (lf 100617059360931) (lf 100617059360931)) (node (lf 1892559) (lf 1117009263874179124) (lf 1892559) (lf 1892559)) (node (lf 107598678076773038304034852) (lf 138002265882644) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473717) (lf 7453232280287582666764) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40133852274697) (lf 3506539) (lf 6272631657866327261206) (lf 40133852274697)) (node (lf 7449468971) (lf 109957874253848) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 119859250413626) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411994799) (lf 1103500667370799146) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161240211) (lf 954848892238331932) (lf 7674638258362913259556) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 9150566931048665137180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 123158993305676) (lf 1827033) (lf 1827033)) (node (lf 1693419988264583272) (lf 6493884492663606050824) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375596055) (lf 954865384912748602) (lf 7453367408067613327408) (lf 6375596055)) (node (lf 17248559295) (lf 1008900881242652716) (lf 17248559295) (lf 17248559295)) (node (lf 1826911) (lf 1103486371437723656) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1044936277747367944) (lf 3293455) (lf 3293455))) (node (node (lf 7046832165) (lf 128649974808587) (lf 7046832165) (lf 7046832165)) (node (lf 13490495625) (lf 15435874356) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266394278) (lf 138001058545686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309887) (lf 747680004065902612) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1663115) (lf 3424633) (lf 7453367393773962166294) (lf 1663115)) (node (lf 4362477613) (lf 1117012562409111576) (lf 4362477613) (lf 4362477613)) (node (lf 14966972619) (lf 112163071557696) (lf 14966972619) (lf 14966972619)) (node (lf 1657385143260479568) (lf 1130522265537675312) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12282159251) (lf 900814492802809900) (lf 7453250308979743342630) (lf 12282159251)) (node (lf 105015911276699) (lf 1008900880973856812) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 14227898452) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056411) (lf 972852292208459784) (lf 2056411) (lf 2056411))) (node (node (lf 12886196380) (lf 12885426187) (lf 972885284000301124) (lf 12886196380)) (node (lf 1728707) (lf 1008906378532012084) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 693631316683603980) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 8191291192222633558024) (lf 3195163) (lf 3195163))) (node (node (lf 129205167038635) (lf 900805692213133336) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 7822338321638029361206) (lf 1663051) (lf 1663051)) (node (lf 991337) (lf 1130511268944838682) (lf 991337) (lf 991337)) (node (lf 3342667) (lf 101166075904020) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 909823886718533652) (lf 1335435)) (node (lf 11068532857727317475340) (lf 11543085080) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8634058123378647646346) (lf 1053942375477182518) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411765419) (lf 1130517866685792292) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139275) (lf 9328558104) (lf 972878684917268506) (lf 139275)) (node (lf 12282388627) (lf 954848888547082268) (lf 12282388627) (lf 12282388627)) (node (lf 123159329751240) (lf 9150503904843137646664) (lf 123159329751240) (lf 123159329751240)) (node (lf 2056439) (lf 1130514569895690302) (lf 2056439) (lf 2056439))) (node (node (lf 120407060603027) (lf 116557561364532) (lf 8560199068592405823526) (lf 120407060603027)) (node (lf 11732417495893935505438) (lf 102266124582956) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909840411) (lf 1117019159478976612) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 7453223270889304653832) (lf 17249018049) (lf 17249018049))) (node (node (lf 6778363941) (lf 981901276328181844) (lf 7969930296323065118788) (lf 6778363941)) (node (lf 954875284611965122) (lf 1117002666804314164) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15504007363) (lf 137999044263956) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 1071933684510261260) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 1071967769371164692) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 954865381221548056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 918836585276473402) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 1103509463195516966) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 196615) (lf 7010510435711887654948) (lf 5435957261)) (node (lf 101717107957911) (lf 7822320292945868685340) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 128656283091016) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 1130525566220091472) (lf 2007253) (lf 2007253))) (node (node (lf 10537361549) (lf 1008906378532012043) (lf 8191264189316566958122) (lf 10537361549)) (node (lf 175926223028272) (lf 8486421102795223040044) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956933029609626) (lf 1103466580228128776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 828759097586614280) (lf 3227913) (lf 3227913))) (node (node (lf 100067236438178) (lf 1053962168901124186) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729796874309) (lf 1117012562409111604) (lf 57729796874309) (lf 57729796874309)) (node (lf 13208400238713586335782) (lf 118755510910996) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3408183) (lf 8560054939110678544396) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13422895236) (lf 3309935) (lf 7969741119849947774998) (lf 13422895236)) (node (lf 11879702699) (lf 1008918473160097816) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 12483067962) (lf 1695823) (lf 1695823)) (node (lf 131407344681134) (lf 1130531061228175402) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 29138736029701) (lf 1008892087766876188) (lf 909828290805055524) (lf 29138736029701)) (node (lf 136352328261814) (lf 9150593952646429409308) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827027) (lf 13691027532) (lf 1827027) (lf 1827027)) (node (lf 141303956185273) (lf 7969624018563054534664) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1564831) (lf 102261292744715) (lf 7969903263730184568880) (lf 1564831)) (node (lf 12953526449) (lf 1053936877919043628) (lf 12953526449) (lf 12953526449)) (node (lf 1576312652513886238) (lf 1130514566271811592) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3227925) (lf 8781505937789120135176) (lf 3227925) (lf 3227925))) (node (node (lf 1333122667527831560) (lf 819211) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15638143177) (lf 7084387493895012302902) (lf 15638143177) (lf 15638143177)) (node (lf 7047274597) (lf 1130522263792844822) (lf 7047274597) (lf 7047274597)) (node (lf 3440961) (lf 909809593067159572) (lf 3440961) (lf 3440961)))) (node (node (node (lf 24740957888517) (lf 3539321) (lf 8191264178321450680342) (lf 24740957888517)) (node (lf 4362477585) (lf 15033171992) (lf 4362477585) (lf 4362477585)) (node (lf 16040845519) (lf 9150539929242110165056) (lf 16040845519) (lf 16040845519)) (node (lf 1007735) (lf 1103512762401538096) (lf 1007735) (lf 1007735))) (node (node (lf 48929945346069) (lf 954857688331354156) (lf 8560081975002093977638) (lf 48929945346069)) (node (lf 9224227824150620029082) (lf 1116987273641361452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426767385) (lf 136353669906516) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105595) (lf 6124994647185017716744) (lf 2105595) (lf 2105595))) (node (node (lf 15033958556) (lf 981894675969933323) (lf 972888582535184458) (lf 15033958556)) (node (lf 1613893) (lf 981886979388424244) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 1130493675819008012) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326235) (lf 8781623031379431981064) (lf 3326235) (lf 3326235))) (node (node (lf 129205167022243) (lf 85768618082328) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979607107) (lf 8633995060882726027318) (lf 58829979607107) (lf 58829979607107)) (node (lf 16644907238) (lf 1130522264061280282) (lf 16644907238) (lf 16644907238)) (node (lf 3457357) (lf 972867685371379732) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p37108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57c1a7817700ba4bac00b92708e7f21c439f53078dee1bd49238d5ea5cf4a1416492e726224a2c37b8dcd260e055c71e91e9263719b471c52e78df21bd4033806b00da379c714816525cd4c1e1648dcd260e4a2c98a82510df20d3c1999319855e4b5a98bc04f01dd4c5637b86f508d24c4e9238e36a5af013c96b5311818202f46a4928d1b014c1e06380cd260d4c3e06280aaa61b0a9c93082eca617224c3e153098b1a05f2983d2991bcd4c1637b86f5248d4b2603792c925ad4c0e94780c5018202f472a8d4d1b0a057c1a7803f00be01c404c849702f935fe1068d7ea6031bd461452ff8df21aac34f815f25460b4c19d52fd91061d1a8eac6930dfa475443652fb89ca3afa97cc4e51b2d4bde0228094a5eb1e34979c8830f394bc6055808525df1d3c4408744a5db01c401f8094a5d71c14381803f0295488e2369222a5d31d4c055522380e21bdc37a9222a5cf49c413492e380460822970c6f9055e0ccc1a78e66a5b71bdc37a84692573491c737527f80e649fa164d2b925624a3c96d82c91c954b0606380cd253237b26c5d2471bf50b26970928b25724b6c958826d0df2057c19d82af05924b046c5520980824822960cdd72582053c066804f017a083c12b806d25c602e422f92d6a5cb19b474552e38dea01dc486860d1d0d4b066f99271002e008c02e81a525814b8696d8e66a5bf01dc96ec46d01714b6e13692a2a5b321c43b452c38ed221c43a952b9a5724b0a96bc0ab0ea64b56397876901e94b4e3368d62a5a319b46ee52cf80d601b46f652cd818a03046b152c382be4b0a965cdef029e3742964cded029e373a963c8810ec94b0e13686f906760b04961803f25814a8602792a0a4fb02ac93e873aa58b21743bd52c384da1be419d82c100ba4b0670a8e6703aa3552949c6f9069a0b04199528ba5164a9c740528ba5164a4c382870104ea08fc13492a31d314a2e0af928aa577053c07652b784da0b4a945d2b7252608c474092bb1ade1be4945833704da4afe0e78e42a57b04fc95252bba56e011402e52b9808a061c0d547278e4e1d9407752b7a5264ad695392b0a567220c3bb52b18e0a1c0437c86f50486091c03a8269255f062410452ad81564aae3bb92a991061d42953c15f0df2098c1a98336a54b1be437b812b80e604aa951c6f902be0d3c19b52a1819a4a7e055929d8ea61cbc94dc76901dd4a660b29270a52f1dac42e8790a52b220c3ae5293a52a3a641a68e8102be1be40d38e270392390c94982c106754a560af86f9066e4a4e13682631c863a040e481a71c4d4a461ee805ea51f1be437a928780ea4a1a911c43d08391e4e03b92228e671ccc3c9528d807e0172428c88910a14a2e1a78e98a5130b0c07d527f8df21bdc93f528784d208120d7d1e91d99069e0d38019035d4a1637c82c325070d3c199528180e649fe067812ea4fb22043a7527b8dee1bd42339279a48e3aea93bc1870381219e33c87358e6a219a93ac26323f149ce02191e4910b221437e52718df21bdc937c073025d0cd61dc847b09d10cce19a80b3066549b635f83970aa21322930d2610f8549ae35f850b0dd11cde0c881930d651b6626188150db21cdc43e5269821a04da933c8750f6722243d9526584ea0cfa931c6cb0d7a1c7c16c86e88fb701140d447398e721f6c1a047bd91261ef2930c8930f61489e15487b58dfa489c3da525f8d6a1b6292ec785102321e4408481d903a224c3c047738e6e1dca92dc80d24b3224c40e52578f0a495643c87b4a4a7008c01285a6a4a30c3c38d47e784ce080a392c4a509520e2c00987e711021c92927c6430a8e1044229524d90ee21e441b524b85fe490403a818904d2080a924c4e509be03628fac37523e9491e03b847506ea1082922c5c10d65490e9218ce38bb617a4671524399ba178466c43038df20c2418152418df20c0a91fc6c90dd51f3e44087cea47b0c3438d523b816a05e291cc6cd077148de42e876aa46b11d4919c3b9246317042e486b2a45f02c4014522d8c6e48ae35b85b724531bf4421922790f2222a0c5c18b031a1aca912c6cd08ea0ee2911c4770841488636486e4a43f0fc402f521d82ba05da90dc47f017148662a68458a42f1a8435684e8a42b1b1c375521382ba05e2908c3ed00bd483e28d91e923e120a64408828a41b153422e520b96560c24619520987e60182903c587240b11c424f520385164806059817aa3ff1bd437c8c64a3fb0fbc03051fb86ba0a228fcc35f051547de1328660a3eb01dc23a8418a3e71a7c27445858b22162c38d457f8b0a15fc38d51f19abe147c6b3458182c205dc0bc87210b021c6a8f7c4e90d9a47b28f1c07706de478a8f6c46f07a247ae1b683b8a3d305842c384710ae9479e23783dd077147961f4805ea3c710dc2368418a3c31bf419f888711121f728efc6c309fa1b628eec6470d521a6c8edc55506221c6a8ecc6a90d360c3c8ebc5550e3547564498884a3a71ad436b85b123a321d4420c8891081473e10d91cd8dfa1eac434888ca3971aa434d86472393153438d51c78d621a8c0b1816505a1471637883fb0a51125624a80b8a387035c09451c18d6a1b0c36c44b1895e12c401451bf8c7609f433e51bd8de60a5418b82eaa377063c13381c6a37318e421651b784fa18ec10d51b58366077236ac6b50da93356243848b19a9) (ReplayFast.packedGroup 6 0x4b643bc53a1a68230c23abc75703ca4abe41887a28fa71bd437c8e111c8e01d49574321830a0c8437a87d30fae21c4418878f0eae06d405585b908d649ec1328662a73f4e7c702538583124e129cfc2e91cc14e560a8806b27291fae43887eaa73b06ac9cdc18904854e6603886f50df20894102539784ca197a9cac31b02224e4e3eb88310ef94e4697780aaa71f0114114938d831206929c5c75101554aae17480ab255604429c4ce4705d239a29c3c07517694e1637a86f900ea088c1035383809a02ec041805b27031cfc3a4537b819a03b29bcc2e903c94dde1318336a6cf49fc355869f254e37fc16b52b580da07926d1c7c30a2a368c93f80730e0a1aac34f870102b64af495a937905a1368e28a927f26ee4dec6e58da301fa4d9a9bdc5150f864dec0d2927f0d561a7c011818725320b5a9bfc103020236729bec27706894dee03986f70df2005c0ad812ea6f30b5c5da824306be37fa9bbc51500e61bd40cd815b24e24af4011937517b606745b553758e0a1c0437a86f9048e09149b9c25f04112ed637a86f917691f1644487c49b3f21743d045158a2a367a9b8c35f059d4dbe37182e4a6db079c041936b8f4620c43a5535b9bca380e11882849bff09841454ad180e208c497b4a6b90ee1f7a28acad114d637cc1728dff0a2a35026ffca6b0f860b949b380fd020637246ff82c50dc6379c0e98e028a2b1c0c34b86f50d522f6450084cb099e1454031c04300c52f66975805c95a31bd45ed4a6b8f861bd46f982d915a235049b58a2d17b229ac6f2935b1c060d7c6f781c926da379a9b5cad11a8237cc3e1936b14d637941af8def0392075c6f38e0326db0b146e480ff1bfe0fd40324a6b95a229ac6a0536b95a235049b58a6b1bc94dae37a81a115052ed60c78267041129ae535805c95a31f0c6f986f5151603f46e482c506be2a966f381cf1bdd29ae38287030d2e1bd43548049008a133c0a58a01145a2ed406e8aa49403280406d80e115a1280653580e314014da613081bea6971b5c9a2c6fd10ea222444353438f6e1e5e43487968f874c043e19341268a1c14380934b1b3e49fc0ad9271257a36740118d73056a36c46d2835f037e099c6d693431b514d2e3e19341268a4da493f815b24e24af4011801700ba4d9c9b5835f1aaa03f49a5536b8e0a1c049b58d3d1ba2073c0ea8dcd1b9606fc133824303514dae382870101fa0ad469a8d511a9206fc1338d4d2687090c1079342a6d31c0c34b86f50d5237cc9b58cfd26d2132a9b5d3670dea03845ed53698a160b829b3c6f515154d8e0ae80faa6bf197c6f1535381c2290a36cc6b5094a13dc36c4e67a49a15ea3e1c7c31cce37d474182db06be1bd437c8b830e0a1c04734935f02b64af470b8247033a2c6a733c6f906664d4c0b2833b04da098c9b393631c62399c0e48e14a6cf1be494153658df20d3419947c38f864c029b1cdf302be4a9c94c92bd0046005c95881a4a6c3008c00b81aaa6bf01cc38286f70e021bd437c827502b604bc95e8023002e069402e82431ab208240e782671c654b9e9738e2c903f222440f535d87b6126a9adc6f50be22f323e1c2950dea2f6c35d86ed05da1f0c44987b10dea2f6c15381a11a494d6636186d70576074419f5357a5b21e7a9aac281067d1ce639c87c2a6a70d3c6f95351820203fc69c487790f221da9a7c75701554d366fa927f1bb14d2e6eb9349a4fe37ca407c889101d4d1e35d829305514d0619e934123fd4d1637a86f9268230c29a1c6f516d54d0637a9301062e325299fc293054d4cf674f84691d514ce603986f50df24ce299dc16506754ce61038205004602cc938533582b64af2972c5dd23a549fe0b1927e8ebb1d74441873c9d2f37b43068dfa821f09d499a82c92516043c71881c9039e074470a8d551d2e48249725335821e4cd471881c9039e38546aa9337808201728f8d1f11a814cd613886f50ba6196a999c6f508fe197a998c47301714cbe23f8574a65b119c989530d83aa381a087c10f04ea4c34973532b84e24ca637a865ea50b1aec942528982d24a22993c0b50cbd4c9622f865e821f043c986c2712545043e395814d021e4c349389311802e0172986c14d00ba4bac981c34f02ed4a16149930c821f1cac0a686f70dea1be49428b511636073c98e810f1a8249c4954c023002e06a2942c72b25164a3c94292a3015e02dc95481cf1a994aa630681cf029a1bdc37a8d3d1abe053c2108d41004a49c2395c2750e55382e05592a90f391e6e440879a9aff382c6bf8d84a5931bdc37a920fa48e394a395d2e725164c4494282510df21bdc37a815f25460d3c05780b704d20ccc0bb82af26061cac9588093257a107499292c901824b346a68d41241e183413f8c82a5934b3c9645325a59e37ec6ed8d5f019a030496b53038dee1194234846b260a4b0675891e91d691cae37b86f5248e1cac0e78d5e8e5f21c43c7472b8df20d3c19982af254609a40af928500a20944037872b257a1cbc30692c12593073c69e8d41019a4b5a960c6f70dea03049668d41241e09e45a8472f9b9e4b0498192c88e5701bc0288251263e02ac3a887530e561cbc3ce8769264a373c9609322a64b01bc12881850c1a073c0f3820f1a694c8e6e78da91a9a4c8607e80eca63f030405e8d34a63b07240e78d449c17085c1078e0aa623)) (q (ReplayFast.packedGroup 6 0xcf40be85770ac50ac69e7851f1d764ee472982e9056e092493d815300d6013415880ab0df2015452242b18a3e38dc37a86f905d2319430586091a5e14740a986ed0eaa21743ea82b106454ee615b851f04be39bc0578bb527c50ade9e7851f1d76147493d815300d6015c02693e91ca6095c15b93f51d3e4ee405587510eaa220c42e879d0faa4fdc9f853b981824ee29fad3f51ca50ade23782b6a7d3147c41642b7a79e147c93d815300d6013475880c327d20924055875510ba1f549fc8e53056e4fce74f826d04c64f9a15bc51f1d623aec15b826127e50ade28f82b71d754fe67588ebb04be4fca9f4c51f1d62030c9e78ebb0a3a49ec0a9806b00ae01349f4882d1ca6095c05587510eaa220c42e879d0faa4fc49fa8e9f27ef4a9c16453f58df20ba44b780b8a7e719b473753f180ae1be471b93f11d3e4fcc19b53f19c6e061412b8d2f02a601ac37682e903ca07ac19186350c160ac2416c6f50df201d441653e98a3e3ac406193cf1d7649ec0a9806b00ae013437c93e91ca6095c055875510ba1f549f893d706760cdc9f98e3705823a1a9f9c1cf1d0e0d3473753f18a3e3aec12b8eb102a60ba418f833d0cda0a2c73742b782a6095c15b53e98162147c37a86f9105b2ed41048e37031220b29e7d3e9279e09941378e7927df073c71e53ed869a3a42711c6f50df22ed471153e9a79e147c37b86f5248e4fa29f5c0c1017636229f4c26f04ca4f9e73793e3839e38da9e7c6f5278b11f432f53b9a54e39ba94dc0750171488e106810e9c47082471e81890396388a8f9c2710cbd20b60e58e1a85671bd4075c26b0cbd015e37a80b3016a056c15980bb0186015c6bc8dfd2446197c9e74057a3e61bdc37c8c5702c2057434f86a909d2057c05a82b30186015c17493c51d41015e07582b301864e1c0b08e5b02ba373c0668e5523e6029c0a6804d0dee1a7c35484e90aca0f644168cad10e2015c94d51f382c2057434f86a909d202d415980c3260a47cc9e28eb0a3e705840ae86a90a3e47cc15980c302c23afc05a93c4a6bf163424f51ff84621f6a159c0eb016a02cc37b86f50566491c9af93ce8567056c0759387259e053405a80b3009a0acc0ae815f02c24f649dc80ab0ea21d54441885d0eee1e743f9882f26be1bd437b924727c647fc15c80cd022e0ba49f2c3211d3d47fe6f191ff1d514f8e964894b1cb547fe06682e9022d0ae66ec8ddb05724f223acc75901550ace0ad80eb270e4b3c0a680b50166013437b86f502ba057c0b093d727b24f549dc80ab0eaa21743ea93bf248e4f749ef82e90dda4f8475a8d2f0a3a47fc1598322a7c30ba437a86f90c1a31929efcde10a3e376a9eececd0a3e49e29edcde308d2376a9ecd3d904aa095c9af8ea8a7b34e1c726935f27614f4e9d893d2a77302d405986f70dea4ca493d93b9182149e637b86f524f14f5e37b86f51d4a491c28f8e9ea7ab4b2428f8e5aa7a7393412b8ea88567182430582b2a7a303f407753cf81d64e1c0ad93cd9b464f2e74b8e04a793183420353b184aa4ec29dbc2af037d4a4e9498e90a74f1cfc404535f8dea4eda15cc25505d2003c008811707fe07aa159c2b9056647529adc74f0155392e9dd824f1c99381e2e28e7c9be7491c74f4dcb9b96096c12e8e329b97390c12c8ea89823491c75a494b8a3e159215bc6f70dda1bd437c82e918ae0c8c632851f0a3a182c3048e371a5e0ac615b82b123a915663068c5281d7057407580b3015a1bd437c8dcd0ab2373c10481890396372a499c3df09d1156607580b501661bd49af80eb02c237840ad8dc90dee1bd49828ddb0a3e0c863068d0c81d730442ac894b01d61aac34f831505ae0ad412c815b029a02d402681cf0396381c3c78df31bde37941af9385274e24cc1908dec9c0f072c0e782b50166381c17487d31c2a0d7c5f64e159c964e1470a494b9822252c0e78e831cd20d7c9ad53c78166197a9d7c60d1c9915662ac833d182203ac05981cf25fe4d6e059828b1cd1252e07580b325fd156619e8c1101d61aac34f831505ae15640b080b3039e0a2c73c478f82c238022acd341056a4ebc12c833d0ab2252c2ab80eb02b6053402687030dee1a7c38086f50d5213a49238dfb08ce0fec60093c701564b5c3a9800d10e21e3c0da935b0b72116c8f68458a78f056c05a80c31bfa4f162c683d9093d15660758557275e053437b869f0dea1aa403580cd0a3e381c0868aad02e228ec60d855925ae13a40618057248e2fd41ec8eb09c0f1be45f44c1181d6056c05986f70d561a7c37a8de725fe058416b8e331c7a304470393c38dee1be49d7831718ad4c4e37b8c869823058471e80b301d64bfc719815b1bce1bdc37a86f9182238a41748c571c0f147c9894c1182c238f4059815b1bce02d405686f70dea1be41048027031210847038e370a3e321c718835f03aa38b2327c64f18214f06174831aa77f02d405993288e4f013402d87270e754ef673093851c4d4d6e0ad80b3039e072c9ad8deea41f1bdc37a806d00de483a9ddc255049639a29dcc0b501661bd42348ecd276f174c33153b5805e36929d9c04d00660f1402d532d8dee1bd499653b184ba398293dc46b24f54ebe37b8c12a75b21743ea53ab81660a2a9d4ce69056a37429d3c0bb1af24e961af823105194e8e066814f00da0ba415a811126f6) (q (ReplayFast.packedGroup 6 0x4a4a15cc15100d6013415c847b2526372c055875310e21da471d82b9000a11ec9498dcb0dee155c15891e928090ae60a8806b009a0ae49498dcb01561d5442e882f02161bdc37c8c3700ae3b1c70a8e5a9d8f0544416c10b0ac90ae6002810b0dee1be42378e3918ae0ba472a93850396387a002c82d05720014035804d08f64a4c6e594189d53220c3f942b9857220b622f846508c24a4c93c42b982a20014085806b00ae013437b86f5105a4a4c6e580ab0ea21d4c44188710eee1e743f98769280238ec92384e505620ae49cb8e1580ea385220ec077083920b623d80058902042c035804d0dee1bd40028e59105a3a947198153248e3a7c9498dcb0faa02ac3a888830eee1fcc76392e09cb31bdc37a846308c23042416c0050216015c37b86f92526372c4168c57138e0ba47148e1584be02e2416c06b02a20134055882d02161bdc02c8a78905b1bdc08586f91c2a20b461bc2e918ad20b637a86f7248e1d5442e882f0ea2220c3f98151021601ac7548561195a15e461b825f105a12242004c37a592396420083d3084a393a002c10b00d6013437b86f5016202dc22f8c371d4a054c923847d1d3e372c3ea80ab0e9e1d4444088830e8a1fcc9708005277a0c861908e4ca77b1bd437c83f9040a36341058427010d4b869e484011c9a109c1fc8d8c9d8f1bd437b92471d3e042c03587030e020da4007836b02263a6c0e981cb02623a9c70b83d500922b4422c83a29d533ad472d840107f2109c6cb4c37809a042c23e845f00d605446e580ab0eaa21744178ea9186e0f240a8845f056215946f084dd1d8d3aa60a8845f1c47159471e4c379c2a1bd437b92470eaa2174417875111061fcc08586f91c464ef417483ad186d388e0a8845f016e02c4085806b0aca388c75a93c91cb538563a888830eee0544085806b00ae003c08b811303960ba40988e1514870d7c0bb410b8216290c75480c10186504c953940c9d53042c9708ea927b209b499982c8a5c34b8437b810b1d52505e8f48e39039e39ca754d2e10216290c754533da48e4cf2a05d32b0fa94f660858a4328264b86a058a4325c2501c3ea846527b20b24734825128354f669708261254e290ca0592e1280e1f5423293d928354b860858a43282e1f54232941d254e4fc4272866d00d604249658dd1019a4b8496b541d9b96506e0858a4300d60134a0cc4e509ae376475180cd029e040494f5417a8164a4c9958a431c6650560e78e68a8271bdc8f48ea09d531bdc8f48ea8a8231bdc37a940f80ee1082a05c47b02154fc6128825b1c59290e08580570dee290c06080bb01865034a0582e9281e01c423d93f1260a47a423d83150aae1aac34f86f50df23ac497d94051c720b5c15a929317ce1834762540f8dee47a46ca540d8dee47a4739540b8dee47a46ca83f91ca9502673083f91b35290e37b86f5248e290a9f6c6f508ca4fb493c53ff8782123a9fdc07727e3098405c4a43a7e20ba408586f727fe117c52184e52812501c75d846527f550266ed83150d561a7c37c8e3705ae3af615a8be89487042c9f893ff05d211841fe85570dee1bd437c84d723d2290ca0281011d794ffe9f8825502a2042c035804d01561d4c438876927fe4f842728ddb019a135c07781011d654ffe9f8825500d6054402680ab0ea621c43b4810b08f650049ff94078dea4fb2a00c04d2802135c06680ef02023b2a9ffc10b08f64fc412a806b02a20134055875310e21da417486f51c760ac4a0093ff2807500c32c5405a5f63772a01c1cf1c0f074c70353ff84ca4ffaa00c4e51bc50ac60a8806b05614ffe23d831500ae1aac34f86f9265213949fa82d71bc60ad449853fd816e0a1a9fbc47108fe3b129f8c6f70dea491c08586f727e24fdc232846927f747a475853f7a7e209740a8810b00d60134055875310e21da49fb938727f313946e780cd09ae03bc0808e58a7ef4fc4085939727ee042c0a8825d00d60134055875310e21da49fc8e3b809a13946e680cd09ae03bc0808e3aa7f3097402680ab0ea621c43b4831509ca135c0e780f3809a4ea473b8dd1020203ca9fbc0750216015c12f93f588f602e29cbc25d00d6054471484e5272d4fc608593e90dee3aec9f8846127e747a476253f19cc201d45da8e43062a372c0a8806b09ca0ac46f153bd9cc201d45da8e4303964ef29f4c6f508fe4fa49f6c26f0cbd4fa623f92e705664f3e71481cf1c8d4ee612782591c594e6623f815100d613941598e29272f0ac46e752e788fe4a4e37a93968563033415a92d682171bdc37a9247279e0ac47668eb50216030405d8e791b2e4a9c75292e707f3097c9cc410ba79e0ac475a810b1d4a0fe471e929305910fe615883f900ae1be413193ed066d042e9e782b11d9a042c9c392e7a7c2396a085d3cf05623b34234806b02a2013412e80ab0ea2220c3ce8e3d0216396c30682e9030a07aa085c2b11c7a4f3c766846900d60544026825d0156042c1fcc1cf1cf1042e03a875111061ca43a788810e8a0ac4035804d0dea1be412f9399040a08246cb820b030200b428e808307f2042c0094ea9a54e3a82697d2e71c610ac637a86f7248e0ac23ead28b1d5114760168086856f193457242b18a3e0adc9f9851f2772394c15b8249279e49ec0a9806b00ae013417482b104c239bc06080ab0eaa21743ea882f063e) (ReplayFast.packedGroup 6 0x3f40c284d725363b2c3b2876b110221743ad879101ce06d425f85b903a63abc1dc83d51da14ae612f86f70df201cc02b812f018e49fc0028da3009a0acc71d9293259238dc6ed8db7030a0ad407e80ed0ed621743c8864d03694a4e37b86f900e6015c09780c724fe00146d1804d00de11a43068e291b52373c07e82b501da1dac42e8755015602ec95e8d849c77001415986f70df201cc02b812f018e49fc0268e611d9a4a6c036927b0ed621743aa8e3b01553a5e0028de71cbe4e140e58de49c7702ec71d4e5f800a4f32654ce5f195202dc71193871d2e49fc37b86f90162015c09780230d561a7c9b482d1016e47e274bc0051b46015c6fe8e0525be3a5a654c0051cbe4a4c15980b70162388c02b86f70dea1be46e592b924fe04bc01180c70412491c435846f19514ae62378dfca52702dc05880051b46015c37b86f50df211c49fb84771bfa3ac4097860d0046082472a4e5f816e02c4711800500ae1bdc37a86f908f60acc95c938727624a4c93f812f0046070492393872762001415980c308be368c02685cb1cbe01b4055874f11021cec95f860d0cd23ae295fc0c3009a378c6e38ed1005e03f41e5805a9cbf39843348e5ea573001423d82b31c46372c06180b70162015c37b86f50df24a4c93f812f0046031c104924710d7117c0028da3009a21ac03680ab0ea621c43b4929b0c1a38dc6ed8e591b6d4a6e0268de31b8e3964721486b88be02dc058804d00a621ac7148dcf00de0ad405592c326454a4e061845f016e02c40028da3009a1bdc37a86f91c0a491c74b8dfb270a0fe4102806f1bca35e410580ab0062109c97780869d6b05546f18ddb1cfb18346e74e59856a4c8271dd2bd1b35388e37a82652789380638186f70e0201cc03880771af211647638dfa9bc309647144d2f80e602e2654c00500ae02ec0618d95257a37f2608d3d11b7529d623992928ab3001402b86f70dea1be46fa8e4d00e61562435c00500ae1bdc37a86f91bf6394c2acd2e3025d0ace0aa81591bc249fc700410b90d603ce3f287e30689001608580050dee015453c4005800a03cc1598a7525160b242ac81cf262929d615980f308be4caa190ce6f08ce39e2159c10b0dee1be41598c3701e60c8437b86f526790c8607983210fe709bc37a932486430c8437b91e90fe64fbc697482d826205da3f9c0f31a5e073c99647d3841e2c5a190c2b301e6117c190810b0dee1aac34f86f50df23a84a0382e91c72491c7588467280a4bec15a82d717c5193e9e19312856703cc37b82b324f6193c0d7846923d21bdc37a8c10835f1bdc0d7464f81e60c8437b86f51d8a11a49238eb08ab34b6c74042b381e60acc964846727d2396a159c45f056503ce00280f30ab25004164882c8ab303cc1908005021601ac02686f70dea1f4c53a93871c9602ac3a888830eee1e743f993f10ab24e5c3ea92471d3e193c30693c9080a003c00884230226079c098820b041e026c6c64559a7e20c843e9806b009a03cc0028a75270e392c055875510ba20bc3a988710ed239340858eb50aca156253ac3210fa601ac02693db1b9602ac3aa885d105e1d4c4388769021629d471d8e2294eb073c07947d382a2504c15c40f38642001408580570dee1bd473980f31cb23a041648e2d0fa611bc93c8e470c1a074c73e83db1952016453a527984d24a6a72cc0f3062a0c840028e730c9611cca054d2f86420014739847302161bdc37c82b325c10c8608586f70d561a7c37a86f90642117c23284611cb249e49f6932b248e139474f8e3727d20b5c6ed8bb585d20ad45f147d38dee1bd495c4321a8020c84945866d0fa520b60e78d2e8fa70014a00832105924a2c416806b0212013471687d30156054c96584e51cf11f4e3a888830fe62ed4723826903961f4a5dac6f50dee491c737810b00d618349e4840506d6074c2438e6b1cfa0f54654432181e619b4a008bb5270e4f4c035804d01e64f640a880ab0ea2220c3ce877702120c825dac0f30cda500495f80f2864339849cf93bc81e70014a00810b00d601347348e81275e054412e8075176a02ac716875310e21da407983211cf103ce27284d701e50c860a8806b009a09741905401a7e24fe623e932aa7e34f6c9f2c47d280d4f6e9ed8dd982a2053c15c84e51bb14f6e23e80050dea4f6ca018e32a7b701ac02693e5049e02ac3a888830f3a1ddc9ed82e927794f6e9f2847d0dea197c13593daa7cb001437a847d280e500c71653db839e38a29ecc66d0fa94ef6085806b022e003413d81e4a75f1bdc37c92e1a712315a416cdcb27e24a2a002c10b00ae1bdc0028261105a117c97053978dee1be461b4eb5809a4fe22acc6f70dea1be472d8ecd248e0ba42ac8eb4905b20b400282610216015c37b92e1938e02e2763c427132120b6953882d08f60ae2416c005270e11f408586f70dea20b472687d5248e4f92416c005270e11f49e9806b009a02ac3aa885d105e042c37b86f90aca30dc23d8e5a864302ac3aa885d105e20b215cc15102a63a92002d2a70572042c02b86f70dea001494987d5248e3a7c32780b904be0c82327c6f70dea01d49d789be800b001415c846f1d410ae6002810b0dee1aac34f86f50572117c7639293248e139416b93db25c24c5415a864ea5c31bdc9f94ec78dee1bd4763927b1d9a11a46084ec788be)))) (q (q (ReplayFast.packedGroup 6 0x144978d5880f701ac21086f900f61bd403a825f040a082c1fc938502a225bc4978978878f1c043818459078e2a943b582b51c7219a4720476b8ed619349804aa59c860ad45524c0f80322fe61f18060954b1bdc762940927ba109c5fc4979800a0ae46af496f88de02e2497c07b00ea1be437a825f0412006405c83ad00c10ae60028d6f08d2352402882b88ed71bdc37a8c0f184a0fec5fe466388e202e2210c07b08fa1bd412f865e878f1c0438184590dee4f7c6ee8d75084e333a190c01900b90ae60028d491ac6351469a8259006e109c05f82b3a722021a03dc07b056637643f942b3857237d497382b285734b9c15c407ba59e001421083c70fe6198c03d8d591d060d7c5ec817680f71aac34f82d70df20ba403d8e371d7a376a03dc6ab0d3e0b5c19082e900f61bd437c897905d21bd437c82b51b3a375c9a0896e8e634e5c28f93df056a38f203dc2e90dee1bd437c892f12622f8c5f383fd1b3a18341ff80cd1c86061415880f50ed61da442e88710e621e843bc801303ca0444015807b041604c404a8d9a92f3390c30693411c6225be1af8c308cc70f1c3f986ab0d3e108416b83210dee39347298e291b9e398415a84690a2a0ac48f480051a9a1c0c3808e55017e361401f866308a61d961eb80608cc700fc0388bd9012d145637b93d518250f1e355869f08420b5c381870104ca29d41e385151bea37ec6f38dc91bfa0ad423e80b900e21d9470043c794ea099421087030e021bd4552847d0cc6171460893f500e2135c1d8845912de3a7ca098ea71b1a3a8c21383c712f125be37c82e912dd304653a82650d561a7c16b87030dee1c0405c807108b2304474f93d71d423b1c6c64c118dee1bd437c82e91262256c4b3895327be0fec15a8e36976b1aac34f82d7000a1bdc37c8d491a7a35648f88bb4954b29d413286ab0d3e0b5c38186f70e021bd47268e531c52373c15a847d017201c44a3893d0ecb11641fd89348843108471187f30faa1d944a5cbd924391d96355869f0ec91fce9e585148fab001437b86f50df235646af8d6f05d2183462984e523e11d961af82cf0ec34c4407d47538a3e001437b86f9186e3562210c321259e001437b8d4d1ca638a40288e231cc211a42ac80ab084200146a687030dfe017403292eb07ba0f842c992128ab31d5442e882f0ab2139472d45599ca63984234894b1bd910868f48e55017e4a346c24321864209541298e328643378472641af9d0e147c74840a984ca0a2a02bc85d0ec1001698280a9000a015c16493f90151015e95380a8800b00146d18057015206bc190826904e221ac94593cf0c1a4f8a190d27f25fe02a20d7caa500af02a400280570d561a7c37c8263066e0cec1a6934905a502a60028057009a1bdc37a86f90eca02a46fa8e69269a01cc93f812f1a5e008c01280c706423a7c21080b708be11e423684770ab208249e987d51d4a01b40ab81af01550c8600280a9269a37d437b86f900e6015c0978db301fa031c01187651a5e368c03783211c664e1c7268ca90c1a1f5413787f30ea6055c752847f280d1d4e02680ab009a1d4c4388769276e03b2190c765282a02a637b86f5248e02a20d7c04d0ea621c43b4866d18223772054c0051b4602a40d793871cbe49fc75a80a9035e4e1c72f86f70df201cc02b812f018e1d94697927f276201341908ddb1b6e394c07e806d1b4a02ac22f93ed24f64b026d2c04d25390c8605481af270e397c37b86f900e6015c09780c70eca34bc93f93b1009a01bc19080ab08ce11a423093f31d990c860028da3270e3674026875310e21da4190860d1b490c863a988710ed201346e341af81521d9400286f7154a49fc0d78155056637446f191e925a106be3b293e70152372c3b28aa500e649fc69786f70df2015c0978023018e0c846e68ddf08ce11a423081af1d89377e99c820b00de1bdc37c807300ae04bc06392a5026234bc93f804d01561d3c3a9888110e21d143b48ddf039e4ed40418d8104524c326efc04d1ba236b472c8e2c9b9b1bdc37c807300ae04bc0638025254a04c493f92931d5e38ea6e3d3d11b8d36969e88da89b3b39f46f1486b9cde391c3068e8086431bd437c80b7041221aa054c47d280e11f43b2800500ae1bdc552927f254a04c4994826b064202a40aa8159056637446ce8dcf09ae00bc95e91e91bbe35d4a02937f041e0f249c143218eca11f4552807324fe015c69786f70df204bc994826b018e4ee402683211be638a46e68da51c6e01b407e80ef0ed621743aa8e07015537ce23e86f50cb2073c6f94e078eca1bdc23094169be71d9470343218eca11f41908e2d1be617140ed8e4086431d94552807324fe015c69786f70df204bc06393b9039e0c826f9c6f50cb10c863b28e6f27523744190806f25ad2a960028aa49a5f015c95e93ea99534eec7258e468ecb00146d186f70dea388c3b287d5195218346f94ca98eca156412f8e4c8ecb388c02b8ca90eca4e1c1308d2f27f6397a3b2c6f70dea491c7118dcb195200146d18057009a1bdc37c8e9700e649fc952812f1a5e04c401280c704be4ae47578ecb0c1a38dc6ed8db7030a135c15a802f01fa3acc07887650ed6220442e875b0f22039c0da84bf0b7216ec75583b907aa3ae2765d27f1ca6373c0aa92929d5f01346f18dc71cc2390c0aa82b5005e) (ReplayFast.packedGroup 6 0x1a5e38186970d3e1bfc032805d25d605fc0bb82e50a2e058437283f30b250796190876b05d201ec9c387551952054438286ff0e021be419e8367266e019402e823f003200fc975877f0fa60abc9e087d1110607947378db71b2635fc0998a9083cb4f847408e27030607923e9c6970d3e1bfc17081c30bfa0f84372478f82ba0b1407d43218eaa01ec9c393e506411dfe9f2807a864300146a886f71ade0c843ea476b80f64e1c3aa80051a9a394c72387050e061c0499b805d047e00fc97580431b5236146bf8e4f0eaf116c099842915251d5603d93870e0a1c043aa82b1a66e0ac43ab43fd87fa3a1a3abc261050d1d56130856105151d4e0ae80b88e63009c1d34561800a0d7c6aa4559815615643aa43f99c1607aa158d28d048901ee158807b1bce37bc0028d41266e07246f242b180f60ac47198e69000a356499b81c91c2d0f1e0208060864347a41fc42b180f60ac419083c687fb1bd437c82e90e610c8637b91e90ed615841fe83f9251a4cdc03a87050e021bd437c83208ac31dac37b91e90f1e4c6c37b91e907f24cdc33681c91c3d0fe600292d2878f01ec00283c71abe1d5c0028752878f0f1c158807b000a1dac1fc85611ace1d5e03a86f50df24cdc3ab805c8ac311a40a886ab0d3e147c32782d702ba252c035800502ee05f409885771a721584065883302261f643bf455990ba20bc2b043f980f61f4c3ea855907f2396a2acc3c70d561a7c28f93970c9e38a42ac815d05ad1f560028d4d23e24e5a3e9c3fd10d51dae0028d6f0ed63a021e3c07b000a0f1c6af8e371cde4cdc0e48e1a878f01ec15880050dee0f1c3e988ef1a9238f428f89c3251a1f52477c7d307fa01443ea928d271e4c723eac46907fa01d49dc815100d61c1438086f50df21f5499b8321848e0c8410347d5800a47c46b3931f01561d5442e882f0ac91f4e1fe80051ade1dae99b87d287fb01d400286f50df2354499b83fd0eaf006401f9375040d0ff6002805d1aa10f1e03d800510d60f1c2ac8d491c520fe63b5875707f90f1e03d87050d561a7c380815d02de0b5c1fc83c7266e08fc976455980f60ac443588ef08d21aac34f85590faa0b5c94683c68fab11a42ac8071056201ec13980b9125e1f543ab876a925f00146a6846f0ed51566028807b10d60ac49dc815100d60fe41fe8d85017a156405548ef800a1c1437b87010df235bc730939f1d9a4cdc28f823f1c4e083458b486b800a3544723892f0ed51f4e72181c91c4d0796174806b0f3a4f840f2820f1b351e3e37a86f910d64e2463242b18f1e1bd4158826b264d1e3e158807504d6108623e80b885631bd415880b5278d0fe603d83f907fa2ed4497842087f31c1438082430d561a7c16b80050dee35347238e291cb6373c28f82b507f22c2a158c07b000a0ac43a9cd5f1ca60ba494687528eef031423180aa8ea7394c73787050e021be41218d93041e2c7a158c07b0dee0ac48f4878f125e0ff494687528eaf00fc94847538dee47a400287531acd0ff6174807b2772054403587050dee1c0437a86f904861f4c3bb820f017a2c5c4778b1b0a3e0ff471e80ab030a1d5a3e9c0050dee1be48f887d31a6924be17486f723d2001438287010df21aa46a88e790a3e256c99b823f1c222c5c1088d89007e026402f91e5243e49b46d68e6b1cee12fc623478f8dee47a49dc8151000a35347238e291cb60144233851f251a00146a686f723d2396c0358d85017a02ac3aa885d105e2f640bc85770ab90ae63aa80aa856301ec15c82b11c520ba49468e2d1c5238e438287030e021be412184591b02109c1078b14856301ec15c876b251a0ac23a7c461261d0ac623f86f70aea15dc2ab93b90e0a1c0c38086f50df2090c22c878f05d20ac47398d95041e2c6c58b83fb16290ac6230874f1b12031415892f91ae91d3e23082e900a2054403586f9017e109c0558b150e9e083c10888811c222014020848f0776017a3c7d3b91c8e361472a80bd08c24e623b5d28d08431c1438186f70e021be4121845908420ba43bb876b1ce63afc107851f162d1dde382870104861bdc37c8d891b2e147c1fc8b168ed71bdc37c8427162a30f4107851f1cf11086382870104861bdc7238d851cb6395428f842716720fe699b8d7e85734ee40a8806b000a35246b18d4d1aa20144062846105d20614055875111061ddc3ce81e50416083c1068d351a8a01c40228d39012a032c098811080f7001434f86f50df21aa403d80ad0166053415c8df51bf635046f3806f00a209649df87f31c0a4e141fc8205041211a46f28d790416006401b8421056602fc6fe878f0aae057490f84e8884300146a08429084e37dc8f28dfc85730ae403d86ab0d3e057416b8e8306be0b6a15cc07b016602b400286ab0d4e1a7c37a86f90ed60ae46af8e371d76108416b8ddb056a24bc7298209004e303c2eb8eb923ce19a4758492f8df20ba45f442b980f6058415c47318c1a4e8228ac05127450ae6355869f08420b5c3b5807b029a02cc05686a70dea1be428a81e1270a0fe410282090416009c15c83c7181e175c8f343c7800a1bdc6a48d3d23e20ad460942b980d61a9c34f82b9181e175c1e345158a2a0ba4398892e8a2b38a46e782b50a2924be37b86f50df22f9c5f1860d27b91dae9df807a8843057403dc07b000a24bc6a0407b80f6)) (q (ReplayFast.packedGroup 6 0x80a102c0750409081e03a820685ff1be417f46e58d7a1b92265c6bf099514f637b853c8c531bd4314453f8dee14fa2a0c6f70a8114ee37b853a812f01c404b409580e2025204dc0710135134635f84d0899b1afc26644c98d7e1322267c6bf099d189e37a86268c571bd431546238dea188a373c6bd0dcd1bae35e86ea8dd31af437443058df20c12180c6f906010bf637c82fc9ab701cc8e1412980e604a2093c073024d04b6039812c9ab30fdc3a343fd80ea0ff26aac005260d354602192109a9b00146b74d49800a359a6a2c0051ac935060028d629a7b00146af4d39800a356a69ac0051aa134be0028d4c988f00146a44bdf800a35125dac0051a792c160028d38925f001469a47a3800a35023bec0051ad502ae055911122660614851806b22aa0934818877d1f9a02f4107803502664db23bed28d125d02ae0558b0517be311c84a90fb22523f04035815104b20ba40c281eb0f4620c43be8bb4999f062c0d64c479862311c607908c988f0574127815105d2311c07d824f030a031c3ce81cf19533bcc0998eda988f01b47db9009041e032c09981e90efe04425efc0ab17be425487d912904b206140ae80fb002e031c068830517052f7e5828bdf186330c479d4c3d8b4600a261bc7230e3530c60e790f698231edc3d5c8690f552f7e58280ab17be06140ae824f01f6005c06380d1060a2e0c607c1cf1e212f9e226858497c716e422f83b8970701c4174879d0262025c04a817902ee191c390854d061a1c6c35f86991b6a18a45008b8297bf2c140558f2f211a05745ef80fa8ef70574036833d02ee04c4088877b10ba1e8413b81e897bf031c00b82e902a238d4036824f03aa43045ec813102221dec42e87a104f607a25ecc071012e02540bc81770c8e08e439091c8976b4d8c03580c7022204cc80f4b058ec202aa552c46307ba44ea548c647047d29d62889220929701b417481eb0f4620c43a5879d0002020a3b0c15d0ec11fde107820d1f5d1e76036815105d21fdc08840ab81561e748889155214644cc3ebd28d1f9a1f5c435d33721cd1f5e126806b030a083c0f387a310621d2c05e8037010604cc818479d8f3a425487d912920d201ac0a882e9019a014412c8185056a2a423ced28d0ed21e740e487d1a66e432a3cec777266e072482c47778ed607243bac05d008242223b5c2b502aa06140368051049e0ba45524769849e43dc846905d1f6e01b40a882e9019a083c0f487a310621df4088813320111d460a88051056a4dea055c0ab129503be035886a815702ac3ba90fb21ee3cbc846905d00da0ba40a880cd0fae0444098804d00da093c4e1879f10e21da43a8911d0ed603ba3a8c79d11061f443a8879f10e21da43bb49c380da01c40f581e90306082c97b90c08faf0ba4036824f0ef621743d081eb03d206040c1820b0fb643023e9c0cd02a20134174824f06451dae080848322350c8e07a876d0ed60c8a3bac7750fa51f5603581310222032c7ef47d38faa096403581510fa60ba40c281eb0f3a220c3e893c10eaa0cf416d47d392f244a2241c1610b0605e2055c94b0fa6146c3eb877521f643dc797908d20ba3edc127806d05d201340608151019a00b410781e90f3e1e743d18871110620c43b487510fa21d2c055851d010604c43bb911d090647a488c4777809a093c3bb9119063e03bc19e810102fe163488d47d78fae252c0358151138643ec87b8f2f20ba3edc12782e9009a03341078a7503d1270e0a8806b00a209644e1912920d20ba40c28aa5819a2a460f58a75a5aa1e7a4e1c25900a20544035897905d206140f5879f10e21da40e78f09019a03d24bcc1cf1e75252e888892fa2aa23be0e78f5c8fa71f4c3ebd08d0fab3c440e790948fa71f5c03581510faa054403582590fa644a483482e9030a0334435c1170fef1dfc0f547d384b21f4c19e81cf02a201ac79d8f0905d24f040669393022d1f4e3e981cf1e763b6c174820f17be2c1418483008fe715d425985408fa709640a8806b039e09dc79d8f0905d203343e947d78fae423415a90528faf01ac0a887750fab43ec87b905d1f6e093c17480cd041e1f4e08b81e90eff367c3bd4775856a41a40e78f088ed720c43eb47578e161c641b34755a292073c7a8474f856a41b23a3d2a700f51a5e3ec87f683cb1d14097c8810ee901ee0f2807b00e6001437b86f902b604bc00b805d1abe3564037815b254a04c495e927f000a1bdc6a88d3d263e34d469c824f009e055401a869701061d1c44187510e9e02ac6b1846723d2359a34bc0050416083c99c8d4c83cb079403d927f00e61bdc355869f0df2056c097802326d20b441af93668c9f00941d341e580f601cc37b86f902b604bc01181e507fb1bd437c937283cb1bdc37c807b00e6056c097801724fe1aac34f82d7000a079402e8d5883cb1bdc37c807302b604bc00b92bd02121f0c93f81e506430174158c0051aa907961af805d0c9e001438187011a92357c69e8d4d056a0fec3068c011ade29d422c41af8342474a03dc07b270e06bc9f287f2835f06bc03d81e51cd200146ac93871c9a3a7c38287030e024cdc02e8e17047e00fc9758043041a36cc6c687571d3507960028d59270e1c1438082b0835f1dac03d86ab0d3e0c840f2869712960b440d783fd1d3106be13786ab0d3e0b443279333035d) (q (ReplayFast.packedGroup 6 0x2f409980351add0906125875503ce4abc3a58241018a02f413f8edb1f5e48247e842418482017499b8d65005637347d74755841e1fdc99b8eda84ff3db499b90ec84f3073c0c28051049601b40af827f069e09e4946817702fa051c77987691b8e3c247b6814f01fe03147b785831ee2118c9a792af1b6509fe946875484f3073c53a834f02be09fc13c80c5251a05dc0be8a4d141634f46ae8f6d028e19142c24a75839e072453a4db384f6079a53ac34f02be092c036928d02ee05f469e8d5d1e3e3bcc0a381491b6629d406587691eda1c6c78485890e3a053c7b882e308c64c626e6c13101051dfe088877f03d5372e0a78101271640ec23185832079372623e91ea9b8f057c1a7817702fa051c2c68f6f01fe3c243b4c2c30ed136de15782da9b67367453a858502f936b61a782da9b53113404c4ca9829e033498b42419db632a47798035010508f61208717047936960d2818d0c51368e31b885a9b3f0db41ea83a49b3b011411c81470129366e321871a9b2f48a42da4d9587aa48ca6c6c36d0749362617383329b0319141214d75806e060c6b7c08326d6079a4e1c24b0156270c7db820f017a35bc7978d75220935fe09980830e9235e696c93169aeb0d3c7db802d201204cc041874925b20b6c15782c320ba03f46b54d6fa01204cc01a80830e8a1e6c0f38183266e43025ecc6fd0fc60d024e1c0ab138640248828d6f2182057c71b8e3505860d3c946905d1e5e03f40ed911f008a2f6453a814702921c6c36f82e49adf07549468f2e86e70dcc1b886b294eb011411d80990c86286c13e8a4c938702ac0af928d1e5e44141a7900903aa430402281db223e441471b8e3517b20b8c0a381490dc61b7c88d871b020608ec04c864304f6286a448c27106711da694480d124820cca055c769112202ac84a91291f8245540c282d5203d25e610581a685ab04cc16a40ab8ed202ac3ebc1c9039e432c99b8f3a8eef2004445476b82664062392c791246e03d2055c769112201ec05582af0ed61c940e481cf21124cdc7884725830a09344bc87a1275a07240e7872510d63d72392c1cf039206146b7833d04ee09fc3bb8edb19521c923bbd21d00ba04c402087251f5d1dae3b4889100f602ac157876b2146414c3bb8c0e8ed7061412689790f3e4b640e7876b0fae3d723b5c1cf039205443b587d31e111dae99b876b20b125e60f581e705d2083c7e648918ed201ec055928d11223d141579129030a455412a909503964354022914900f625e40ae82bf060a407c0658b8292f3054489482e904aa06140f5879f25b21f4c8344891a51a1da444889789297127c5f3849a91231da4946807b112202aa477c6d1059d22464778185049a0abc03d889102ba07240e78f1f0eaa3c4402282bf060a2e0c449c0cb1de522460c2824d039e3c4478482e902a203340f5879f0ef74b6407a42d581961e72166c2cd0d4a0b523b4c07b01560abc846911121ee43ec174825502a21dec7db820f017a07a43cf87a1255e4b649d6874b1ade0cf43b48f2f005a020c09887d3243a41723e9c0cd01e91da67db80bd21ee083c8468769266e4874860813103061c923bdd11121ee43ec03d80ab055e4a347979009211a0ba40a887d320ba05743bd825502ee270c19e87a1275a0c6a3bdd08d01961f4c82e815104aa0ba4098877b27290c8e0ac83228e4b09544a542b380d20aca253c4a70e49223e91284e8911b0dd491a479d84aa1e72444c06d26f1221e06193fe910701bc9e4456588d61592440c069270521e635e923e90e31be4925451d80d21472434c6f32509218600291f080b7013402d46138dde184a308c6ef0c21183e377860e8a4f1bc429345238de2148a2d9c6b70b6516d635b85b4822301ac088408780d2021a045c0690115079e03681e6822701ac089411780d6045a041c0690105100e0378402836b01440da40f5809e03d2078c04f01e103b602780ec880301bc200440580de1012042c06901090226034808890bf12248dc42ab8d760aaa154c6bb05510ab635d82ac898f1ae426344c58d721312261c6b909850a9e35d82a683d701b40f5440780de101a36bc6b50dad0bae37982ea8a531bc429445258de21492177c6f305dd0bb637982ec8db71ad436d44c18d7213020f4c06d03d1045603581148b6f1adc2db45af8d6e16ba2d8c6b70b61217635e8a74908721e4421485b9112221a3fdc8890ff51e0e4448782802721c4009481990e220623afc8710ebd20f6440935a8fcb220442d47e38fca1f8a3e6c7e50f991eee3f287ba8f5f1f943d747998fca1e623c5c7e50f1520ee41e883a904b20f44124815907a2052400c83d10011e2641e878890ab21a442a484d90d221323ffc8690ffd211643488448e5b224c396484f9126213a425c89310951f663ec886090671f64419480b8fb2202a3f7c7d90fdd20c6418885e905f2174417481b90ba206a394c8830e511fa644187e88dfb224437e488b911e1bf2443c8870df921be44686fc90db222c37e469390de1a4a396c86d0d25004e39680128e531ca40094d6f85d2054412a831a9ad7033402792ba9acf1aec99f4d6582be4c0a6b1c6c924d51f9e03a87e69abf1af490a441980ee106204ec071013902660388098883701dc20d441f80ee107a312c6f50c49082603a8208840301d4100420380ea) (ReplayFast.packedGroup 6 0xd497e92950106067407247759f7a406402e817702fa010c032854f226a0fcc1fa913b08aa44f4268842b097e2972000c08b0b22000218cc3d5077105a60b480b880031dd40188253030a022c00090a31c662f8c0a68159216230c439d879b03d60c6484d835f149d30c67d6802d00b6074c859909b06be30c42c3817c97c71dd4000808b006238cc5f14c31a15a0eec1e48c31215d2f8e851909b1f5a00b4129818506be2f8c02d873b0f3638b40f34be3a1360d7c7d6802d04a606147f68be320a638dc5214be38776094c0c2806d00a20ad406480ed0ece1db491b87290e660ae41b48be303690d661ac871a9c67426c0e593a5211138a601683c10856016c6f6d381010900063ba803104a6061404581cb000205446f690e722de0d7c52193a5026238cc7e640018eea00c40e58253030a022c0008e2922de3f341af8e35206138de0988e329c6b04cc719c74b1c5b082c1464e298062094c0c282e903d61e7c96c875101161dd40e580011c36057470f8e0b06be290c713c17d0a9e388e0a5822f0519382e7058fc6948705745214e1f9f5e0b547fd4e1b9f460b547ef40018002376e8738db58462069a000c253030a01b402882e903d61e7c3d092f30e7e4b64962938b0ea2000470d494b82d603ea000c45f00e200140ae80b904ca387c09881471bb60004065805b0776117c6da903f08ca252c81c4e1f82ba2b4452190de9c370ba482c87d58faa2b4270bc049074d384632186289c170b548154775811616443ba4e079e123d446fe8ef305ce032c3bf4e0582d20d346fe81770ed30c2c3b44de39bc64e2a435c86b0509380698892889bfb05a4131834d05860cc26ebc33706720c2c6eb4dfba51a3e8a6b5c15f06a6098c1298185029e03343bf82e706620abc6b587671bc70a14979886b8416079a3bac031011621ac8518f1104a6378c098928d1f5a092c3ba4de3a51a3eb46f19053243a0d7c84d4de3856a05547f68253030a0324076876725e6079c108877490d700c40458de3030a37dc4358f5d05aa3bca435c253049621ac0c282d5266e3fea6fbc131026640c4129818505d207ac3cf92d90ea23f7c90e835f2055378e6f18031030a37dc449cf5d11261e726fbcde3006206146fad28d1f9a1e740658f949be745bc0c28def8f3a032c8154de39bc604c40188253030a01b40288def1eba3b6c174815100e207ac3cf92f325b24e2c3a8845f0ea63c226f7c03104a60614036805101164a347e682e902a207ac3cf92f325b24e2c3a8845f1f46057490e80b9114a0d741804ded82a2053c8394de38262022c6f18de49bcf00fc0308497012d379605981769bc70a0c1af8fc725da3d42018c08b0b2200c26f0c35309b1374612b92e88063374479790f7222209540188fb70176378412590c1005a4234006873b00b61d14042808304164024006875b01960b5407381810706069402491129bc3022c09891051bbb0d7c0bb80b323f1120e2c3817a806300c404590f7211a40242418dd9a222164613183530515120e0658ddd0f3900c60988dd11e5e022c88290f7211a38dc71a835f09064464061803124ea4442018cad12182060c035825505d205440f5879f25e61cfc0184483a4060a342c8858b046a08dc38d403195a24304018804d2716016c6ec91190792118c88d84832239377e2a8871a801b0ba412a812f0f36376c00681ea9bbb06040c191ff2181376e1748151022137661dd8e371c6a0d7c145828d016e08d44a54dd1a11a022c9468dd09baf0a6c9204dd1a20a40247db90f706be4cdc860818305aa44446e7c2630515373619480b88cc7098c0b68662848305b41204d758cc2197c6b2c59d0c511f5e28480ab895649b2045c08b2292022c055912c8eab11fc13c42cb85960b1c359424184e2486a055c08b0482426a045c0ab0eaa1f5c04590fa92f304bc089472792f2020a125c2111ae9022e89490951f82022c7a2824b203d13660af817684970d3c0c28253019604cc393810301fa457c83482c309b245840a9824a8e4f094c0c281330e96082c02881cb03a643548b1834f0e4e41a416192a926c51c9e09980cb00d6053c393936f22bd1c9e01680bb1af21d24974808508be108c393935d22b91c9e1e487268e9700b405d8d6e81170d3c0af9129030a094c0288fc1266e35940be90d5047a04c42a780370422079c6ba879f255e02fc3a5915d011649cc2c6915f22ae4254035901f09a2032c25f801307022d226e3c29305d5303e21580848fef154426547d78fee09343aa80ab0fae42447d6820f017a303c99b8d65211204c46ba47d78fee09043eb49c38e764b1c65447f7a11a270c87b475581564a3469e87f721f61d547a24db3804e06aa6cec18b03551d5684a806b225239b46d99069203e053c07e802f0eaa072c0e990d522c636741ed846f12951d56129805100e2457406181d322c6371c3aa805a9b8f45741dd83c922be30c637186048eab1cec3aa883c8fef4a343fb8c309b670d3c0af8177028e1da211cc23b04721c6a1a8c3510e35369698588849b130db41d04d5d835a29d601383a28fef1fdc94681cf04823c42526c6431b491fde4e1908c8eab118c3aa816d22c11d5622f8465017209c48b2427f897e039a13cc2710cc1092e6c4877e8483270c055827903a2073c0e48185049609047e3902b041e))))) (q (q (q (ReplayFast.packedGroup 6 0x464218dc0a50062022c18d8f51251a114218dc35f2756164418d4451a2fa02fc7e343f99bf63c2218dc1850efe02fc18d4323a2fe40ac07f906c86370d7c0bb81311bea224a144c5a51879092e2e685d10d6508de13280b8814b092c0188001011602947f680fd0206426c82990af06be0574521817d0aee16342c190ad216208dc1fc90a2846f118c129805100da056415c882f02b2158a052c08b049600c405280008223169c35940a58b220c8c11b815d022200140c2805122de0544052845f05120c6c6f18e0a851306141448e0a864704441af832302be05dc0be858d07f20d761ae80fd020641f21aecfdf020240ea191c35f030a014418d832302ee05f41ae858b00e221aa191c18502ba058419180cb01fa040c839907d0f3a1634098817e8647094c02890311fbe0c8c81e435d92de0c6e059826502ee05f4098858d0b0e0c6c06581030f3a464218dd031207e40f40a8846b014904462c88110846f08dc8364111822206148b78e0b030a094c088916f05d207ac3d092c502a208dc18d80b302ba1f546f0431b800a04448b78289030a05dc0988dee8513061412982e903d61e849d68151067a0d7418d8301055e1d3c815815d01f6032c00b8b82846f03f4815411186be04440af82631bae05da088c35f04a606140288111046e40c471a8fcc846f0d7c17481eb25e608dc70d815d148605f4098854f1c4620b211bc06d01fa36a481c81311b9605fa088c35f046e011408881cb21cd0446129818505d205446f081eb01661e840bb92c5026204440658dd8846f0d7c0028253030a01442288e031bc240c474e80fd020641cc8c8815d148605f40a481470b1e1c6c11b82889bc306140288151014a117c6f08de302ba058483d846320fd378e03880b89bc303f46ecc1cb1ff51146002806d016609940bb817d0292051c2bb83011bb2463c8188e9d232e040c23291910b1e160c38d9193046e054c04c883d084611444028887231937660a880a51706032c81c8465207d36a606680fd0f3a40c23a8c5530e35092e01880010116092c3a8432385d2033415a83228497094c0c2824b1e223bcc6d4813111260d4c0af817d0b1a161c7b78f7101fe054c7034da99ea20d7c521817f1e12163407f8f6e8497094c99b8da921123764098824b251a3eb26eccddd213536a699b8253030a37640988da89bb70c448fd4da9a51a16446d44dd99bba37640bb817f02be379c5f14dd986a636d69468be2982308cc1464751811600c400087511ea2022c00080310ea2426c045800100621d446da928d17c6098c1a9815f182136d69468de117c51d4612987511e224cdc9468ddd21123eb4098824a8ea30d7c3bf8253030a01440368db51de61d440bb817d0262224c1318e051e12053c07f8f6f0b063dc42318de28ea305340af81611eba1d447b84db5a66e4a342c88ddd026236a64168fcd0496439a416c79d1c3e032c1258f948eff06147b690ad20724a342c88fcf05aa463a3b4c37901cb0ddc359403180623cbc000808b01ca030c88c900901fa040c882905d22360d7c0ae930881cb022c00080311e5e0394804475188c60292072c04d211a032c07e8103220a417488d835f02ba290c0be81310b1a160c88c911d02a6118c072911107f31da46fe40e580da095495540a580da095417483f88063022c99b90c1201242340c1928d1f6e0b546ec4001811600c400080a501ca3cec06180bb22763ef47298e510396432c5688045105a35e2072c031000202949468fbd017e44ec99b90cb00ca07341f99140814b0004018808b01ca02ec0528e331f59029600080e501760294018808b0efe3e5406587510b223f323a8c18505d21e740f581310f3e4b643a88e1b1486382a3bfc08b0b22039401881850002028c052808b039636a48b7902b21be0ba40658ad102621dfa6d4cda90196376c0c282e903d61e7c96c87510f3a04c45688a4320b136a66da8ffa9af305246bc8d7f86ca0d7438d4d79828e1614145828d016e024c24e4d6b88de0ee2072c00101ca30c6788928d1f5a02fc856851587ba0192072c0010062022c28a80e4905b08dc6d445158a2a49d4131835302be20b490e8c1182fa153c435c14b06220a12416c15f06a620b46b5906c8a2b4a347798f510146032c0c28263069a38147848d79014a1e7c43540e58062022c00080a501ca14546f94be3a2de06147054515806206140458001014a0394449835f0a2a4a346ee815d02fa153c3bac14b06220a3228ac0a50eea4a3499b806517c602fc28a90e7231e07341f991948a2b061428a8e1a97c73f3428a8fa281cb04c46fb80e51f8e1f469468f5081cb06145218775251a3f340728fa28eeb06147ae8f0901cb0ba43a8935703d50006045800101ca49d4896416b84c60d4c14240e5800244b400091330062039404581cb219636d47de9091203204cc0b5875120c61c9e8658db506be0574713817682d700b43b392fd0e4d0396000909101163cec072912d04c60d34700928d050a418c80c8fbd0416053c06680351afd039604580011e7600c4899912d2122054413a928d20323ef4065803502661dd40b592fd252a4acc5f18083010a039408886411ace304410d416b82a2096403580510ece4e2c3a8845f20c601740328015154a02e40b5913e8eeb4a34059835f0fa207343ba914097c7) (ReplayFast.packedGroup 6 0x42462788fd3894a130a6cac07100e624c4450891512821aec14989c705521ee43dd88151b2a24e40a584f10a92130c252893c9b2b1bcc03b807b0d7a154c38d862d0df9271e038807301c2052c2a989389197007c00e82a50e3e232c05880210a161af42558e3d0d92391c3818d950dc9247e03b80730a8a4242465c89f119624c448a829305521ee43c488c9015a01dc0bc8137021a233e052893c913f233c48f889f01c622ba48fc0dd01b6247a467c899118e038446b48cb815e007c0df9031138e232c14a88c705521ee43b98899002a0174056807500e60d3c0bc810500b2233c28b90b11fa5271e00a80af003e06fc02e9031138e229448b829105521ee43b98fd906be0d3c082805912a2145c8588fd7039e3f6a858d0c102020ad48064105820a3bbc15a8ee89fb302b40bc49c7815a42c40bc9031015e007c0df90b3002a01742879031015e02b403a80730676271c7e9cfd31fb9271e03990c1056a3f644e350c19dde04048194fd9821a3f9a7e9cfd905d23f4a859c29500e6227c45982a9021a1ec47e98fe726160ad417650b1a09602b42a18178a15f0fec30950a78986428e15490958f76205a841c07100ea01cc7d39083041e4212848c4ad0a814236038807506be08f2844c28b047937a643787350ced3696379807500e60bbc6f48da4a10306ac122486790ce21ba83fc86f20fb21142d75075848641ce057828aa0db005400f81aa8cf721bc39a867aa0d304344df50638de6216a82ec07712060294483490d8c5e18ec48642eb8de60baa82cc6370c5e27627efc7bb1fbd415631f8942a0a7127c22c50518526489a825c07700e640fe2598540a07b00b402d93810a3940c600e80ad01f540ae36486e8a03f1294711ce2310d939ae73584c0a0331bc442d4fed8d6a1b5443a8fe59082216c34385b09fbf21fc36b4fd184ce063c0e04fcf84c249da7e6c04701310bae31a81e3110a4c2c1754fc7832a065c3594fc18d66065c920431986da0c627dec35f05093ede20d940f0a8e38127d7c25902b24ba22b1c5790ac53dc60af80b89ebf0d7c1464f5d82c202e27a8c25f050d3d36237849a9e8b44e412f915a9e8318dc74b4f3b8bd216dc797d1d10dad3c7e2cc85b49e2349e405c807324813c2e21384251f253c269a291c09de709f48f04ed18e6a21ea1aec35d1da203f408190810c1a4192768ced102023f643068fe49da3406c306904a9d9b3e640808f829d9718ac32184189d8f1c74364850f1d8b0b6c3744db7869e36da75fc02d084e021275ec83b11153aee06184611d4909fe01d827e9d73491c8fa8eb58c861892759c4bf0a011d761e184bf0eba016a758c26306711d763ae80e69d5f113424e4eab81aa49ba753cf0b0c1a3c22752c04f253d3a8e02481aa9d4301240144e9f8b3e1b3c3594e7388ea39ca74ec5070a1a0e8274dd2550fbd3a66192829b05f93a5e2cb85b09d231c7c38d4e878a961322741c78310693a0631b88849cfb09a419c4e798a1639a273bc48b0af939ce1ba83b887531804372439f873e006c1d44e6f90de1cd433e4e6d85221eec1534e6b902a222a734c545095a132a730c6311879397e34785ae9cb7203c42085af0d1a130272cc4ab0a0e132a72ac4ad099d394e034806d1bed394631c8be29c9f151c0498e4d8242052a725c6d105a1391e25584cc9c871c842c94e4190de21543094e3d8956132a71dc41101491f1e3e39255268d38e60fb83029c6f17a436b4e358a8e104429d4e2d8a9238b2719c789111538b6090853c9c4f01ac0378893094a2084711c8110985387e13483369c37122431c84309c1712b429d4e0782423816259853c9c070c2438d4e018a0e164a535ca6b068137ee0b880b89bef09f410e4df58f561f226f9c0e3027537be40187af043d379e42a886e9bc307dc3124ddd8f0a1e2c43b8ddb8dfa19fc92f4dd9910a0a4c98582ee9b974d1436a4db5a4b2224a6d4c1f705f935be14982ee97c701bc0348be2987b01bc0368aa498634d1492f4be3891210c25c1c06b00d204e2552c5990c25224e252852890d709a417c933a905b01ac0378069026a10c43c3c7ff0f0d1f562a385408fa3011c04b479d8fa2053c3ce47d18fa241440ab90a68fa305540a8815920a91e760a9815120e91dae3b58f4104ba3d323bfd2c70e891dd62ce86228ed709441278f5e8e9f00fc04b4727819e4d8a29ac571096614ea228c163019e049a191c64708b50c6e29a8d5a85ab010c8fe40ed82aa0ad407640a58966150c2b3853a8117094c0c28d6e8063049c09580d70a7500060458001006243dc89680a51e76406407e906303961c9a052c5152276029405f928d1f790296848913b00d60144946805d1f7a164400a802b00861dac0329133226a09640a8842b010a1d1441e845f154a119489f914300ab058411b40318002029402a82d521360b54018800101160c6c228832302ba1d3c1a9817702fa153c3ba87d102951dd61318dda8e9f36d47a844518b1a11441a9858b82be05f2228cf51243e00fc5f1431b814a0b5422887d105ab0294618808b06be00c40c282d502ba290c0be81310a9e3814449928d0ee90b5618d8031030a0004045835f05aa162c2c6817d02fe057c098889307f30fc403242d59fbe0fe42c882d520e5162e066874f0f3a16442c5474f826237722c5d03101fe)) (q (ReplayFast.packedGroup 6 0x1ef629080af003e06fc08289e312921ca60d9910c8d27191431345218bee14842ec85f90bca278c4c286518e3e2172290c5210d8e260c1ff4521930604142ec821507ff17b44ee43e98d760332175c6c7042b1c7c37340cd90da01fe92a82a68003000403f896b020a24c43619031042a0c5446586c30d6a23cc4e3807500e621d443987bd10b61bc434586ef1c9237546f882bb04a606140a780cd01dd08560008105126223cc81880af003e09ec0df828720ce43e415a914480ff000449881050e3e01fc10a86c90dce0bac4b1896111e602bc00a801f050e06a413d819f036642ea175c95d11e602c40578015003e17f44a88287093e25840d4827b033e122c86b42158e3e04140334001820a08543908067000227b210ac001042a27b214cc19f0b6d0856056821502f10a5e03b80750c4e02c4057807700ea35d210ac30f042908762cb86b723a9085638f8105015e02b419d828706cd084e288902a834b06947d284251f410696213842920f101fe057801f037d01f675e857a80cf143c8154001820a40c403b83e904261a4c00088c912820694467893920aa1ad4379810d094a1bf4442878b24b2213c449852500ce24d4040813880cf119c0869055112a01c4033807500e615340e3894703c60ffc7d4904d1b4a01f403f81570d1e0a6414b86110e5219449c541a5923e24f4086807700e2005403a8073211e3eac0f180810422251c49a8a4d210d0006818810507d2084c3498001034a085431d891f12461ad437986fd0f7622cc9a342158d6a02bc0388075003e01cc08682950de6423c7d5904f042a1bf43e682ed056a06fc84541a5918e22ac35a86f30dfa1eec47588e080030fa410981050d26365400081e30c6a0a5403880751b4a3eec099901680030fa410986b50de600044e5863f0dfa1eec4758924800326cc37980010d861ad4486885b10ea497c27b88bc80030fa410981050d2606946ca86c30d6a1bcc0e380010c5a216c43a821d1c6e265210ec6b50de61bf43c5810500e201cc0408fab021a22cc09e400180ee01d403986290d5a150400041c780ee01c401080150c8642e20d2c10507d2084c349807700ea22742a1854d034a078c0e388db1142234a0e3c2950d6a078c31a86f305d61bf46d283150f5e087478e41a587d2084c0828693113a15342a18715052a1b0c35a86f3000201dc03a88ab11ae236c47284a50c5216548ea4001852a1bcc03880730002266445788c280031b0c35a80af00ee01c403a801f00e618a42ca859d038e00040d28641010221b48ea8fab108614844cf89bb0bd20e242d741a5834a26348ea84a51321227638a82950d861ad4379807700ea237c4d1889d0a8e26dc252810d116e273c31489cb0b2a18fc8ea48b7852a18d44ab489d820a237c4c98081134601c4010801513960e9c1c48fc48d2722740ba89a312820a5436186b50de601dc03a88b709ee417438a85550a92264c4db84a50d26273c0f188a187f644b2349c07700ea18a44e5859507121a4c44cc81509811d5e03880730295084e1f487571142226410948eb8346359a44cc6b50de6227444c91df10ea216c455c63f11c122760388073061e25f2109c8a1042615dc37988ab09de2272455c8ab0c7e269a44ec6b50de601dc038889d107615f424091c110ea216c3168641034a08662aa84588427041445086c30d6a1bcc038807511ae13bc463925f10ea1ecc42d8d670432084c7dd48a191920c3c4504757826215dc7ec421d8eae020413a821c918702047d5489d8d6a1bcc43e888b238241521f4c8ed11d6041481883e90aa6152c7ec43e9923e240c03b807100e6227482e88c3021a3eac84d904f09563f642838e87213e13fc08088f71e1a49b41f488fb084e427282ec07100e60c3c0a548ff90ea1ecc9a348eb91d6227414a86b511fe13dc07082a90f721eec40a887f0986477c252905ca173116c22c8497074942ce15490b18f7621fc92f508d80e201d4836823ca10716c4834c8450f6d260e2f485e10bea27541d88982a0af0a4406d82a89ff70a4415449c78c7e258248ac54b1cb1228637986b520aa245445089c720a122ce44f891f1166036c49149458d861b044a24ff98f6a359a7eacd750c4d3c76469810d1321365646386c3033a359c3dd887f1195041608282e092af078c6d249178d6a245a494c5990b61245e9a288cb8bee1b5a457d06911c922ae35a88af1272268c9a291de834b18fc4ca4105a06202bc00a801f0e3e01740df88cb061e0d7c1a781751b2a041448b8957034a23ac455819f125122ae03a88aa820b0c3c1a7817506be01c4039810512fb154c0a54957802a007c0d5908c920f0fec30748aba10622ac17490bf1e3a073c86848aba192415c15a90b8914b17b42d8410580e2005403a801f00e6052c38a85550a92090c0d28105133e22cc48180e1033a3f547f882b51ff104161488105114a255c4ae877381c20aa484a9090820b0a4400a805d12fa1ee44558773102a22dc4d1890701c212940ce8105098604047ea497da68e0a9c4be80e1033a22724bec19d11fd22ae37886bb0f7625f445580e1131a3fec47f48ab8f761bc4455889d1ff7190437e497d8f72205400a805d00ee01c44be88af11562274252819d098a3fec2148f8692fb1ee440a8773020a424447f8059033a25f47ea85112161) (q (ReplayFast.packedGroup 6 0x265c47c862d11c626044828be30f0e2e0a4c0c8f90e2a1c24316806b00de01a445d8593090210c43c381389177265c47c862d0a0e22ec4d4482d8e2a381c416864514021aec316898110dd280637889c4930318b43d5895e91730e2445c482d932e20b448288f90d761c54384862d00d601bc03489bd0de221bc44587ff104a10c444984811c0226a2416c99711f218b45f188030ffe1ebc4168645140120b635d89bd0de221ba3fec92d132e23e4316882d120a2f8c3ff88030f5e1ff44218980940318b44af49a58c5a27244d2864512c9272635d86f310dd269635d862d10de1bcc47849818d7618b443786871302257e034806d1226275c4ef48f180d201b44af89d711e126064cb862d114a2682416c92d132e23e438a87090c5a01ac03780691302164c240817302ea10c4401878b105a26944e4813911c5272647c84230e2a191404d89c893af068c10f49c980d601bc03484cb09a239a46ad91e31f5920b6211892d0c5a12f441686450136261c07080e3112d261e037806900da3e2c30c8f94905b238c500882c9303265c47c862d0a0e26944e488b8917722ec2868986917713ac0378069090e0e0c21887fd1022131c07088ba917313ac03780690a1a2604243838308621ff440884c701c222e24e6c9a11211272627588f90d7618b40378069071210cc3fe87ff10221304344886e934b18b4035806900da26a432288fd134a068c10f87ad0f1205d409c88d4934319144eb490591f21c54316806f00d201b44e68645120a27240d1821f0f4e1eb492c880108660dfc1c489a1099e01ac03784a3095a14a44da4c3d824243224cbc62d132e30f44ef49978c5a1bbc4bdc6bb1bcd242e28b851313020e244bd48f993be18b448588f90c8a191c8968996921718b403680690346087c3d492550f5e1aec153868b0df923e631688f90c86242c896cc3d0b32214c42188a4a2530a6c16748a58342229288fc4ad1d0d44762ef819f0c7e3a5a88dc26103891e56420879481d312fc0745119857a070a889c1870385444631b85ae9d973b2c31250fb82da15d2498c185126143de40784c2a1db0e2478f50e78c5e18e431b8cdaa1c3038c51084f3145d437e31b8f410b62166467045e38bd6178c2fa8d1ea1a332ec3268cbe997317dc2f28cb8a19717e42fb8cb4a19312b429e50c1817e119415950bf8d660dcc85cc5a1005110061b58425080142c619d8339060e490284fc5c512b91f9e0c787e69547033c9444a978c86168c20786228cb7196c54781a1152d196e0ce819f1545196632c80b70cb5426e0fb823ea11f1a8434c86a70d5a1cdc13081c0a10f05e446f8176a10318f42d750798d82165c47986d6a0cf04fc04b505d894a130282ac6370ced3af675e857ca09f14dc094504d868a15f4818c83b0fc11a8e35186b105ad405e06493169f77154c7dd4ff9828e1c6a7ecc5531c79079601d81e49f8b15447ddc4ab099d3cde12682531e6d20ce43d86da8edf15741b0c8330edd0d661b083589f571eec1564fa98dae499c1544fa5a54601ea7d0c2ad1e9741a42db4f3589563a1a6acd2231a5d34f66ac8d3c9dbb3db42148edc9e3b42c49a34f0d83964382781c68505513a6643a87b31ff5397e2cc86310b6126564ca8f349c93165c2d74e378f660ab26f8c5511c79375620886229b4b191c049845c9b2b053c9504d6590ea2b3e3d982a691ff23fc36d4a4d834618fc2db438d8066016c1c687e90e790a6631f829893c71b2c16c821493bb1b2437349d585020d124e5c1c903963d224e3cf41137741a415349b7839e040c7fa49a79e0603fc77549a38fd20e2a4cfc71f20551c9639281b493331b2410a499583923d2a4c9c5490e3526468128eeb03a6400a4c6d095268d26160e781cb219d25f6389908092d70a6c4b1c30905fd079605f81530266147c60781e5128d258601f806092bb11f41dc4957816a05f24a8c43f12930dbc20c4947819604cc08949458616475a4a1c51f022d1f4e0a787d292830d3c1ad82fc927b04fc04a4939896a0df435949358a6e47d2498c253036924960aa80f49247151c2048534892b143424a8592921b21544114903860e3a6247dc8fb120627fc0708ace9207036c0718a6691f728ac55180dd176123de0e0801f017123ce43a88410b5d23b640e813891d71be4183871a91cb12ac470c6d10d65232631e88c891bf1c8491e48db8d960ea246bc68f0555234e2cc85ae919f1a0c34290a691930e142f785ae918f17a446388450b621a0434786d724ce0aaa463c7b710f60aac34286d69187057c93c48bd8c6e068415587b70f72211440a85b10d1a130a45bc8630cf922ce208845a915f200442348aba4aa210c72f82a891431c2c384840b08b122763bb885e912b0c4432380930485193e00b864e90e701dc03a8d648f7b1aec7fc4521820a14843de86c90a411ef638f82150dd2144430045218bfe1482349d0f5220a183488745218f7a25142908001061a041405880af00ee01d4349913123021b5c43a884110e619744f0860d231521ce03b807100ea191431489d5048a165431b819b0b611a4e29080af003e06fc000830d020a02c439486930cba21cc31b89428d2702bc00f81bf0e521a4c8c548738d2601c403a86451286090c1228275033619e47a0886590862192349c07700ea192c3268693128d) (ReplayFast.packedGroup 6 0x474a95ec685054d4aee070913ea57313bc60a52ab83464792954c0dd14614a9e0f08aa4a147428c2635225a44a211a952c29b12060c9436582d90fce0b3a4c0c6ef13014a8636582d9059d4a7e2cb86c125c94a7614886c50e59499618a9264a53741a415652938fc64df2735c6b91cd527de07089f6a4c31be4185812124c14a4603c813ca517143c2c95285937616d290dc6c124350276022809ca4ff068c93dc291054d49e625f88f493030e2431986b9111621b44e38801108610cc10889808f0f152418587869f573eac37e526d860e38a2935d24b1a2d499e0d182aca4b718c492d52618a7a1a6c38d4e6d9cda1bf25afc30705360c9417f4b4196be18fc31e8b4096bf2d7c3208cdaa4b718d43198b3ca49b473410f524b89de038c89f523f808a025a91ed069055548d613a823ea46711b42c9513f919e44fa912c815098d488e18a833ea443066c153521f80f2091a90dc5dd0dad48563dc87bb102a1bf434484c4a42318f44be5203939a13128ffc6bb1861413e319904ea3fb0dd423a841aa3f70a6c19782fca3e30bf40b28128a3cf1e0c3ee51e58dde166431891dfa45216c28ebc0910485475636686b29c071be4701432186be0c828e4c46d093d470ea07846d08b946e68cb8caf09fe29ea8cbc4f909fa295a8cac0b50671464e2bd924d0da946462a8839d099d463e1868e28a31b1ad435b8bcea317097c104517f8046009410480b7281d451605980b5228945f61348165066d45be0848d6ea2cb13bc899c6372265458e14882aaa2c30384154515f8d7a1c7438d46d981c21b62552c6311549457637990518d7641428abc4c522ab205442351458412009ca07514382c645060678128a27f497c4f4c8750f66203c4f4513d8d22130a89dc4eb214d44e66b286daa26b17a433c51338bd226e2896c8750db53c0e42d886d10ea495478186d6a23f24e4a0751198d1a362a876c5970bb618dc83f509b90a2218c33b508fa4aa0ab283cc0e301c22812827c59b1b153ebe01482a31e8312dc3594f1f894a224c92d84c09d33396c43a4e918d5a03dc06c4e8d81ee12dc06c4e539d360d120d7c5f1035d393e00d81aa9c8317a48e94e298d7a3a42703c0b302f9380692686da9bf335bc9308d669beb193467d46738afa19cc1a24def892e145c2c94deb809211726f3c39908b9377674c91c09bb349541544da58d6a1ae45db4d9182b602e24fec0e101c627f26c5c6ef1c8135de27684ef1969348e12f828a987b21d436a4c0fa4ae0ab25f1c18f04ce08225e6c15b02f50ace23582b2938f1bbc31889c693d3130c4e6c691055127263798dd8938f166472049bd8c6e348a4dcd3450db526a63618b7a934b0b7474649a18c6e18bc5e649978bb6271a074c03b01d125f62ee9078918f1c3c4be47298c6e231a2f3c5e70e51261e0288fae8ac7118c2b148a58c6e22924c0c63121d925d6322909a9287054c4a148b38a8e22ca472c6bf11c925ce05f8c0e92cb098c7b8495f8616393a4a6c0bf1c51222612a8888910711a4441456582b21592440c02d11011e9e2a487a69217151461e490583224462200c461080124060b3904e91f315546d241c78a9a071a47ac6311e3d23c62ed8f4091c71524703448382c2120a28ec0bb0a3922ee03586f50dee01bc6c548b98dee1be409680250dea04ac05a940f02ca01ea416c5c3211d019e38e80669007107420d84ad06de133a3fec68d0a511e9e090853e8f0f048429e86b124811dde28484d08a4f01ac0368d6e886311fc13580b88637495c15442ef925a1e9c49688f90c5a01bc034806d0c8a0c6c37882ef120226e429381a30712087c3bb843285df24b4177831b08621bcc32288f9084601bc03485370f0e026c6c845278c8a18b4034806d120226e44ce81a31bde149a3bbc7af10050c6e49686bb0c5a1ddc49682ef0636265c47c862d17c624140ba862d125a23e4034806f0866149c32284230136261c47d838911aa036c456452780de01a431688f908660dfc4cb8be3120a1c5428384d086371aec316806b00d225dc29387a70c8a0c6c37e878b0f5e394c09c88c0863718b447c85270f4e191438a806f00d210c40b3831b11c610cc1bf89df0712133c4d847a7932e27a2293c9970aae23e435d862d00d601bc03487a70c8a26843fe886f110a1ffc92c8be30866149c482837f071226f445d911f13511ff6322806b00d201b437886f3137a25940908deb045a35da3d3c99713d225dc4cb855711f21aec316806b00de01a43d38e53139a1ff443788850ffe49645f184330a4e24141bf8389120223f4283911e8ffb18b437886f30862240409088f08f4f155c35d862d00d601bc3d387af0f56496437e89c90a4e10c44e28787824225b2218c06b00de01b46fc86191bd50bbe49687fd0f0e20b44cb862d00d601b42188975129a191414988f51bea0bba218c99711f21c54384862d00de01a44858be30862241424085931176191445c490b90061ffc3d789a49173265c47c87150e1218b4037806917c610cc21889050902164c28388b912aa23f44e487ab1ca51e1e47c86bb0e2a1c24316806b00de01a44af8787086610c424084870b2613ac28388b9121623544d68ddd02711e1e3c386450c5a238a47ac06900da23d44eb897292bf1e1c322899711f218b44828be311c7200c3d7895e8f0f)))) (q (q (ReplayFast.packedGroup 6 0x4ea28dbc5e927d646da5bac63f0d6e2dd48dac1a327512dd69c48b74906721144194ef38c7e1adc42d888523ca218c4278679041a4fba494c9290db5322647a8bc5897e0ab24e7c63f0c622d2a494d1d11251149629287b092470e241c38c9a819b21243cc91b480ff033403f8d16819b01fc35b925b16b218fc5e281a319124a9460c82911246273c68080cc939f1be4090854911c615c42b991fd0fe5248e03f925b178a32249528c1916b2068c31f89231a020a4435b80cc92473224952807f24b62f145ac81210616306414881a30c7e273c47189230ae602e415383270f6e0c043d581e104f6086a644d3e700fe496c6448b59178a0c2c68081a30c7e1adc43792e70f56306477991b6a4b701fc92d8af70b3218c437786b722c1496e0cf86b70bda47928b0c86f108a22924c0c84311e101fe03f8d2500fe260438f86bd0dde496c9ff8bd10d7621b44088d07150e424467b8e6d8aa64fca64ac29122c101fe9ff932b0d6e2604952940100fe4c445b58e6d185101fe38f8631192a18c435b886d24aa20449dd9403052201fc0d19332a80728ec8488c0ca7772d5453c8ced03464eeaa00c6b70e3e2f6c5808bc1146218c464a8bb909e2067c99191e5070e176442e8ba0a7ff260438f86bd061604842a484b311d615048fe84430295496e316894524b54ca60d19328917b17b445e53fba0d222929f9c50b1c794d6e2fe885ca66706845804981a7ce4cac9ad8981191a2d04999530f870e332a64ac6c90d6e154c285930f0dca0dfc2ec92d293034d6c9f38c9527e61adc5a0932b13022d145b583fb113a0dfc1c4933d169d260635b8b41265609f44c08ce9091217b473749818d6e4cac5a0886f108a166445286b726562eac1fd889d13020dfc99e8bb8a7e74f9c9ad8c9516824fca64acb410d6e4cac63b8b2d190e32541fd889d13020dfc99e8c80a7f3122475e535ba7ce4cac9b3935b191a4cce5b18bd104fa4cca9fbc4f101c221b4913881122793bce0f0829b05fa0c5477953db85024f6a9f8c5110dd54f6e2f68678a7870fdc13e86b70dfa1ebc1108079236e21bc42288f50c1a0dfc9ed93c2a6b74fc435b936727ce4cac9f993f7143e2c04436881126b62cdc3eb9091169d4fde9f3936727e24fd635b932b25254fce35b932b25262d529bec7dd26f94fc635b8b2d192a2e542f692aaa0d703f483553ef8b3218429f6cc8d25262d8a9f5d3e512514fa63268bd6a7cf238c2b9817c9f831be47e09308a5a71bbc96953e58f5e21229f1c6f10dde2d429f0c29103464f7e4dd89288217042c33e53dd90ca19f2681c6f10dde340a9edc48108a94d6e245935aa7b30e1c2f584a525a93a6e1a08e9b05514f5e6818b510b6e210c3d445bd8b361b1432681b30b79124624880b8a7ab068c066528596a2068c9424b9d87f610b259acbf3166a39b45ce52b581c24ad29e9ce5b0fe20f3a953c3fb0712417478f8813021221549539240a7a312247374b23833e2c8a9e7c6b723c94f361c4905d22aa16da9e5c4e908f615d29e4c2910ee54b2637792c8a78f13d45cd5293a5261bf29e2c27b0cf14f0e13e867a8a4b496429253ada75a4f06023814aa77f0b0417e4e7da48239f417f53bd84fa19e29ddc0e105594ee63778d2ca76f11dc20d53b58dde216a848c0e121214ad614892268027060c009879f25694db60c4936ca76313dc95d53afa64a306a5bacf0916e944663ff88128a471bbc992443387f610b421985790422446429153ad8132052a9a6c3252699340637886ef1a014cae377932aa753376c3dd82a70d161a1461853a58d160a9a9d1c4ef09e613dc52a53a199e213e4653505380e201dc0589052a73f01cc9c05399a6ea0bf29cbc19903f202e29cac073003e4c229c9c6c30d82309a9c8c48909162e5a9c4c6f10dde2ef29c2c4890ced4e0e185817d02be0bfa4dcc6b513714e0617f830100ea4dd29bfc07300ea0c029bdc0ad02f94de6185937500520474984537585420a8c0144ebb80de3aea913c6bb244d4dce13e8b68a6df1bc43778d0a9bb721fc6ed51c3a386116a9b6c25f04054dae442925923894d9e3179310a6bb1f5c24f535b89f63af24e6c9cd0a494d5e317863b16a12d063178b40a69b1b44894534989d613429a0c19d054d4cfe08491c4a67b154c987c4ab261d4cee3ef83448f5309f418587a90fbe46dc0f0922305f94cce35d9320a65b038c09b532b8de23432994c6bb10de1eac10f807902954c9e0ce927aa64b1b0c8ff53238de24b0a990c85b0fba0d1298fc6c3185137666ec867f0d1642ca98dd1d310ea1a3c5675319834617a431d8f3b149a4c5634289ba9cdb068c736531383420ab2988cb6b0c7e3492980c1a326014c3e28584c891af495446b530d83464b9a984d24105fe09a41014dd98d6a3762983c6b51e12308a981c6b51861372e35a8dcaa4bf1abc17e4e679cce497a980c86d10864bfe97d85b486370a4406d831b027506be58986c3035d37668ff886d0d0a376297dc37f099d4be684182aca5ef0a6c19682fca5df151425692eb8092133a973c6bb1cd94b9635d885aa5c7068470952e18c623cbc46952db8c7e216a96ac8d31133226442352d3a452234a968c0e109854af63dd92bca59f13b41c384c0928b1be44a252cb80920e92964c63511154b0e2528e6aa5830e2472d52bf833e) (q (ReplayFast.packedGroup 6 0x11541bf88d3108e210c40a905d171a2dd45aa4b8d96462e3452580e11ffd2dd613d933a96a34e5417f930924820b040cb9396966b1adc7358387166924364868c8296173b1c03e48db80fa143c46d8c7d169609f414681a7033e436246dc07d0e3a1b2428786e50bb22c2a0fcc07d02e2069c287871d0616153c37c915f0d7a4e546f7859311b601942498be7088e0cb417e81f900964a949bc4b0b969e1adc0cf91e495eb0e1c4dd4a2d9a1e4a9c6754a13833e2bca4e7cb6d192e4ee493c86b700fa153c13e84091a1e4b2442d88250fba148c08485292786068c5ee440980fa0c2c09082ff248209a40b88408921b2d449b393d703462ef2419cea9100d200e363871d0a2e17f4372440986164e5403e80b9081215a43d347e7870e327a291c30b24460bfa264cc93191e176c3268ef28927124c05c41af8aa6132a03fc90d238901f603e8d1700fa34943f38553199e01fc14d883280ff148c401855326ce0c2c9ca807f00fa1be40d78903095623940cb89cf09d6465c264839307364de24e7c6ef0d6a2f445b186fd1862067495e41af8a46154c9b3807f0dde01f4255883309fa28d40d78a2a906701f4419807e8a4701fc03e852317a233dc95d8a8690671bbc5b18635260d200e03f807d10061bbc419487189fa2a1a419c6b527d91f9e03f807d0fce200e31a8b628fcf148c35a8bd116c606749d4452389de13f453341af96ea4c9203fc07d00fe349a03ec1af1a3201f435887e70aa62dd429147e790061f9c0d7807d053620cc3f38871035e2bd2419c6310dde32249868c029007273c43847e790e206bc03e829b0fce18c437793ae8fcf284c43841af80fa1ac4419855316ea01f40d7883310062c2c3f3829b051e4d9c35b8ddb0f760a9c0d193e314591f9e2a986b106160484716854108ee1f9a585c8031066154c0d7807d0d6201fc93c8b6927724bfa419c1af10e220cc2778cfc906701f414d81af100620cc5b5932b0c7e4c34614483380fa06bc43886b11c5a155c14d931f1ccd200e5ed81af80fa0a6c35888331a022c2c40185990c6206ba585cd01106601f414d852309de2d3c31886ef261a3032291cd01106601f414d828f1616148c5894b0b8c621bbc5854a1380fa0a6c5094d019066273e03e829b16022dec36189ce8a4718c42914b7589d6132a509c6310dde1adc5094b598dde0a3c585c6b727a920ce419887100fa1ac403f8b6d1007154c401483380fe2f72401c5990c621bbc35b93008fcf154c267814b087e200a03ec07d16ba2c2c03e883316ea12ac3f38d010aa64d9c97f4b0b96ea154c419807d16163f046808b590c7e357285cc6ef26d53f0603e8b5d16ea12ac31886ef1066154c97f4f09a62a16c26aec4ab25fd167e36686b30b3e42e25bac07d1a3221c4419807d16e9322631886ef0d6e068c4369255108632225bac6310dde1adc6788b5d10da495442191d096171afc18584ad02423f043688b0a96232dd45854af5968e13dc50a48f5872a133a419c07d179110ce0248d5c80fb01f48b28af509fa2a2a03ed16515ea13f421988330de201f42a98a1f0c6213ac35b81a310da210c95f88f4945b4c945884a238c7e4bfa4e7c5990c62273a219d16515ea13f45038a2d0b3218c48b28af509fa13e427588330de21adc03e85530956288426492c90fae0dfc400882510da288c42184330b692bd641986f122ca289e35b913294273c245bd483380fa154c6678a130fce3434513936722ca16640d085f1106616c2513ca1326ce1f9c8b28af5177a289c27e91b494270c2c03e84ab14261b4435f8fc102424cac8db855326ae4bfc5aa51b7861612ac36886bf1f8204845e04b758616048447182ff0ae615c41968f1096170c2c09091b711c5284e8b2807d16ea496c9ab928527c62c2c50986c309fa47fa942d25b0956154c97f84cf0d0e1a2c377837f250926ee4dd88f496eb01f48b28b7524b70c2c92d4b7595ea289c27e8b74a2cb01fc438931122c94bfe35b92fea6231bc4255855324f21adc9888bdca5ff068c97f886ca62321b40d092ff90864954153868f25fd4afe1bf84d0a2cb21c42a9807f0d6e45943f38bbf16a6342c0d18e3d0a1232ac2f991e4a2cb4afc0d388710aa601fc16e84ab1c7a4e0c2678509024235446558a7722ca016478d52bf90e21afc03f830b09561b447e081211a1d496e4858121236f15cc73e516583422efa667c4eb1c79271e2848e3c92530124667407d90e21ad44e3916500fa4cac4948d0d17b621b44089091151524a627791b70be24ccc49451b789de46d62f4819f125101f603e87e786164e543f351658c624c424e3c9c710e1273e2f892be80fb21c435a807d265645944e3c6b5169e33f45dc85f1255501f643886b5139e13bc03e8b6b262246d45ed407d90e2273c277830b024249040f086b50dde18c44e383f70f4e155c03e49cf8616048492081e119022d3c67e89cf1772068c8db487180fe349c03f8d1b00fe496c5b647e78242490443893090fce0c2c0909241032e0bfc19488e30ae24e5a92dd25b00fe49e414786b727724f545ee525ba4b601fc93c93290d6e4ee45ee8d0f10da20448488a8ca65349e49dc830b0242152492081e126522f7293fcbdd24fe30aa9c4c15f1cf94a9625a8e9ea4f318fc3188b68a4b701fc67f51d18d6e18fc0d1926724f2) (ReplayFast.packedGroup 6 0x20aa99dc6f50c8638a295ec599108a215495e85b0a137426c3075329887a127228bc71d0a2e1b92992c1fd03de01f296ec15b00e64b7298cc15b024d3fe60a48ff8a62b191c1465313a55e1fd2988c73703854c362e58318a613055c80b420580ea099c05c4197840a08040cb8622a60f033c480530188da10f404d8097003601144ba841a8ebb00bc3ae434b86ae0d2c38d40eb8c3e03aa97fc46d087a025c00d8418a193151486452e78b3a378244ec63911394b6e09086b105fd4b5692b8136a593038c7fd52c389fa4972733c4ef1ccd3b4676886d6a57b4af40cd81e1047d36a61848da8a57f37840fb925e9bc319146f04def8a9a37ba943c6c9250d2bf60498afc91b718c446d4af58a922bd295ec63127dd234e31888d292eb0c244ba48b38c8622ca95dc3db1e9924be2a1892ea31b1aec8c64d0b8df2342a870c6b526b126de06e90e088af072c4db445588ae1c5422a52ab878200cc02d4d9580d63652953ce53268d4a9635b92da9fcb1adc7f25299850602e2947c62d10d94a1e28786e4a50b038c9a3527fa4d249e692b934694d729ac36b525d81b642ca92dc4a501ba130c92e9268a457091c12282830411488e6978286a3cb01c403b845aa3a301cc03b8540866b03dc19a51b781ee0b4a618cbbf186146d63588e4a9baf0c2c0398075015a02bc6eb939e94ef152453b5197894a131253bca770a8214d40b380b8a2cb107c03d516182b649ba899c029023a4e02072c6d101c9330e27e8cc28437078c10d511f828224be2b38e04821f34d4087892ea11f1bcc3778c649fff1bc43798c569e831b347a04fc180e601d49204da580ee36927a5c16d05fd356669a807b1ab22f7a779c2e5059d3b1618b8b7a91c312cc4704e418fe614fa697c25f04ca189213bc27703bd043e947810f041e34ba4b9c03912e5376e5af82e09b9b05949374da586de00a2134c2690411356637a92871ab1357630681e69a17009c01186f724de4a6405a8d01a82201ea673c37b0831333e7aa914d039e442265ec6bb1b49324e13681c0991f11ec1dc4c898a9212ec08f8c89276e1502644c54914ee14f420d811f245d046e08d853c99071b3c5df86b296b306746fc498596b23c6c4c290bc98fb06740ee4c6d833a359a618c6d11e812efe14e8c3089ab13543594b59977e2d62618c29f005111c62388498981709bc0e04c0385ca0ac25f7d10921c6072c7aa4bc5823e15025dfc1d503923caa5decf5722a2073c8864b918da212dc14f86b2971b2dd49d193a08433024c10c49c98d7627225baccc119fe13b468d4b65862e29125acd0f9130a3cfa585c54f22bd0cde0af83368f531ea487c81d31e7d2bf62aa832294ef152429d48678dc645d23d4c1d103b63caa394c28110cd13261938dcc8813191437a854f11bd07e603e817514ee4d9c26487a903f22d2c204932b0d6e2bf443692551436038498941f983f21ea45858cfd17b6068c98c84bf0e512c2e03e81f90992102499593670da21ea467e8b0b26ce2d62585c4eb0d6e2e4464981a30e3a1b942ec89cf90da48ac92a8bc48f534d9c0fc87a916622c2c2cc85e91772068c720868527bd1ea62cc84c926ce07e4204932b0d6e01f44e787a90da213ac38e86e50bb21adc99991e4939f07e426493670da21024995807d139e325c20493f496b31adc94949cf89d61adc38e86e50bb24aac9498b9488130a6c20444c994ee273c0fc84c916632d3c27b8a1e8993273c0fc936709922cc25a8ca2509fe2e62598ccfd09ee2a2a264c4c9161713dc6448a30899317a42644a0d961613cc27b8a0c96172cc427f8a10939f4d9c5858b6d27721adc4e74b4188761c6a59ac6cd0bad2c467a582a6945b07845164af58242150253bc91500f907e603e891503f128b61fb8612921b2d940d18bd491b7166430741f991b607e49958a2691b7236c03e48e38dde33f23f3c3890fcd07e60fc88e300fa236c9b7927905361adc4868a2d1a1e12944458815098603845464a2da6de49e435b8aff139f1bf43dd927e921b4dbc93c8b4d176e4c3460548e380fa0c2c2a786f922be18b414d86a511b6238c0ba932b121a273c67e48e380fa0a6c28788db0616153c37c915f0c5a05d438e86a50dca1764147890d145a29dc47184a516b24b541c38b3691c7238c5aa4a779782129496a8387174128b62ec8bb903424f7a4e7cd0d094a2cd2486c71d0a2e3b12471c1a315ea068c37792e717dd13265dc93e1181907e635b807d03f2132446d88e326de24346738d0b071241744088b4110d924360fc84c911c601f446d830b1459238e0fc84c919fd236e2b388e2899301f42a7830b0df219248af41f983f21324291c17500f913269dc92790d6e01f45888cff0992324c685885b110a4c8c3ee925906fe0e1c65e849711b64dcc29148db8a9e042444983f7027e1152264c599277249e435b84c90f53458457f44c9962233fc9dc927909921ea425289ce8f5333fc5888bbf03462efc53b87a901c2423a264c8db0762132246dcc8527b231b20fcc07d02ea2c4499588db16162dd40fc807d00ce069c38e86c90a1e1b942ec86f90616153c9b386bd0b2605c42b68b51223e04fc22a837f258624325bac07d00ce069c38e86c90a1e1b942ec93670d7a2dd40fcc07d0b0e07e25bac07d0a9e0c2c37c859302e215b488f8b51027e))) (q (ReplayFast.packedGroup 6 0x3b5e76b81d3039a3c6a76bd0bd03b23caa76ac30302ca0bf25decbbd1dc23b5c0e88ed49dc3074c0ed8fb2977b3f0c7dc8ee08f531ea45de5011a0f24aa45544f17833625d2720c5751c8202e24c8c9911e2e3be40e790109e5303540934f17a84607447744995932a3ca485d8f17132a3ca485d8f18a8973034628831719015126364850b0dc93ca64ca81d703b207347944f1783a23c5aa23c6f3187542e631990b8a3ab12ac8ea5445891215f2a1dc0e3244d260e06d8dd892b718b4439905887ff260c1ff495392b6254c1fd8966a85701c403a8d809c831bdc05880ad00ee01cc720542383a6076c801540d8422083c7fa51db860e3f02858c64510e5148632391da87ff0ffc29085d9015a4a1c0be45218bb2278c858810505d61482858c0ad015e17644f1807500e64f8c85886a5069e085285dc1d303b6076485d53e585363f02780c07500e60a6c1814ea79d4e3c029f1c07500e64e029d1c07500e60c241805381860e0c02971ce731ad611628a0c6ef0c66216a3eac02509721f549d1853aa26b0c2411282632482059405c4fdf8be2503279dc3091e7607cc9cc4f3b805204949c04ddb83ee0c246e9c097048936ce7e8882d0c49355e1c488d29aa718dc89a4d4b8c7e08849f285b49a7734ec5db49f19466038c4f84d438bd217845e54d3f82be392a69dc3891751231e34e8713003e01d400a80711f82231c0004d33959e1a3c2d947318c7a1cc25e3c6bd0c0a3a4a5e1c1a115c52eb63618fdf24f52df621f87d095ef2f3c0cf8afe953f2f0c0cf8af6915f01246d983a4913f06840ce8b568a0318dc79d44358c7a10d445785b6892b1a3c153431d87b6181206fc50100b5020e27594452846020c27b84fd113e1c4c35f870f01be4a3499b8065063a2a7c5be88fb285a12540bb80b7175a4a641234bad8d7e196c06d8a1296fb019435e817505ca2dd61f18e92953f1afc67781a1175d0c76a1d806481bf5114a11808309ee13f408186bd0d7e354c17280df02ea33c2127c12116bd037ea119445020635a407f8d3b1aa613ac04184f709fe13f438887070d7e037c18e80db175e093c5cc431d8e221c1c35f8acd157e093e1ed859281bf057435e82e50d7e037c54f8baf0ace2eb48a08ddb1a7e04345be40df8d7e036c56a4083820603fc35e86bf28564b8c5e38b75176e037c6e9833d0d7e1af45db8cf503421c4ca1d8d531a860b841a7835f055e355c041813f271e34fc9f18d4a8107353c12786bf0d7a2edc67a81a11a86069c10581310e221c4c387814b1a66090c08480bd03c2020c6fc87450f9e0c72a1dd33707c638926e9c6bd05ca4e546e952e38d7a1afc0ba944705ca12fc6a98bb719ea4cdc971542ba87650aaa23c6bd02ea0b947498e8505aa354aa22d423288a1af451786bf14da12fc54293a5834248b631b85b710921eec9d2922ca88b28c4a118a8703425102a21c64b1bc1510631b8730a87f10f4236849aa82f18fca0b543d83ee240a34dc6950d3615cc07c84e8892b1c443838495017150ee35e84f701c20374553543988921f42a1bd2fd010950d60aa9016a867165c83f543181864aaa969c63125a529ae3618a6a9aef50b44b74d1599ea35dc68a4caf89e650c2651ccaf1aee328aa18c4f919dd50be0218d8c978f1af427880e1178d50b634a869b02c2057427444958ada1252a15c6bd0d7e2edc53680db15a550a656980e1154d227e38887130d7e1d5c44f54278bb633e2a11c5ed28461af42fb8bcf01c22a12a12c6bd1a3d508e35e86bf0bda17dc67a54218d9e0b5aa0fcb35283b0ec430253438c8a16743124c7da68631f2a0dc84b0f61506618b91bd067e078491a52bd84ea4af23a8c6bf06221d42a0bc1a30e61219e433919ea82b396c61e541383e60c0a53ac01914e950360d08730a8171bc443654098782456a618cc310051015623f8054a7bb4f742db50ff88221e9a7a5c1671e95431e2598ce6932b431c4ca8f24a18f431c0e781cb21b9431e86381d521fd2f4e57d8b8103c62f4aa03c027003e00641859398a80b1afc37b85450e35500e2a1854f0251500638a871904854ffe01f809895db2c640d08aeca7eb34041b7807aa7e31b0c46553ef8c8a07dc18082fd0d5e03544808628a3e711fc8f953ed8aa6133a9f5c07504d64cc29f3c26b04114f8e0f0810905d20c0462753e1a7c243948a881c922194f869f081d7039a43e29f0d0cf03a242f29efc55109a14f6635c885a9a3f17dc68f53d7833a067c5e74ed19da219f2575caeb16f206745874aeb8342067c5754d1f8bda179468f4fb9839e3ee29eac02d010507ee32b81fb0c494f0e7e382008063059417c8030a777146c09445018e82206c28053af805a016a9d0c01727410bb614a82eca747059c09353a1804a0e8a3a6c7ef0e994e7e188864516154e5e1f9849f12c21284236845a84cf063c13381bea72b05740be538386de4eda9bcc4110fa94c6e13781c4a46715a4919853aa6070c1c29e854108ee0dbc26493809e1313dc98147318e621a047844731a6361b5a0d6c0490e6206b29b9c5ed16794a1e38e9286a6df1b249f8536b81ba131a7f6c5e90c6e1adc7f686810cfe477a1bec6ad0a7a15041be93b6a6b311dc20c53578d621a94274482b905628542778a10968f2d345ad84f1143920ae27e84f7168d15762ae81132566) (q (ReplayFast.packedGroup 6 0x1d047c4805b000606d2076c0091f36135c07780f1246e3b343a081cd039e3e22004d47b004a029c1dc85b9096e03bc7c1824d018e35cc6b8815708c64b5c03580091f0a3e2406a85d4814f03bc07692370e82519c76980a71f1203d47c6947d037e3e5c0e68ecd07be06a20e6d47d2556076c7c9930d1f3906fe1ec83db07a23b347ce93b31f2503d60119475009e09840df40a7a8ce3b4c07692370e82073c07a8f8d014e013a07ac0ef03a63e741ef83db07aa3b34a418f9681db03bc7c180ed02ae3e6ca338ed301e303bc7c180c709ae3b3407840ed81de3e0c06380f4809f03bc7c1804f049a031c01281cd04ca0984131825f1f3e3e247c88f8b02aa01b43bd92e928f63e5c12583d907b63e742dd89310e660f743b68ed31d9a03b2125c3b90b72249494b8930839b0074a3a80b8837f4b7c12c8f9e8353076c7ce40ef849a031c0128d731ae2033c06880d31f0a01ac07781a9037e3e7c132827104d609bc7c68f911f163e24a3e82e900a213947cd82c51f2a250c23392ac837f03bc06980d11ae635c40df8f8d04c23e2412581cd1da6074c9188f9c849703bc0df8f8d04c23e2402881a9019e3e14035824d04961e849c5947b1f2e098c7c8825f1f160ba40688305016e00941dc83db1f3a16ec631424b819e3e1407781bf1f1a098c7c8825f1f160ba41308f89030a06a405b824d018e009497992b303d6045c303860d0a36503c7ca41bf81a603440118d731ae248247c485d501ee070a0d4c0cf1f0a054ca2940ef803a51d405c81bf1f120ae41258f8b030a117c0d48f9100a2033c7c2806b049a031c23d847508fa3e6c7ca8f9f02a6147c306875901de1a5c173888328b63b4c0e78f8f1bfa3e3215cd47b0405092e0d48f9104963e3c1618dac849711d40678f8500d6093422f81bf1f12014415c92c5018e008c7ca824b04120b9c4a1840484973e5422f806b049a01443ac86970c0e092c28f840588f63e6a125c45f004a005c203840506d6108c7c983a307ae0f54a3b8ed2835306a423e81a901a603446b98d71049619840d442c5900a2a520d4c01d28ea06a4a3d80b9040711bc7cb41a99f3e033c7c28151037e3e24028806b049a06a43d082b9105e033c7c28151004a0074a3a84e509ba3e6c7cc85650ac6146c28f8f971f2a35ac24891f483531b347cf80cf1f0a054418a81bf1f12014406980d1002e008c6b98d710d6616741018f8b060a061417482c51112082c0d48f87033e317a3d0c0d1019e11ac9248f9a858b01ac12680c70f424bcc962938b022e11a428d92471f29080e1048963040506fe16281be8bab173c2ea86b2837f008c0df424d849a092401181bf049a20f47cf825d28b920f61268249004609662e981c0849b3e2412c8f91049a3e3400e89651f12096c23e8f9e900b11e430d8fb68ab305646d682c31f21136e0ab815302b23e0c7c28aa31f210646026857908c651ec41e8805110e521c21191f50a3615620c7cd731ae24aa47cd81910326136c7cc85791f3e063c7c5825700da1194a3d8027003243441dc930d07760f8c7c98ed3009a201c75c84b30e6e139c7c18ecd02ae49f4955480788ca12047ca903d290e18341b58806a1a33e7c23a83ad0c5651bc1e490d0a5bf11942348f9725be3e52a44c46504ba4ba2521cf9102b2290c7cd498780a23e2c0368f910e761cfc41e89871f363e3c521cf9102aa3e0c0a88f85019e51d46d6835f14860afc0be814105fa159c9375487a8f612047ca903d08c2123a998c2652661357612b8d5ca90b3e347ce866b1f3d520e9558f92a8f7030ca3d547783a63e72a3ad47b28ee3e2405981cf28e952067e382088c3f167430f85d6a8ff10dc24d547d818251eea338ed2a8bb51747c854798b960702a3bd46701663b4ca3b92771f0e07547c69479051551dea3b85cb1f3951e67698f8f03aa0d7c7c654779da602cc0ed94759f1e47e47c6547384460a1aa38c46106d6100aa33d4511f3a519c7cf80650cd20f747cb5467a8a23e740058f8d00ca0f7433a8f968e4b0f84032400b84ca519a004c00900161c92902cf9f016e119423584691f2e3e6c7ca83b5076248142ce8ecb0ace127a902c3b1248e159c902546f80c23b4aa36c0fb1f050956036825525d13a861b98ea0a8d70984a3354698cda3e5aa33c28b28cb0d7c7c75463802e017aa30c6751f190b161628f8ea8bf12cca07545d85823e3aa2dc36b1f2651661eb8062a8af19ac7ce520983a207240e78f9d1f0e3b4c33692091f2d515629b9246a8a713947cd4aa395463e3a6d6c7271f0a05446d68f90839b51447ce81cd266e3e1aa28c3e300c9513e1ea909e98a71bbc6294b458c7e18f45a2544d990230d4643925b157933be27b84fd19dd309e6488c63062e309aa11cc23191a0c5c62f44db89b6134c35952a989be138c39b4b6594762d945274e1da382308a70cce1d1c3210ac6bd4ed586123b525c9cc7f1576038c5c94b4790562d1a579d01114dd2a5627386b2951f2efc7254a118da213a24f7c9ef14222a540708a8e9423036c06e8af293df28444f780e3140d046e2a4811a98a71bc43798c52a17715542294f0b9e1640da81ed03d207210a47cb503d885610947ca4fb981c22e92754c0bb2079201e4038ea90805269635e89a49f670b947254f1b8d7a0b747494ee19dae439488681cb1ead) (ReplayFast.packedGroup 6 0x3e361ef909e9f17154c3bb42218f560882479cdcb0daa1a1c4794f898bfa0baa0ddc639270906660dd81989f0f1ae480f4f858502042a701c6471c053e0e24d85929ee30e7c1d2804724313ae62d890691d713d76687810d15d134b6695864d1a5929de239849e823729dc20a80b90ae6046a769c59d0b420822766c6290c4609ac33044998b1a12622dec5e50b793ae614982aa9c67068494d88a485a30b44169826d0369183e140915080ff0fec03f860e9c47142c9314dfd8c724fe26eac6b91c4536de32189449b5b1b0c6b9c6b52695273e0d086370d72273a6b8c1a1162132e62598e348e9b00e41c5874d01092c4635d886f0dfa21143dd8b10981718fc0d188410f662c4624a85b095470b14356937895431aec9fb4a958bd617a46604a4385262c424c3c5c72635250e7b184271ec124960d2907691ef0e245cc48eb8e4223aa3aec0cb0eb92226022814a910721b434385ae90cb19148c7483d8c7a18cc69248319c6649a2417c15b025120b60d085f125f1201e05b826504be3b2a2f1c5e3197115ae2b5811a900b190c6ea47f589de372a3dac5a505891e8632281f7061209123c8c6bb23c11e365af8903064a033c7e882d68ef70e24840476d8d0e474a3acc70b08b91cce06d92a68e5f1a0c33f8e228d2f1a143408d07178217460d093fb054d0ba68b8913105d242822e4c6371fbd16ee02c8f568acb03740708aa08ac711b421e841c8ab301dc23b8f5c849b09347e18fb1041a3efa26dc4972419135681680fd1ea5117e605862488431af4365871f13c6498c95082d106ce20b426a440782b605e2202c6370bb6165c33b88650b5d100e148925c873b1904040924c86f31ed4993433b8c8a07dc3144331805216940ff82c588223842161c02909620e549f642b98c86191c03e42878aa6023c1ce845a8433191c10c426f8d5e1a84167425984e23dc2126c24d2256084486e424d842e083c866424b88aa191c923854708b9080e0238da4837f196433084790c510646038830b032106a61128f508323023c89940f58816002e32187748007000c0058f8928ce073c76940ef88da080a005c003001609bc7cf94690016000c077826f1f3e19ac1ed8f9c81df002c1378f9f0006515c0018d731ae2172c6b5837901de444c07289051f1d03bea338ed303aa3e1a019c1871d45002e0058f9728ea11bc05c802107fe3e742e583db1ad5002e0018275006651847ce40039f1a06fc7ce800b1f2e000c7c482610067172c077400380163e5c7c6947501ea000c23284611f3e3e5413280770171000e0d480f503223e2c129806d28ce3b4c7c7800b1f2e51ec7c68033009a51d4974872f12620abc0018f9f04ca02a405c8105069a4f8a001cf8d006606447c5825300163e5ca3d94671da601340d4806d25d21cbc49882af01ea000ca3a824b1f2a01dc05c82631f220ad4a36424b9f1a00cc0c88f8b04a6002c7cb947b28ce3b4c02681a900da1d643ec860d0ca506a60c88f8f1f1a49d452140f583223e2c0c2825328ce3b4c7c7800b1f2e51ec7c6804d016e117c23d847508fa3e6c7ca8f9f01ea15640ab8f8281eb01b49a792af01e90646a338ed3039606a2005cf8d28ea06fc7ce846f04963e240c88e151f1606141ed849f009e002c7cf92bb00660a2c146931504c6082c7c8824d0f1a1e44979882f1aba22247ca8f851ce63e7c2e093431d72515428d85651f35093614694671da635cc0e589311f0e0abc1178f8f22be0b72125c2610b9623da0c8c1bf1f3a11bc1ed800b1f3e51d470a8f8b04ae013c95d84230066064421d84471f2a3e4c234860d06d6100c3fa88310ca5080e1f3947e832335cc6b883591f1d00ce0df8f9d0b7218041dd82031f1206fc7ce946501523e7c12d947507b60f7c1ea8f971f26092c70a80331f163e6c0368190806751d470a8f8b28ce3b4c0198f9728f6080c7c48465049a01dc05c84e504c63b344c3805a849b3e5ca3a88070aee05f2125c47b08ea3e6c7ca806f03230f547c983df1f320eeca338ed309b60642101c5b928ea098447b826101de080a0e6c265084106fea338ed303a651ac7c441b58e6e07020d4cf8d1f0e063e12f947281eb0a1c1058d5c81e30fcc03240ef81de11f47cf80f10cd23e72078c18f28f103bea3a88f68017002c7c68f9d08e651d4a338ed3039e3e2413785c711ed03b61b6944e814f0a2c1ac8647050d013e24d854d093d002629b91e8800703bc7c1800301da3e247c782b51f22029c76982af28ea03c40048f8d069a0ce2004c0ef1f06000c7c782b51f220d3c00480f50b9a17440538ed301de3e0c00182b51f2203c41578025002e007401194751ae635c402740f5814e3b4c0778f8300060ad47c880f11f3e19ac7ce80090b92170400182af004a005c00e802328ea35cc6b88faf067503c613181cf1f1903b60048003055e008c2e985cb26d25212053c0090762518a027cfaf0661002600182af01de3e0c7c780091f120ad46db8f908013008c0e1400381de3e0c12680c70006117c23d847508de3e6c7ca8f9702ae01bca3d92d68007005c053946f00063e3401280a70772073c7c485cb0351000e0018f97004a029c1dc801d28ea013c4b793311c2a4812001c025014e0ee42dc80ef049a51ec0048f9b09ae3e64a338ed301da03c476683c91f1a1db491b80f50e66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29264e78309147e0c3407c833305ba409a51fc309062224544f94a3d81f20c24188872f147a2fa219fc671067d28f66098aad16f649fc48a8a3e8f030a543d987c505520bb408689150f01273e07c830d1d8d209677781011fb91e0667680e31781120e31c8e0486c307047e88261047903e6412836109d61cbc188830d090624543c080f90aae273c5028ad509ee2ba24e7c9cf14f229bc5588a30939f273c27b8d0f155e2f724e7cbb9151e33b23c0c311140503e60bb80f902be4d5c7d947338c722eaa241c9150e5e0c4438687050e261c64186836109d6120c2ab88250a4a1ccc5dc8aa917824044140926923ce0d12399c73315e6281453c8ab114dd1cce94385d90de61e0439989cf15c51cce14087328f0333b43c08ad4904b1cbc1848361104a3ffc94389150bb22e1c62889cf18bd120e2c98483243a4d5c0bb815f157527363578e90936f18dc31c8c3e904b47841b084eb104a15bc07c93571a7d209618889cc8a4b2454397830d104a31e45c586f10a4a4a1c2ec8c7b106318dc6b8452586120c34412872f18f20c4455c8b8b06c213ac29287190e1a164c63f883118d213fc5244831985e1aec378849718e218e441880db149120961b084eb0a4a1c6438685930e5e0c44184830d0e261c141058a4b14da05dc05a815d02be4d5c90b8a3d157626dc24b8824936f2adc08689b71f660b7c7f54abb8d924a1c033876907b635ac2e5942105b528f651e84f709ea482c55d8c2c955f04340718aae904b0ec48fa86f10d721c5c76690e711161e244128c35157a04349968893184e2f6a525c7190e1a13ac2c98a4b09ee13d46428c6b15770f6c94345258e5e0c44184830d0aae321c2928c2f17162ae45248781821a036c3c04525957a12948088c35172a04342924ab7957613cc55b4ab1821a1294292c525268d2a3e08687808abf02bc5df855e93e727cc5c34a3f96f627ee55680e3181915960248d9e8abf1b4495b8a8e86c32ac42b285770e5e0c44184830d0e321c14386871715b2318c536859302ee05340ae815f26ae485c4fd80db147e51347f790331fc6411c1b08c5718a2147c7e9913f2076205c63391f5248e103c97f87bb0d924a1c6f792e31ff6172c16b8be886c30c5c08687d306c2157a4fdca79148a04348528b6511ca27ec5374c63862215bc4e6c7190e261c1438b90868f0304dc3c2878124aa49644e64a2f821a036c5174ad986221c6438987050e2e2b642b7908695b32ac42b2872f06220c24186870514da05dc0ae815f26ae485c5ca8bc114622e1c92d810d177242944728ec495630c44554830906221cbc56c8ab513f6245456a4a3f895647bc74349fba02226322b2c5070a1e1cbc18883090aca27ec51f80e3227e2a34633925b1a1d28fe92e8c5124fe33b24fdcbb9170e2f0492d8a308acb0c44554850f0622141c39783090aca2b5234bc5f51371159651f8ad713f62ac434b85651e3928fe6318a3f1565318e4c68c6310d126364c68fd298c741e489f4c2787f62e22536c3110e321c4c382871702b6421a397d24d122a0c443978a038faa2bcc06e80db17711f565028aa901c22b52397ca03249a1f5427592050612245465e92090e5e3764518472f922a37645c38bb90de61cbc7844a2fa5aa4d1a501c311240a0c24926891524124142434c8692852037406d8bb690d329b450180e3145d1f5638687190612493448a8311125e11440848567014a0c34902920909661c5c3ea84e91422164c90b91fd0d9a4b7498c81f11a5e005c04b823d0336414493c929f17ae318c6138868a4f3508c5e8886918bd3b167628b86a4eb1bcc18b8bd8a0a32ba45ee8c6719fe1bcc828526b8502325a930c31705d948161888309249a1b24259892f0ace143c902525d81b62bca828c0e320a1330e27b8cc2a49b0c44186817ea4130c349048567062205fa924d249193613c4528524989da13d452f523387f21172915c6010dcd45c68b88bd0a42b18c467452098e3218e4259853b241218dc3178d24a4131044702c63719bd2abe93c932c947f44fc4f9ca3f155e03844f94a3f81c6036c51f47d58faa02942b38593092e3812902c45109d1478618682e4a3af18dc3178a82a3ab18dc5304e0589663814228888ea19b159c7c1d0cd1f0545c667b926b15c544ce352869d0d561ac4a404be38d5e1a9435586b11f8e2f8c9f385d6a25718ec9de511f8c7a4b027c8cdb71f211e3614f878ca1bb1afc8ea47d5881a1f52868c30927dd086e31a821aa19b150c9194c8980463222850c54f223d12661ec8498a13f1094a3848658dea219247ac55111e9043e958810e83f716840fd50778dea4e7a834c0bb275d407e236932881d711e40754dd781fe4c22010c0211bad37be38e8dee9c171514705416382c64a027e1c30b22653efe186922a9f631aec9d44f9f8d724852644c01719113e7631e93cc93af18fc4eb4d598df235626ebc0151bad238637b88e09f371524930437786da0ddc267449988de12623b7c76f202d3e660d381ab031250027cbc20f27a93e56023836f087e0e8a7c9c46d28fd0d261a483550e351e4e29b879287df0fcc1f788f884db09b40e24e018db621d442088770d6a4bec4414dcb871213bca0a457b9c0215ea464c6b510da372c421868111913a6674c86da9f2301f432389449f1f191c17d91d726e9) (ReplayFast.packedGroup 6 0xdfc723452991da14a2756c37f2691399e06d86709c0312ac2cf4ddf8b2a44426e5c0b502ed327631c86371939363e08c92989287250c76e842508563b6a045d161029500b67e5802d0176022a561c3111585352e145823e9977062c75149f793ee32e607180dd144132d61c48a50995b0a246f04ca59c0636dc0fc4c6f8bda20c244cc647231d1a0e1c48dcb0d021a0c44c9080987b447c61e490b89ee242a59bc30f0aaa4cea4c4c9891cbd2b0e323809304892a5639a8637257a19e24c4cddf1091242e88f912c8f4f18dc6b946eda352467428f90aa8a270c2478444b983ee497c19d42f18de232b41788e79196e2a5466086f1195a0bc42a284ad0df639a42758e0085e31bc465684b3194e12e465b85130f4e511c3778cbf05e21bc465684111312434459b8ac30aae242c376868b0df61a1c637859d1976176c5d080e30346420c1554c6fa6f21af42088e11100a07f4777847f0d8e19824c4c30b25b62bd2485ccb30cfe33045c68a9523251e9e3778cbf0de232e465644b98de232b42b386f1195a150c3778cbf1312511c65b87a70822190c71a853f0d5a12e40918e1103fa124c7b8924e8f4f329c3778cbf0de232b4a23868719420e24485871d196a1e9c1838309158631bc59b8ba104fa02040d18d4a9217328433f868719822a54797877a8eab1d5417c937885e31bc465682f11cf2242a3f9c47f0fe50bc665282f10dde32fc3788cad288e144c2a384110eaa0be481f47558c86104416286270b3a1d52652c90b0de232b473c82f1288e1bc465686ef197e144c018ce3521fe1ab40184513996e329c6598ca109420e7c65242f18de232b42b386f1195a150c485871d0dde32fc17884ad0a263e0a178c6f1195a242ca238cb505e224ba65acca7288e1bc4656871d0dde32fc3d38ac30a861af4376915f20f219146508cb7073e2cdc1c480810136363a485c90b09d61bc46568cb51cd2329a65ac90b1982260e27b8a5a921733044c18cb31216155c65a8ca7196e1bc46568545095a330437d8a951c0132d633f8e6692172e8466086f1195a511c37d890b1742260c66086ef197e1bc46569447227e038c56187a706ae1c8a4c1ccc113062e8465a8ca70de232b42c18e68930733043788cad288e1bec5d08cb51217329c4858ac31306296a65ad13f01c2296a652c4891d5900c62a38411058a00c429f47e7994a1f9c65a4f839c6a3e0a3d3c7a71f3618643c34e4d86163932198c3a326f20494198507b85121aca83cc5471b353b662a384110c8638d429f91d90976049a756c3891d590dc6322871a864707cc2aa80931db20dc41bd83229db30c2c7e182f90295250e4a18ed8a0d71a2487b50518bd2505a78ec0e11e39241e3198906a09b191c20d50478c8a189281dc34f05ad40ce27b80dd157140c63788d72a007400c77581cb1fe9409e8aa9110a023151472a4effa0d6408a77eceff03923bf27edc10302023f6a7f7c51b08313fae42087b3092a229239cc2910e713f8e18880930c8e091a7d1c6370bb63e8a7eed0310685270e4e190689b9718f46e54fad8c7a35ca7d1c59720f93e7e0ea8f328b5f165c2ed85ae9ebb07fc9204f0983ee38e418086af053605b44488de09e071adc8764eef8d660bec9e14ec78bd632c2762c6230c5209ac9e144d18aa6134254fc4270a39227e44f8a9e9d2319a433a916c9b2301cc6c84e878e0e1c442c94e059bb23a4a590c28116410b261648d009bbf1ebc10d4dd98bda432a6cfc475218d35ae07c82469a7f01a40378fac99db14cc23b8ce68c1f17dc3074c8786120bf2642c60d213d31fe2f68cdc986312c426740e581ca30c263dc4bb097200a2492d1890cda45320d2c1a5124a3e8c215907a98f3191c26d4c7189661b242b3921d09d131ae38e928a889f113c3e84c69867611e46f04c63808a06aa62bc6f318cd094e0c2825303cd30ee32285a503ea189261ac30903ee3602616c6bb01c63eaa218c0750861309e35f8dde97170c1c17e4b7f833e4cca5b2c4b309d12bcea06800295b346bc33591668c5702c420a853f0a820904356862a95ab0a348a54abb9f3e0aa255cc389244a1dea2ebc6a50d5e175a55bc0930c8e470a320cab719ba19045b04ab78c7e18f45a14ab1834217b45214a8f8bda35c253cd0951fa529b6278925a949329b452493c7175d29b65108a2909da2892535c6f10de62dfa525c6b70c6e418a524c4fb09e22e6251fc6b725a528f60b3812a939f0a0435b86372641232631b886c8fab34bc145478181c2263239cc6c31f511cbe244867c8ce31ad478145a98ce24132292d273272d03e6186831101f205fa19fc5ef0c7a2322176c4eb1c7a2e3214ac62f137103e639783110a4a273c51e80f9067e24542d487d505da0c5c14a87810f7e1f7443a90e085db0c5c5548bc1021a1ce4176472d88f210622d4c91510d10cfe51e852501f20c5c14a89cf0e5e0c4419f8bdd05521ec49858f5d05d90cfe51e852501f21cbc1848fff06221ad42d485f5062e2aa45e0810d05da1f343e286fd0fba0cfa2fac31714d516a618b82951d3503e651e872f06123ffc4e78a3f18ce1b0c07c8b8705223ea491385a90bea30ea2d4c7d7136d03e62928a3d06120c444e7830d01f228fc633872f197a29243618fff1d8a512c62b8ab5052212947fd8fa928761ec439685a92845)) (q (ReplayFast.packedGroup 6 0x295a30ac5a50c2933d631d8637142d23ce33f88f2995f472422d46158512185403a8f9e87670ecc76643918722190c207849721752fc605b9194952b176c54a49938dee264a30ecdad17e1185632c82890c3a1854057922e9947328c6578d1499bb37d467e4c138de2304a66accd519ba33d295ec5e90d0508063218e110402188a66ec383070e337266ac385070e332264fccd5193d4ae624b864324194ade31c863719b94ac638e86e8a3ab18e48ea4d9b8dea366a8c9c6f72325477e35b91de87730ee44ae8e73016e065a62ac6f10de63152917c5a31f3e48bc33052af881e3842956c4770c4d4aae3268d208a6b105429a4f878de23e1a950c6f318bd2cf631d86390c6e2cf294fc6a50d6224ca94ed3930dad44e611e82470c8a52025c6c6051bb22e3281ac605206921ce4398f68a0f3190c8298288971b14645c691868feb1b0c3fa4f319e6241e27a3d1391e8e0f0c1e491589e8f3d1c1de8f42a27344e47a450359bb21df2705c4d723fa382a7b9c51f1ee53da637a859d0b3d07967bc8f691f023c540f28f728b3f3d042cf80289e1740f47859034a537073c7eb52118dea167486e51b3876e46ca773cee703923ba28d9c273017132c601283a4993f327c2448cb0a35b29442448a5494bf122c2438a5ea2f7152c46f4f31a2f63cc41e19114a2f70f241de8f2ca18b06fc31244138826188a100c26b0401417e7cf91f7037e168c9174f9f8c4a189c03b828893973e7c4e58f23039e43627cfd0fd1f3e431277fd05f039e3bfa82fd00d01fa417a8a0c58502f144e6a049166a0f33ccc88b83c1224141d685e8fb5042243d27b8c0b302f13d3e111936c997f11bc24f4c259e7a3dfc3068f6e98333ce47b5860d1ec12fce5f98c1907960efc7a74c199eae0f048bd4ad995b246cc8b5866d2359302664982d297ff48ec24f4bf3a30a3d4c1e291749573176c2cb8ab897e34ae460248838dae21d443b884111052b7603a807120e928e62a4812106f9236e03a8071048913fe0cd8bac84af0a447b840139cc2236c552825700250c5e18b9354852b0a545f88add147213fc27b84fd17e6302460c87d71e6a0ec45ff837f184a484460f4add97e22a2c5f8829509ee33f489c829509fa13fc5f88add197e3cd41bf87d7076233a469492111a492b7636185f70dae21d43d9907915b944e614a84f717e233f414a84eb1fb12fc689c8bf11475305e318929a97e344e414a84f7181a0a5427e84ff227217dc5f88bf51e6a0dfc35a87d707624e4c36b92e110ea45045fd4bf18dde30545f886311ae61b041d88c16a5371bbc6b952979cd229c2945c6ef0c6236b289cc5f70dde18bc6d64a25944a13bc5144295852a4a2c51c8bdb22724ec46045139852a4a2c2fb86db10ea210460f8fdf034218f489c8bff0d1e16cc1bf8fc4a5170a545ed85f70d861b5443a87b3052a3494940c1a124f549f635a862f276949e653e848914c549ce7f18d231585462e122918b048d0a562fb86ef0529497e9b38daca4bb17fc8c34cb991f2369410c4aef8342067c57748ff81c223fa54ec48b167527de65c89f7153941e682b8bda8d0713bc3414ca58aaa32927cbc6f720f131c62878c7097c71a745f14e4d81763e5a3b6c67f0ed916be31b85ae9a7f152472644b9861212e2644c025191123d60358d3e895f12bc47a43fd8e0a1c0412383fd0489474635d906288430b6421048838d6e220a7d7c6f91f5d3e3e8e8930285e70bcc7c7513580e244d284dc62f213515760a9855c823712cc08d407f8c6601fa3b6c6fb0ed9100e36184028ebb040c3ae4e558a8e39526edc6451bb5496e35d929c8f7b1bcc3de4f3ba7463cea92cd37f273128b65618a2d15f92aae51a80db155549461c3838514b9493627984ff14dd3a46047804a98b717dc36d8875108221dc35a89b91106316a56cce9115b14896384870d047d485e1188098a4170fec44e4b7796ee13bc5b95209872e1172902c6c30d8230727a5c123240a14fc3588f4aa40b048c2a051ff87a613a28d4ccf709ee2a1a677ccef235147be60d84ef181941f6183907c95770a4407183891575318637986ef18c1470e8e1823e984f191c6134e018d7e3802794c4ab0a8a14ec2a090f70ae63ca2859c6c30522038427b90b286a33f441a84335896e0cd28f3c54f0e424942670c62f0c7233821a8c1c104c208fa1a3c34706a143b6876807a88bf3f4422f51e181ee0b5a8ecc6f318a10cd63688334a38748fc12151b58da212ac89651af816a05ea8d4ca7b09de299a8cec63d10b5464e2a1871a98b71bcc62d41b5a36a06d20cbc1970c4d45565718b630102337a89fc4ab0a121332896c6bf0d661c0c26550f78d7e1bdc25686b2a1db34f408750e18d7e12c464150d18a761c4435942cf865a0cbc05c4169859e0b4c1968168a19703e41224c63847e318c1214a2189ee13cc510423788fe08da863c6f3254942ae1c884528cdf3a3c8ff45a98cde16a2852c6ef1a49316e3778c5aa13f0c2495f459f896a167a492c925230542561a68974a10702341d1508185c2461a83ec4c927313f2e1bf8f358a0e3cd27cdc56716c9105e20b8622911f223c1da8e729e3b13dc78e4f83996e17245d04f7181c63ea2797c6550cae02e2784c65508ea1dd2777c2430316318a76ed14305ad3b6e35b907e819b033488e48ed89d6) (q (ReplayFast.packedGroup 6 0x2dba54dc8cf1536505c5898b2d0bea2c7a54dc8cf15361b5c43a829520fe2dec5e18637162d2f0e3e28b9515472a8c5c3416583ee0592573c1ff24b12a6e3619251135123ae36b8875282e4a943788bc0919f17a446788eb20fe15443188ec4919f2a6c47588cf155a166436186311786474a467d28b119d2a6e47589a9182d23ae83f8a9b0c8e345435f85511d5a2f6c573931f18520a4468688eb1a31343635f8c2905224c7c6328d0d1a3334649618a8a9a1b0c3446f92d50f8604346864ead953617249254e558c6e154475688831caa3ffa925d07f0d6e26a436b863710ea418c5c3803120322f0268ac5c915362f6c68a907f17724abc5e48637006213bc96e8bc09a2b1bd483f86470a9a071c46f869d0d32492c9574a9b953634545aac63716a9345654d86b716024c5431d887510b6220c378837f1a292daea0b8b6a95372a6c580863f033e245a54dd41704af2c4c5a7825715354abe4d48b8724cb1bcc3d348cf981a233c27b8a3aa4a3505c5894b178d6e216c7f28a6b03462c5a018c411067612e43568030a49736a463484c8a45321d46d1c6b71b4548560fb92e70cae0592901c38725a541fe2f4907f0b4247a60cd9440a0ff17c42d0819b0e66245a5a8c5e90c7a16840cd89168b4316845a88cde8b432d4483f86390bee168457190d181b62a1a83fcb5117a13e8607c83129d8b1bbc756c9b91d5a220a5a8cb510c6e1f4e7ef8baa810f021c3bf87d2996b36a493289748b5b038c15685ad2405087e0cf821e96a332d42fb8acb1d8a17dc31e888306fe40445aa8ddb26562d425aac88306fe4044a0b8b5511d93b1631e888306fe0e145d08ec51ae61b041d88bd69d8b1bc468ad01117812b2e2fb8fa1159532d67d08cb4998716746414b5196a226e265ac5f70c7a2e1c56586f311d92d462758e4691db220c47689b8959718f49144abb8c7a0e244414ab18a3647d2441c6b511061a0433f907e955318f455d433f89f218f419f48f3a82e2d7219fc33f070a23ca514ccc309fa28a2510ca2116a1295e5308a670706295a338d25119691686338867f0d163ea219ac025066906662d0819890c31afc68a47478b464aba087c6f723d201ec3a3810f266a2182438c6f51d8920f637b90d0864701d419147558de63c0a018c755006120b631b8ab085e701cc179461d8c3a26e236ac1a1175910262fb86d508122aa44168fdf107a4852416ccdf214a345c41e88708dab05d448a86d508122aa47d08acb199633a407185990c6220b236ac9150daa2aa27d0c63d1fbd35f61c48fa08813102455484831fbd10265548d7d0812345c241924b18be1bcc438c8711371492e90f8ddb15c6492c67b4409955235f424192db18be1bcc1498e6719ee50ec4dc922715c6020c20452db955235f40ba8ddb0da9487e4ba87a100e202346c784c918d21abc144811d1c71376e0fb8ddb25b6005c00d9011265a1abc90f8e38a65b0cec6348418a5cb18f49725155a1ce35ca554cbd1175617c48aa817515514b161c48bb8a4532ee41c48a3109ee3a62554cbd1175617c45549155979228c4819c4fd0db63f2e43e883b28892aa65d58aa917a217c46be915517b628c48198bb91f9628fa8aacaa917562f4451890331772399e35f8e669b1f07dc25c9381213e11e46c74fb18c8a07dc6f08ed51e5e4312514cbaf258a28a2733c6f50c8a45ea48bc76d122d35f66be85f716fe1db459e89178d6a48a43b685b10d02245a6becb3d17a22d8c0ce8e6702ea35f236accf7150e46a436a4e679a2e21c47d84d7da2aa2b8c5b18bd1033a2cf42fb809b1afa399c5435329a82e2ee298ac6d7282e26a2653c389070a329a986c3890b6d0d9e18782e106cd4c0e74a89b8a5f706845ed52f9861e264a97ac6d101ee12dc9e542d181ee0b426a5cd4b06a12d563788b54a5e7154c00b808a8dab038436a4199853a0662974c3b500514b8e1928268a5bf012c01441b7836e43124f4c7230ea1233e07186d5919e27a436a42578d86095a397c6390e5d4b7637889b8844308843db4b9b890e4e445cd50e3a1c63d540ea914c93f727ec3384cd78dde33a2659ccb3090e335a96dcddb008e1e826a5cfd1036e352a20bc08d1e5e105a76ecedd12c549367e893be930749344c18ca6a5ab1c848c952d389e64172962c4f7187940ce81984f70d0230f23b7c1570edd41ee37a907aa1fb074c87e52c1892211725abc63b1bea2d5c31b84ef169148ce6a89232a57f02bc145942aa11301d403880af211148ce38c8717251a48ca129d2f504a52576739895d0c4d49866ad914309d12cae1408b2aa45f102c05c521f9daa04a2088c18b0221485e0229216a43318e46684b2b84f62caa8e4d3fd01712c5e37886f3162d2ade2aa8ab696af18dc5ab51bd870e4f4a6cbc493243126f631789bc927324e422d4981930221b266ac275243d1f9e66a87e699f31adc6cb45b5911621bc40a88450b6a1a342cb84c519f12da65b48a3f16c146b653a83730b4d465652f91ac9fe72bcc7f944179f3e01d41448417005111fe23f8ecc963318dc58c4aa3a4c22a8c8de4b198c762c625abc63b16ad39561bf8e54954707840848aa29a1f1bc468751578d6e50ca19cc38922ae1dea0b2c2fd02ca0ce285dcf0b128603f40d2416585fa05949204df58c7618dc5b04d158aa2366a65aca53196a) (ReplayFast.packedGroup 6 0x24342d781a11a7516d614f91b6832318dc35b81910b6a509c1c48ce288430a6c1928307084123b6121824703124b8a3fbc7f707461332475c5db17a9235e2cb8eb891430a6c6d448718d0e1a2417892cf0bd6409a430cceb071233fa3f9cca7261d1e9e7e38dd283231adc43788451d2e06445ea447f8c8638d4208847e83231adc0c847579e5e3ad2307c6f5198515be03a80710485141e0f9940686e31bd41b8439981220e6463c43b9a79e2f6a16fc6b101c9071e19291288157000414a864304ae1bd436982df01560c440e384970c0a17a478d8584838f49cc3218391035607d461d80a9112902ae1dc8001051a02ac16f86d305c6071c24b8605141a17a413d9150872315540478dea838f02ac3698391038e09e61d88d1e838f095c16f817101560e4414a81c70da638ec2838757061609e2283c59d1e5e507c1338eb48773245416f43919f06283451085ef282d09e6000829505be02ac71d84eb04ae15540e386430a0205c41c883b90b261d5c9ba82791cf914062aa808f1bcd0ee616f856f0ada000414a8e3b038e095c3d3875681570b7c00082950c86095c2aa86f50da602ac1888093257e49cc28089a50a420b8c307849709b60864450839926c210441dc450184ae000414a80ab24e60c4495f809305be15542c7858d0b0621848ee9361153623e410c8e3525960e6420583b98a02022a055c2df00021b4c17183b90a0e02ac30743b98da60004171828d05be0a5412b81c70772183c24b81710fe6347c92e47f39e5e2492307c6d30c0a17a48c343b98da6000417182df052a183c7c186050bd238ec36d8875101e0a348a881a721ca0ee490187c384f62c8213cc4970722190c09f811d09b622841cc82788f4f4dd413c811d1cf9183e28682de8beb190c31184311c2116ce08e924084f30a2454b827911d911fe23f862285bf17a416f44d1881e00a216fc001052a190c37a82570da60b7c2689273033617d42d987d7144a2eb48f745f593d22e322d9c09305be17d420888b30b6608622fad27326c2024c2aa83110296022c08c817c8b670f941f391868a0307dc61a874712ca4962268c0010da6140431b82df09a2181498144d18fae1342280c4d109d637c2268c63700021b4c55186db10ea0b7c35b84d110b6146474744d18db621d435b885b1d1e0f7c74a43b9851a183c591439786162ab435687f2800317a4000419190da235c8ef400184ae05d412b84d10aaa064435f80010c8e024c18785f510ea21040b783b906fe0e5c82985010dea366c6bf88951fc607c40cd80b90b662284205859508e6188a280c84111a6095c268855503221afc000864701260c3c98f814b02121f0c6bf8fe3033614021dcc25709a206440008afd11f211b49ae400184ae05d40c886bf09a2155418780010df207e415c834b27c60ee435685a3232223b21dcc6bf0df215540ba82b906964f8c514400184ae05d40b781910d7e13442aa830f00021e9c1bf8397072a23ac32184ab077216743669211127a21c4755843f029523ae2fa88751082234c5b58bda8f4f13447e281908eaf23ac3618fff0f4d064612b830f09a215543ab816f032226a436988f305c22e342fa887512be0a0c94c849108ea08624afc5550eae024c44a8fe303c2066c9b08a9b031200a40a5839902122adc4af89fa8beb1b6c36b86c30be927ee42087c51cbe2f6c71b8d6f26a63132479c30f0aaa1d5c0b782e1171a23cc14192990922102c10c48f38c8e024c2aa88951fc607d40f881ab07324b023facd8f186906460c889a904ae01f484788f30c621fd2479c25700fa2f6c98f941714362d2c78e8b1a8feb23ac47987f526522d3a0c8c9a904ae13442aa830f0da61bd432189fb05c21d5c5c68a290d32168c2d2834b1f860e640c84a298da60b840b781a70c86488c5148ab5263617fc9f04a97952e3ad40ff8028956b3cbc51449fb93522a8c36d89fb10e906462d285a30d5e190c2aa8b8b0322188422d4aad88222bd2551c6d3168e505c512ca2509ee13f45d74a298c863ad43119325245d1fce37a85550822201487f81211e961fca4fdc9fb14962c7a4fdd417218e2e1a49ec6430822201416282011e5e10c49f580191d9a3b6429f893d114126a60ba825689a313448f4840889a328a427584090336095c31b89a90dae21d442085b706fe1344514825702ea27ea54dc0271c9d28a6204819b1fd927ee5bb8a250d8628a2479c8f3179123b65738fc291d749445bd48cf834e10222facc1b23de13e43eb8bf484af17a412b4331895e12b480891910661095e467829520fe17d447688eb282e2eb40cd89f316aa095a4f9c30903ee25d43d0874700e202449ba925917e244d2475c6c30dae21dc35b8b950c6e23ac580803128162f02475c6d710f61cd443a88410c8644ac47591bf0c96151c2088481100a2a8c22948ed8bea0a5483f8b7b282e2c4c31b8031182623b44fd48c9833632d22fac8cf20fe2a6c4648aad0e722ad455e85f51caa27ca55ec6c30dae21d43d992c924ca39546174ab5919e1b0c36b887f0fc621d43e28bad033641fc14a8643157a2ad407c9418955b232483f8b1710ea1b5c36d8aad0cfe1a142758637287637c46064b1794962fa2551c37f1bbd2326467829520fe26a436b887510ee1f1458b8b9515463ffc35b88c8962f26a436b88751496)))) (q (q (ReplayFast.packedGroup 6 0xeec802802f0072422c4978423086e10fc8838ab51f6a02fc82d81330efe0212497d1f521920e7a238c3bb09ae44241e4910723c610dc29b892f08e1054e802813301961cec39e812f25fa044c802813302a60544885910108ee230c4b28b6e975f4c2482d49478a3e251a5ccc423084e0e840238fb4839b0ffc33a866921f207348874887a8624e9c4434b8d80c63caa5b7d0f51c9a43e255ad1071e560f245bb4a5ba0d202ec6f64a599e5600e483487a91dc22b447da477f8efe32a24d1d195220d1a4e3498a588bb7176c2f08a848ee300e452d4765a86210941b589a30e79101e6ca905a807300e420345919f76146201cc0390a2a441a01cc039251a101a01cc59120b600e488480ff200910ae334910e807300e4881859120b635442158f2a8b23057401c91030b2203ec00b900509ba442408187651e5516463b8859116de44341ff8039220640141b684dd156a442402181031e55099613284790ea52dbe01c9103200a0b54795810316ed1dc601c910316de43e201cc03907760f040328f2a885703f480240398072101e7958b8d200900e67da805d002a010485e900528a244342d5806527c210ac01c8055080e1fac1f0838f097e4422203c42b017e1d244048973091e04c40998577080e422a083c771020d01562328463221e0154885474d88561d325c6c0fd0206416c5bbc4dd22112dbe3368675221e03b48864b618cea43e25a9c66d220d2d36105820f271a43d25a3c6b71d012afe6e28dc10e35033613d819f0199262613d819f0bda2622529c14b03c245ba3c3c12103ee1e1a25dcc7b178a00a208fc11f09764de21cbc39700f927de4fb8a53157e036c5cc40d99b9637946c8875301b12ad65df88ee93d31be48a2927092bf1f8c3c5834519aa04f23c3c5130f0d0bce1868da903ee427c25c8747060211e48fb82f28a030c3432281f7213e12e423c91f72385124632384910a0232e2486c6451b5207dc35790c49207036c4af9056844318ec13d9327033a0882475d12122ce073c7ba46cf94ca122453f46198a6e4d622aec6b713d114e64758bce86c724347f942fd80da3742127c19100f9071e28f855c832314e42fb8307049e0644a1e84210bfe069c20481c71c4a43941b18d9a838f1b440c88539287a069c2048421049e17fc30c83071b36240c0ff829b05fa0d8c0e346198a7217dc183890303fe0a6c12782fd03fa476ca1e8b5f1c7e056c0e491c91cf514e6127943d084214e468f85ff0c2f069c3078e248a730c1c48181ff0536093c17e81e1287a2d7c19284210dea1b4416b8619228614e432186171a3e23945a34539860e240c0ff829b049e0bf49a681910dea14e230cc307120607fc14d824f05fa4d340c886f511c2185c29cc3630e35093e14d91db16be14e4127870f0eea056c797424f8dea50f42ce824f0a72064418381a70812002c6cd86550d9e0a6c3598b5f12060d8c0e391c70409093e210824f0a5f0ec46ec424f864a2d7c0ad8539049e1674367890303fe0a6c8ed84210dea14bc8a181291ab60b5c00b80250d66438438788690eea171c6e0452f82ea2d7c0ad859d0536476c55a8421049e167448181e1053650f437a88e50a5d14e648181fd0536476c5af861902b614e25a3c1750a5d14e678480b88a5f343c3208cbd0a722d1c307852e8a73343c3208cbd0c1e14bc5b08b4d16863e745a9452f84f6473a127c59d0d9e0a6ca1e8b5f08421bd412790f70a5e104429c86b3034e1684434883d9b42183e5bf8b6e8a5f12cc5af81230d9e0a6c2ce91db0dea1acc3878f2f0ee906465af829b0c1e14b4297853103221b3c2ce883c83231c44a1e860f049e1514183870b1f2e10842ff8d1f034e168443490011b8606445b7460f96be050c5af815b0e220a6c8ed81291ab6005c012860f0da21e325b7d3d716c12bde12b81a115ed018600d806105621be4982928300f52dae923807a96ab18ec9e24b178a9e1bdc052856721422c5c2c94b418f66203c5a045ad901e1ecc2d693d89697179413d81b318fa4c9a5a0c2a90d224b42593c28104f62c9a4c1cf3513051d663848758964717649b74aef95de2e3c0ce8b2696432d240ce8bb0963f0124023918a955b1afc8c8860e930318dc4c045f5861615242088aad21fe3d2c35685f480ff166431791c500fe208441188430ffe44443348b9c952b193454a4b1b8d763eaa419c4972411177e2de941b1ff516fe2ef85970b7d138e27184df0315100644388330801117e53a8ea2836f3f440db845e910f11842128886962f10e45a04a0b84f60a0450544578206115c0808fd6848b07c41224b13a0363cf407e906495fb02dc1454825904a040c07f8f0495e74eac0be4ae783a23d2255ec267223608f24b1d38912c52ade00b8cb09547339c7664a9d8d964ac254bc70d0e16284e509814a9453121c54e4a25842648aa510c2451a46091a17ecfd119260bf2072cbbf0052039445c8a0c85a31b445df82d1005128764b0845494371bdc2a388989427056c0be45b58da216d2506c29f1d19281e022809493f71bc468349e98d721aec5d849a99a5e417a4d2c6b72339257e92b813c927b0684509468d9cd61a3476d44218df21082492ccaf094106d636586bd036a0b32486c00315e6085c80a48f3833e0684503486d9532036c50e41918d6e18dc43688430322) (q (ReplayFast.packedGroup 6 0x38c404b813104fe1d6c0978149001a1074644837d0a36044c0a7815120b644041659362801b191430383110262422c03b8e2f06e215640f890f5001a440412083570c4a3e7c4e68332814300242468fb4813f00440048fb52212401404f85330a56033c05084bf220610fc7e680470189033e04f852b0a6600440048fb5200a00ac01d9103087e3f34062d3831f1e144a050d0050022422c06580091f6a00e405087790e7e1d7c06280e7220604c45be40c58ab2027c23b90050022422c06580091f6a442401c827f026203147959431220e10f42c3849c818b01dc01f92ed0e9e07bc2069375060502862ac809f0a360b9c80280112116032c0048fb500ee045c08a8151026244041208263221e43e49808b52813f15649238607200a44240048fb508ee254488184bf00760b9c008908b019600e412481fd21ea027c073875b0f3603140f481810306082c3ed90bc813f00247da8131013e025c00d9358813f00440048fb5026201dc207809f0d5e4dd4403803f008a261204fc1fd060a38e49208263064e0cb4503870d21f242f4593902b15ed00460048fb500ee027c88584770a6e059c05c8011026224040958023002e009406a8097012a1e4c6d4844303de0c241318c6280230364883910900123ed404f910b08ee14dc4a89103077a401425f803b02ce01dc05c80390142416c064827f0eb61d8c3cd87ef23ea5154211838b0022031409f8a3c818b181c12482e703fa07ac87a40a1813e442c29b847700ee033c0b1894b05360b3c477409f80123ed409f809f00123ed41fb80d9220e037c01f91090af2155c802874f087e110488193df097e2b342c9871d15a617dc5fc910c813f00247da83f701b2441c06f803f221215e42318077200a00e4098874f084610fc881803b097e0ef404f848f10124b643f588191bae0e2c1c7850520b60da412b847508a2139c5df8168813f0364883910900123ed409883f701be1d3c21f9103077a401401d842325da15e423181090072028404f80c521f205641128ad120b643d485e81830ede129c29440df9e56030c00740d980123ed41fb8e2f1c6211b421e80d92216037c298812702621d3c04b809b1e56003c00d80c1083643e43228d7f046a16145e6412782b6037c2988e691c6200247da843d08da44248028145012e026ca1c923f002e006c88185a1024e106c25f8ad3061219148af849c828b002409f8fb481bf00247da813f25fd036621e853702ce18642b192ff004a006c2d1814524de02643228de10afe4cba004c3f7035a037c88581610ab211dc795910900ee0dd40a9908b0a6e515400480070262356c094812b002e03540fe907d01b1054e1ba80bb200a04cc3ae81530742440a0d6c51528b211d403c90051c5e441c00381310266422c0ad815920b606b4132910b126a515429b92b90ae9099605f8463125d06b61ba8475247206b44808b65025106b61ba8475247239cc03b8023002e035c06a84e91ed251520b5c5f70a0505660ad9307243a484c06794031c85037e79580bb001d031e21e943f07b60f748868f2b018243e490b8ed6801f442488290051e5600bc01c800f220e0f242bc805b0e82206c06f80c71d66440a06fc4752209031e884800f220e15e479583c908c600e4802802f00b61d0c405848f0846252428d80359e56442488383c9200a00e4017805b0e7620a42bc84630ab5003e8848f2b08da003c24e846d200a00bc01c8e2f1c62108c21e8439086e10ec7da91030786016c52d873b026204cc3e792c72116375c6c88bcd20b6092419e834b08a244041738159063d003e795800f07a23e4a007c57722124014017803922060f0c25f80de800f001c87c894d1e56003c3a68049200a06b4064905b00722ad45a68880800f253480281ad0192416c55a894d097a082c795800f0e9a012480281ad0196422c03980c920b6001c0639107017e00d401c8a5b20d2108c213873f220a0dbc6d286190312442c87a846304ca05ac887910102b20bf23a6c00f28b2268c25ecf2b200a06b4064905b00722ad444041ada00a00d401c800f0e9a0e844a68f2b20d21cf494a80e7097a22041058a5b084606b44d1c20b00f226147a89074929b5164007474d8e9a003c01c9005006a441c8849105084e2534a2c8f2a929b0f2452d474da20e02fc3a68f2b129a441475f874925b225ce26b877f22152536238800e8e9b3544007d1070072440c4a68f2b001e0ef43a6400fa20e440c01c894d1e564014007874d93464422007c9730e921d7c05f84bf04fe003c3a6415380ee401401a803920d2296c21191f50c32146c0a9908a934702fc802803500720f8426b84dd2216416c3bf80c90ece4bf494a8973010a039c8818423097a010c6c447d18e924b643bfd005007213745d7448d891a10fc3e88fd9087e0dbc02383a6891b10fc023836f00723a74246943f13451236023843f06de14241d34471a00a00e41d084d709ba442c82d8157202e48dc3a090691aa23caa1d0c3bb074211c45c643a18776442c1d080630efd0e861dd836f08ea2dbc8fa851b0a620e847c991068743401401c848108c60e8482d876f091a24bc7da813f0fa10e861dd84dd156a38f402183a096df0eec23a8437087e441c7da80bf08c624bc82d8063156924be0349005007203240ab8ea5049236423bfcf2b08e2) (ReplayFast.packedGroup 6 0x1a1c63741698bca45420b1d02d0dc641020aec7b3250105669f4867882ab0b946044153861a0dc20a3c0db15bd05163de8a40825f18dc35b9018824f153470141178322000208ac6b3177e4c42089c29b1db903a65bf8b63033a2f42042c8f30109039e30790e481bf07bc24840d99e5e4b9a067c4891801032e18381ef064e0c02063cbdb0bee4b82061c19b01850316062863717a1031631b8cf727622a1a061c5550622024c5298ac28177350c29c40a5811a090a051c54d22bd02867ac81cf22a5027e35d8378807318dc0d08a8f0d16265a017c09f005e00e401a8637122d027e5bf802e80ab0dfc441402f806a00e41468b27005e015430281a705ca433c5778085068a1f743ef87b310ee1b5c34283e31e7e040c1548bd0810b285c0ce8a2a80ab2c9c01c828d05ca4542017cb27006a00e436d887f0fc600bc1a28aee805f2c9c0d3802e809b15342a785a0807317dc01a402f851a00ba01ac28d034e2cac307802f85ca433a008cb110771003e0ad9260801b3ccc5738f7c80132b745df4007800e00bc8854007801e440c00383d1220e0024882800d084e3ed4023842320ce422c0428f2b0186004428f8034805f0034211800f2206001c1e89107001244142138fb5008e00e40428f2b0186419c84583d5221a0ffc230816108f602e42728249080d003601c80851e56001c1dd9005005e003c88183d1220e030c02d874310160024882846107aa44340089109091e15e488581610019003e0089109000e0eec80280851e5600bc0049105007238bc71884bf0eca441c23783db221a076485e800f0e7a41a452c8fb50f52051c6bc921717ce3aba007d0050022442425f8039010a3cac004910506d6001c01783bb0eca441c1ed910d03b242f43f492950716108c2148fb5247e04c409f800f04fd004600383bb010a3cac004910500720f641ef83d3220e443488180c3084a0dac2f6838c800f0214795800722061dc41e183c12212441c005c46f26bd001e80280851e560134004910500de00e400880ed221e11a402a91070186001c26b84dd2216416c3bf80c902ae1d9c96c8ebb29120bf497e824904a2440487a90f906a60a141058225153e3ed2003c00700aa441c0428f2b007244241e4800b221615e452a400b80aa441c0428f2b22120f24005800706da0024882803902c2137c5288179035e2e62005c007010a3cac02a910701860024882801101da443c234836d200a00bc01c8423013e44241e4805b0e86202c336848f21f215e4885816108f6323c70a800b0d25027e0428f2b220e030c004910508d24014026806f0072135c26e910b20b61dfc064815725b23aeca4482fd0492094488090f521f20d4c4618285043246ba003c055001240140528915013e3ed4003813102662adc417908a813f245404cc0471b190156237849b1c6238bc04c8fb508de0024882801101da443c234900508461114223805520b61394270910b0a76127c2bb8585013e422c0a09142813f032c09981c680ab02647da846f0012441400880ed221e11a402a9207221501560428f2b01764014017803902ae24bc80b908b0ece04cca1b4011810a3cac0049105200a4434008910708de015482d80991f6a02ec04f83cd2212135c885846702ae1dfc497876721164acc4a3409fa00a032488683ff010a3cac01c90690e764b1c98b943502ae440488586630f5102662248f4c80ab47b488683ff010a3cac0ae84dd00aa21e404c809f26621ea204fcb350b3a09bc14a8cc0813311bc88683ff010a25943d44011a21a004482d815d0399004601c80851e5644341e59005005e030c02d873b258e1cfc24083ff202e32a40ab908b221611ec0088d90810b516439291090a2a441c0049105200a00e4881803b06d60ef421284bf07161fb440d808507c605ac8864085a00a440c00491050a2a441c2128725221212fc1de8085143a3262042c7251c8d015e17c826880ab0f345bb400f8196422a006c3ff0cea19a487c8237221d0026004800f1f6a0034236843d0b1a1272006c00d220d00fe28d940e802302cc8838f2b01860134008910102aa00fc02a8e1504aa43d201fd10d16c2441a008d10d220e09c4215400d801a440c01c803f0e7650c40088f2a807f00249638972801f003c008c7250011003e034800d2206002480280391e5602ec0078133211611d41ba84d709ba3644885905b04921dfc0648157246e3a943a0846b2766443c7c6910c801f3cac05d8007200a0034881803b0012126426b842322161f44042400d801212342388fb4801300247da928d001a442c0048fb507ee003c06f809e801b00247da8e2f1c62003422084430022024c0b090868023069c0048fb5001a10fc88190050022422c0658423087a441c01f8095026200e4884827f00ae1d04a188f2b00760ef425f87630fde0e3c85e85ab28a2443201fd005221212fc01d83bd007200fc0228f2b217a50c439e87e9252a0e3c0d080e8801b11dc80280112116032c0048fb5221200e40509103001a026c04c93ff0262006c795827f0eba10643ad80a30a3625e2006d0050142440c01d80091f6a442401c820b001a006c01f8045276e3cac85e86070786156412481f121ea060c0f3879f0e7e50c402d809f818e441a006c0a1220633b404f8477200a004484580cb00123ed488480391c5e))) (q (ReplayFast.packedGroup 6 0x73c0e48f2081a7267c1a7816f02ea498c187810504ce137c25984b7076e02e4992926f0f3a1c7c9ad806506be0ce4736839f0e2a05240a281a70376034a0a2d26304ce1c7c9ad8d9f0d62128410d90e7073e1af410581ed1f7e167c0cd802b056629140a2867110590ace85d8ca11e6201641a5805105650ce638f86c9061e267c93186bd0dea16740ba834f02de041479780d10672054c32285490c46367c9e543398d7a498c4cf86f50b3a034438f935b00ca0d7c7368175073e069c19c80d2834b0d2c0d29249193103469b180d11e810ce636486e503c7172c0ddc40d1395060e2ce85c523ea188a069c4a106d6297c0428f2121d20f0c8774011803e0aec05380111a42498c38f86c90dca034c2ec86370342060c51b8c0717fa03846be41838e3e1b2437280d319f60a440d086370e3e1b2437285d9030603845318389159e20b42db8863148a211c42488010f764c9c50c817514fa49e4397885f086a09d403c8d3f186a29cc1fd8a8883070a440d086370306458c1c487b7108a16c486f868701e241dc04f8b3e81e3060c1c48cd307be22f2008c0a705762cdc38f86c90dca176493186bd01a605d40088f91183a2a0468e8cf318c218bc95a4011994a31840d086370021029e38f86c90dca1af405381bb179603c459b8ca517b62e044c48afb0a42286c1f78093248e43b2078c0a70e3e1b2437281bb01a62ecc5e58a31174e03c4278833881e31c7c36486e50bb2447c41a94450671029e38f935b1462078c65b805901e201941d480a702ea3dd42458bc8875328c427d833982ea2f22053c99f061e15540328a31196e016438f86bd00ba148471481a715f21134791827b1dbe3d2410880a704be3cf2078c6c90dca4d6c65b8a311cda2e941cf8bb1090e13d41c18f6501e2219a0f1c71f03c60ea40ba935b1cda0e7c2508a4917360ce447b919e87531c7c9ad81e31cda0e7c5188b970752016427a838700ca3d920f1c1750e3e4d6c0328b3717b628c435e8bc91be2292402e8521034e2e8402c848b1e46078c49e43a99cda2e8a19cd35b08460e1473684a1073e467a00fc01f0b720aee38f81bb8d920ea200fc01f0ca206ec93180d30576176438f86bd08762d8c2cb81a1114a0f9c4248b090f7603846b3833916063294583443b94120f9c50b42bba4c606745a5863b05764d04156868f0d1628ec2ec926301c2477c60242bb8f6e211488e8b4b184506ee32880d30bb2007c21d83e7057610f40dd42bb83660a44362831505761efc3e0880f109a16f4692886520ee15245438d071a2e424467b41bb8e3e1af454381bb0a9233dc0a980e10bbe34920ddccdf0376341a082d37f020906ee3788a8719ee12940ba8d1709e242443c08813101a317c426873524b616f40dd85952886349221ec71f0d7a148459b8a1b16d510ee9318c2302ea498c60d8597114a211c40a8a3b181a038427884c30d2222f21f3c1b30d8a165c452883f109616fa1aed28d266e091a164c023002e494c7d74115869e267a02ec0651a89007e164805d17b62cdc2dc801f0e3e1b2437285d924c62dec5d581b3022a2f24244912109420f9c99e9117258a2f42164c05d17b61c7c36486e50bb228c49318b7b022a2f2427d84f11742034c5dc4115a0ee2f440668b0081a70f5499e405d933e19342dc86070cb2007c931835f02ea0174893916d0392073c87993371efd01765e48607146213c402e936301a606bc5dc405d979213c42dc86591fb233745b981b320c22dcc0d985b919ba196407f9012803f1c7c36486e51462498c35e89872376070c0e2911b0032007c0118027032602dc0ba82c900ba4d8c08a8bc9096612ac765940f17b60d747538c2501fe13c466e8efa8873111c25042b38ed63b7c7bd8f7f1e9202f4159442b9e0634aa214cfdf17b5109e7348ad6884b176c54085e91a55106e20d89a71e91106e7ed8efe881b106422b840d01fe3bf220cd0031dce07540e78ff0882f3f9c77281cf1fd106960d281011285103622b89a6880f3c347a943df94c613c466343d19be2117c72342d585aa391a1dcc6fd19f21eec24a433985561a4419c43a197b617dc72f438f86220dc21c6c6b509124f4433f8ed087170e0c1b5414f943e1af42a6871d1c06191c364850f00ce03e41b880a32396464c03281a117be4d84923807b21da4a246e6823109d22ed43d18d3523e6053c395437d833a1ef21bcc63b013d0dbe1788c6f196d0dae65b8a3105e231ba1b4c841034234ca1a5c4fb09ea33c219ed3f30e16358a199c4f31d310c963848a20863f29e47fd40a586220292182c6f713d10916322824485fb444c55e42f38bd24152165c6bf22f50a1637c926c81eb195407a427f86ea11d4a08888c84d3191420b4265a3ca4b02131c6331739097615e924c84ab18ec6fb42518b3a1852121c4b30d7a1c74287854318e22c5c86642378c761a5a11ac56d08de31aa10dc6f50dee01848b241eba7e61c2ca2441e987ee22720f3c59b120d078e31885f3237907661798500839b0b3c4504165861205920e3c633215d054631b921882671aec31d888a8077068c2cc86350526078c6b38df913761edc3d8803b0f56215498589d7043618443098dc7017a04cc214825d08d205449784113864a044a0d6c59102fd060e31b85ed034248f42db41818be21b520bcce3302d7) (q (ReplayFast.packedGroup 6 0x13d45dc408f8e3e1b1c37285fd1741007e51886c70e3e1b942fe8bc9003e2e8402c84fb1dee0f44501401f8d8e1c7c37285c1133e2f24518871f0d8e1b9493186bd0b96007c04784fb1a8a0342047c99f14621c7c36386e50b96007c93185fd0d7a023c4fb80f0811f37c405e4087801e1c7c36386e50bfa004404380650d76034c04a871f0d8e1b942e585fd133e37c472393f31cd224541e8837f0e2a007c0c1808e812b034c35d80950e3e1b1c37285fd196e267c9318a8700b234dc77b8ee3069e0d7c41284f5134e301414882b51dd2489c2e386671df5034e35d80950e3e1b1c372926301a503c6582835f01a2170c20c40d3960a1af40d240bd9c8e4e849b140958e3e1b1c37285fd24c6267c1da86bd11f637c472393f31cd2245416a837f07461c5438180490306172c2e0808f01a2007a047cd0314c229ec538920b1505021e0078011012a1c7c36386e50bfa021c0478a02812b003c363871f0dca17f40328011001e021c69b8c6e811f068416a84ab0c6e0ed42ec8df11c8e24543fb837f094201242db8f21109217143cc8f270cda077a043c6c70e3e1b942fe85d9010e0bc441840878e3e1b1c37285fd00b2021c31b81a10bb237c448a8e4707a212848ca837f0b96430c0e793dc810f1c7c36386e524c6016431b81a10bb2021c2db88490f760ab493d89f0810f01641c38a3325021edc422816b1149007e1af81ba801f0aec007871f10ba0f54723400f85761c7c42e83e300220aec082800f24c6267c38f835f025603c41ad885d0bb21b2435e8b05003e069c20c931b237624140e181c50e6e1da400c8193016602dc7b884a309660254765836326ce503c043849708aa0dfc580808f268e3fec581408f8f6e1ee442288151c9213145a44087812a0e9c32491411e162a4c5788b1524fe2ce200fc011001e498c4cf82bb0e3e04141af8115263204ac078835b10ba17641dd81450336444c54d8417003e000c0438e17011e40347eb8ee90202270a047c1b3011e18e405e8a3116e62de420d8389039e3bc205ec2ad0f6e211474b87bd17c9023e5b88bfb17c218dc46b40878006082c582842311323e64015808f1dd23bac77181b3017a021a047cea908363bfc080929a803f498c4cf871f06be0d6c0a29113160a04ac07886bd008a4e3c11d923f0472034c22784410356028c047818d075a3dc47088661029204a4502841b003e073c77d866d1de9051620c91bb03860bf45488019012d04ae9b18761022903c64cf835f0e3e2174364926301e202cc05a816102b605cc0e2893316ca12d41f183d507b61064572819b034e05140a981298336303c94840f18d7a498c4cf86c90e3e21741af80f106b60d3c1f183d507b60eac1d68b05022a04a40cd9113034e04ac0d582a5008a051408886b31b02188422a8f0b19c905164cf8b0506b612cc26f8fff15ca05147db824b1e1633846638c2d174d051635684a30c8a2a8c051814502a728c45dd8b81176629b45e4414582a605146254153855a1ee440a84c3028a29142788c58828b49fc684412b8d921c7c35e8189031a062c27184b30256054c3228d810c521104551412b8cb23edc1398de304963c2c5638cc718822e9c5578ccc82532c141d683ab0d921af420c931b2376070c0e28737255200640c98f710966029c6f78ecb248e0bf47858363167d0456011936103861062078c8b902564c64259936107c64c4420c400f933e004408282bb0e3e217436492630d7a1be418381b9001e07b41f183d507b60eac1d6834f06be4f8c0ec841905924d8c08a8145025212cc5b28567143614dc088923f1e160a3c0784145a7c6032c05c40f1998e2e9c0788cd8822b05840ad929f05fd003e931899f03720c1c00881050e3e0aec42e86c90d7a07b40a2811527c6076400783e307aa0eac1d6841905924a641038301190e1c9c0b3929e840f07cc0d492de801f076418386f90e3e21742ec86c924c61af41ea83db040e1ac425984df001e0bfa103ca9b0336062c08881ab051e0114155824b0f6e439c8fe88451e163a5c66d85df17f507b64cf871f034e498c0dc885d07c60d7c20c41b9a37624141368b8a828b267c9318145029204540ec414997b61964326901303662dea0a2d1bb120a09b46434105802204147238a02820b0aec38f83d510b9034e022923f012a112c8c740a7812a025c07c8a90811f0d6c2c0401fa00e3ba4806900b2012403c08085791fae1004393851f1fcd004600f899f014e00441a79263133e1b2438f830f01a62cdc372843d020a0d7c0b781750a46023c01182070b8a0522047c6c90dca0ed49ad855500ca1af407d8fd9028a006415283b7093e340404793c122c212cc922408f811e1154a2f9230828b00a41d283b7034e127c05c81b903760dac0428f471e6217140e7814481a71c7c36486e526b6267c93186bd069e086c06981a58b820342069c71f0d921b942e0899f24c60c3c1a781050e3e4d6c10d817502de0d7c19c86c90dca1af406993cb0d66264c64483b70b8a172c8fe8649017246cc57a81ed0549034e38f86c90dca171438f899f24c60c3c1a7810502de0d7c36486e501a605262e591b2828b3c9c790866d1e31034e38f935b1b3e05d42509263133e0d3c10d806506be0ce4736839f061e099c0698e290c9208ac11689cb034a0dac52f8f311e8e) (ReplayFast.packedGroup 6 0x10c3688d9d0049032625586d1003a010c00486bf028a2392023d2eb0355010e38184ab076a0edc26784ab004a1c0c97583a31a02007437b9247000a0abc48a90fb008613741e38bb51aaa2c141588d49019201bc160815708ce43b46238d3d0452112479b8d35259a4b5a021c4ab0d4e0024368912c804b009428487d70012007436880f909561afc4e3812b227e46d40d787150e060e6c08288db1c0203b2012c0ad001212ac35f8915029204b401280431f8a133c38180650baa376408a899480870524056800909561afc0318043206a1752021c149025a009403180ad01f2002448a86d109561afc02185510c8e464446d8047056216d485f404781f2191c46d86d1206a0d1c8f090be808710242508dd9193e045489190f1039245a2012c12d029202b4004891509561afc01287010e2a191c74f84cf099610e41d1804305ca376481791851eae465407e84dd20e100960568915004a06b47234025922a03dc07c88db0292002405686d109561afc0aa824712c2011c0b386ff1d3e42fc1d18fe30049059e601871a82ab03e435f815512c23e540b38d3d0e35059e0a480470012245425586bf0dfe3a7c1d1809302fd055607c812d02922454056801d0d7e30dc86586a70dee0ff49c38b3514ea491c53b845882a7420c9f64149815a180c48a8009003a1b4407c84ab0d7e05242a88647095e054c4728c270b4e3f1c0c9823f158605fc1ac835504dd054e05685e302a5052605685e30292054e25587030efa018c26741498012007436880f909561afc47291ad27da133c38a876901d905163b487370baa169a096c605015b4fcc056850b0012007436880f909561afc38a870b0e0615442a986e511ca0dcc91880ed8b4e044400c87a6815b142c7234009803a0a6c14e800901da02b2094c11502f903b62559190815b02b4284801d05360a7400480f9095603b4020804312c2462c38a84ce81db007414d829d001202b407c80ed008e04a470592f2825303e400e829b053a00240768047009202b448a850b231a13ac873908f0d561b4425586bf1ee2168489c8c9f1a4e09d475e8ec71cdd03b60048915003a0a6c14e80ad0a1613ac84780f90956133c250829b0e2a154c2a280f102fe3dc489991c306be18145f940ad81f238f438a8b1f1c8d002614f829d015a00a4004836d1e69034e14e829f25d1002635580f90012309c14e829b003a034c3a88f71226606ac6e940d3815a0a7414f80290e2a0dda056c6ab01f20024613891526f6388c48f829d0536007407680ad0c0a42341a9835f01a503b638a81ab11b502b6284891f016202b414d84ab0eee15d450882c7057e0f54069400981f21c240768f350e420db400440ed8e1203e40768bbf0ade0d949bd40ed8e160dda053c07709a1007600e829f053a0a6c35786450da203e425586bf122a029c8c8801501da15147948e792022501429a92ef138e080c2d08247093e191437a8723193e37641ac8605230903b600e829b014e005435784ab2322245432280f923ea188c325812900920e6c02380ed0b42091c0f58c55256e327c13a918d0cf504a6322801d0d5e12ac053919123ea188c3258915053600541478e47227e13ac285918d1ffe04a42fb85a113721b6c0cd8d650e6503c60788a27196d046e312872d0c51005600a80f9011a4bcc9778245023504a695b8c9f1bb237a2053c01d053a0a7c07c8645014e236c01486af025104ae1c9913e82534ba41ba83b2814f007414e81aa803b007448a80a701ef154c0bf40a7814e142c00e891501f21afc072c72306e1029e00e8915095606bc0bf401d8dea23942d2801d1c8e3a8c00e8e47095606bc32286d101f21afc46d80e5014e0e6c83d40e5803a484419a8128803b1bd447285a30b4a484432286d101f212ac35f80e5003a005c07b936106a240ec16840e58a12388c0c889150dea23942d185a5242219142558129033606ac1e3804923224bbc02293ed025a0394111895c81cb178c30181910b4a165432280f918c618847e88fff094203945de8991025632dc64e91de8257016426b81e48253388c48a92110dea239432286d101f212ac35f88db20f646442d2864506a2180c2f18115048e25844ca41158812327c250835f230903c6655836b173e30e45178ac081cb291451891d50f790096012810501c9009601280e59e6a05fa012c0f7053e009400b801d004603e425586bf022a283407287f70a160b94078855f1c960be4769411580464e843238c62820b029c1d881050d7a03c2082c3d5014e007400b8a0d117212dc01283b100460b440bf928705c9029e36884b701ee47fc082811507d60f949b0837f0c9e04a450681250a6e15c4296850d0a2213ac0b38e4101ee0a7c00b80230da20cac16b8205037a0984053845906c2347c316864318b609345b441298da212dc07b91ff022a14345068167247615d208ac3b1022a0cac01181c1069e16d208aca0d0da212dc07b91ff07621e3451e8f9b053e008c16b8f710381041650686d1096e03dc8ff8167122a142473492f481e303dc14f80230da205547d940d387fe01dc03a807305d2254c8c040bd8a0e01f204acdaf1b621c6a047c267223608fa043c23b1ff1007e27d8e7680233e8c3db400f8e3e004400786c70dca17f40438065003e24545018a31011e016400f89151dee))))) (q (q (q (ReplayFast.packedGroup 6 0x90c4ac411b861601a4036813512e223f408d8954826b153c9f9412d84aa18ec8e6412b80d201b4453889b1146046e29387c90f560952089d17f060904161778b0a81bb037408281118a1e003a082c9db05de04444f280dd1cc2216442b87cd0226243c082812b12d226b437c82ca8227398442c87af0c6201a4036821e822324ac08d890f00d201b41778113060e25a429387c90f560442089c11b121e04b437a811311ce0374390806b00de01a438d92d50a9627044d68893103a37ca096c06900da1afc49589ad13b604ac3d689d68237044c47380dd0e4201b41868e670c8a26b409587cb020a25a40fb811b232624ac0718da68237239c035806f00d2270444988270f16046a095c11311ce01ac0348789023737cc495411382ea0372082c52712550376082811313d6046c06e800f0a1626c208ac511001d037600784eb00d601bc4498e271046215408a8a3101ba2314095891b166e2f6c73089268257003c275806f00d63c7c1c1851112310456037806b1126209c3e688211022003c2758f1f1c4e1c7c35e909101c6149c45188971f22045208dc00f09d61c7c35e8069124222c42858511133a25fc17780e102522564210893b0236240c4c7894511b1046e0378069023504a63e38526822704144e889b5001e13ac2858bc919e222d40708e26820b27ac08981050e3e1af409482ef25f2225a094c3070e3e0bbc14294050a8e28c4456800f09d601ac03480e31be61e1440884c7022b14441c588a882270414210800f09d61c7c35e806b00d2044c177828525f2151c08a85110252037409a878524aa20449b584c30d220aa448c8383123504a60378069118a233446880e1023712141c184c7223210ba08ac06b00d22f2449f831b11b9044e0828421001e1c7c35e850b00d2247449b82ef12064be446a410592da003c38f86bd00d601a408982ef25f204145e488c50a2228c448c80dd003e3a0c09d410580d601a403685270f921f2c3ff87891be6237472889c90c760412089c00f0226142c6784113801e044c29387c90ffe3944285852726161bcc035806d131627245a38a1b0c762422089c00f0a162472088c9d713b504164688a1b118103f600080f100be041431e80e5000203f40558111164a2c3459986c30bde1b5c43d873514520a0433e41118222041607280fd015604145978b0716764dcc36184f90dae21f441d8a290af90416078800100bd03c607e80ab020a33c449180f1193605442f78332820b03f47c1811309de17bc1c38104822703f4055811119322fdc27c91c110ea2fdc0ae8ba2822304442f7833e822303f47c141058c6e3a6207ec0fd020a03c60788c1b257a3032078c295022218f407280f119e22d3c2f4838d1b5a2eb413a8f1723b103c631e838901e104465e492bd1771041607e863d04ae039400a8f8b07620dfc4be8b6681fb18dc05587d281e317a444140ed8da600ba072c0e5041603a2072c5f70c7e245a064c63b15f102b601381aa80bf24540bf80158aa612ac008801501f2052c049837702a5011e049892511f1005625593ed06da004425593ed00be0e8c00480c9008e017c05684ab27da154c9f980f90032023400a92eb163e08f4384886b06cd02b625593ed0aa64fcc48a8011074618146ec92eb0229017e06484ab0aa64fcc00886bf0c8e464402f80ad206a35fa056c4ab2322024c32380f9273a3f8a023c0c900e6154c07c84ab0d7e1be408e80470c8e464404982c31afe02ea023c0ad002212ac0a98119122a032437c855327e6004435f80471afe08cc3028dd90251011e2a980f90956039412380bb008d03962a993f30192004425593ed00121c241d18a7525d608f402b8366819303242a9891501f203940498a1281cb154c2558915002203e40a98a12819312ac1b693ec815b12ac9f6855300220e8c0a9801525d61e82021ceef047d0106170918480230ec44e385450012010c00880ad000244fc3eb8d0f1a560dfc95b8040815b142425581af0a1239a400880e51cce44fc1cd83930a121f5c00480f9095602b40fb932d24b21abc350832906061c9c9e540ad950e44fc072804307360e4c28487d70956032405685a081932f3c5708d0518ba032493f40e58086349c0049205214a17dc3eb915481774e6c1234011922a010c00480f90d7e02ec0088257052a154c07240118176010c89f837f1a5610ac5468bdd0d161bc489f837f0a1212ac0768011055103b606d81af084d02ee021913f231a0e6c1c985090fae002425580bb179e4adc6458a8518420a4493a8c5d01923a6c91383150de23cec68240c981b606bc57040bb817603b4064920514f6305468882910bc23ea406d81af15b5032690282e3019103b69218bfb14c21ce406d81af1589032631c866f09fa10946b986f1252d02ee5188bc9017640cc5d24043a27e1424004800f0d920f5416d86ea804f009c32285a5008502b632281ab031a010e0fa811a8083347c8ab8d26804b00a49ba9412801312ac36880090082142401286a72259009601286bf008244fc36884ab1975010635f84ab0da200740048025008202b402185e30c060f1c3be404395360442020c025015a002400e86d101f212ac0648043122a0124977804125d60114723919127da1c54275817f0226314c250860501e22fcc26e82d7069a23b2021c4ab0d7e) (ReplayFast.packedGroup 6 0x19a42e98e7e8113014433586750ba63b0a028c05107620392028c08900a1046e01a811b1b0e35ec1068d8281cb5094028c05107b2014435e86bf0b1a1462028c0510d7a0c72028cec90e221c4c383870f00a102fe01a81d303a2353a05cc16f0171025663181a681131af46ec40778d7a31fa01ac0770d2a1a74044803526e20d4c03b4035806a172c03b835f006a1af42978e92811301dc04a80010bee2f4461184ff00ee231c0448035050602540008c2327e221d43d980bf25322f4435f8cf725922b8c34c86bd08122b0c133941f12de11e410c40bf97a21afc67b92c902de2b8a04ac7110e261c1c35e86bf0e1e2f7467f80bf151a038404a40bf8d7a0b82044c0770d7a069c044860f05c2384a044c0010bee308c0748bad17a101de01a83b10d7a18146ec82e51d2500d635e85ff006901d635f8cef01ca20aa01ac6bd1a3e00d41af8e92806f1af430b40358d7a347c78d93ab006e00d434c86950d3a1c3c0548075036e37849bb8ef280eb1af432c8d2d1d9d00de03b8037284a06b443d873510ea1a643878d2f218a01d40d48d991fa238fc698860704ea18dc6a9867d029a022401b8bd6811302fc232825b181616b497280890e8a1f94329414d8d7e33ea03ac037284a1afc0d6887519e634c406293d8806f1af468f80370d3201dc3878d2f218a01d40a684751fa238fc739818f07b235da0c7c18f0366308a0c7c7110e1e06a40c78e25039635a405c83e107ae1a6c22e91f4829b1a6438780771d9a11f431140378d3201dc3878d2f0bba00dc76780af88fa198201bc5dd1a621b0434c86bf00ee1c3c69790c500ea09d43888037243621d44208fad0c6e3b442d78bb9199612041bf8c0b08ba08945a740378e1e177436087110e261c1c01b8c3d00a3020c55f40378bba00dc43a81ac806f177438786990c96188c3608d2f218a09d4057820b044a088c6cc8e25006e3f4471f805104b611d431b8ed12182053405c40af908203a447840778bee196476780771e9e389405781590c9a4bea0acc64d1a4902be2fb86591d9e02bc058d2ab1a3902be2fb8f4f1c4a078435f86591d9e3374388870f052a05ac43a884110a24bec4698d57154a0dfc67283f70352116a03bc5f70cb23b3c69882751cba01dc69492ab0c121afc66e85f7052a05ac43a887b10821cd46ab8ce5016202bc0ac40b18c1217dc305829502d621d442085b10336234c1bf8851145a07e45b3905117a502be2d682b680ef193469285f71a62086a03ac7110d321a7438986bd0d7e1c3c03a8077015e02c41ff904b1f8218a46988e5d1d6e197482c8ecf0c1a27844f389ab17b6259c4df89d90d820a4c1084239816a37ea119c1f11a5e36020c9c54f032508a61b78ba0843f0d6c71441938df2064a10ec08d11420a6c1678e3918d20474144421b83da0a5210bc4c90b3a31a2108c4a50439083e0b588750f6603246b38b18841301d403b8e10840f0a847ae4205979231640a891d081e303c430e42038df6368c31d8b4883db18dc0de41eb818a26e20f2ca6b10b507662a7838e828f051c5e440e7834e039a0dec6b5037907062d0819b0f661ad442d87331ace26da0ded34502d506ee1b9893883731b4c84041af92ae1d4a0d6c16b253905ee1849201235e36440bd8963065e0bfa0d2c253126101ae035816a832b1ad4a0541938616457a09dc1a3027506363588e7c831718ec1be4189a44e1a446ea400d82260032064c6370191060e0b588750d6a05ce42d86f1025505ae0b5891502d600240ab816b001217dc36d84fd143e0394543416b8bee1b6c0b584f7018a46a47ef8a3082d72ee467b88cb0cfe31ba0b3cc6f1771055e68b80e516b9055635f89290999054e33a8e88829309ec1408b2c828b002428c408fa226023a09dc63f162104d64ea85ed0c6e06847f287dc825704ac683412d81c22d02095cbc1025331bc08fc6870d16174208dc11b0422085c722411b9c12083c70641138226073c0ed9124822743f48b5405787ca128201dc057007503ae2aa86430dea10443eb9011023e12b4143839520f211fc70084bb032a0b1206ec6b90df901b65d48aa701022bfa02bc05713be1724496406b90ea1ad480c405780ae03744bb8b830f121f844ea405780ae23a2034c1ef25ed015e4f580dd00ae03ac4bb806b140201a40368913125a1aec096406f81c233c2035c06b01d601f42fa897713a6244c037806900da09543d688011c36266a035c0eb122625b4035806d16b224b2075c0eb025201ac0378e6d023503ae075811302fa0c442aa81190295044e08981298a9203ac1888a12823725b44e289b11126209c3e68527125903ae04980eb022701ac03789d3138a266c7288e6d0ff236d44d840eb827e15244e98113012603ac244899a81d70c4435e806b00de01b48569093045a08940758993212e42dc335909d0dbe42d2089d01f207d0416128833a804f02340498787023204740fb897501b2009c12889a880af046c1889077020a01bc034806d0df21bdc45d80571b0a044c6c940579176342c37b86f90126483c02b820900f602dc20e411b80d201b408d88bb26724cd46c2411b81ba0bbc08d8b0b0e3a1af47fc814111ea42848fa411b85de24b438e811b0a9e1af403489451ff204ac419800301c226c208dc92d020a0c2c095811b01c204a44a784f51c4e)) (q (ReplayFast.packedGroup 6 0x82c16189af19fa166446983fb038e00f41c081e100260c0c254933e85870654129815702d621d442085f71cbe33f20abc29b00d63c0431b816b10ea207c42085f70c8a045c71c815705560424082819b02560fdc3fe85b084a718dc0b588750d6a476442d419580622d4206fc2c5116602440d540ab8aa247946184077801201aa018c0ab006205ac03b88748177046408e80930622191c44a80bb01bd04be24b854d081e42aa018c0ab02d621dc03586d3025e0b0c0188637032a04ac07c872304a506a68369088806318dc09780ab006238ec0d442c583ea1ed2161c0ab025e045c0b582c310e904be055816b17b61bbc914403182d621d40358031025e04aa161ca4b170d05ce187855504c101ae076800102d621d442085f700d62dfc72f406b8c6e10a431b80ed000217dc0b58875108205cc2db837f0b621654467887b0e6a01ac0958805249e192c24082f280d703b4000863700d505ce07680010c6e05cc0b588750d6a4bec0c8906315d90b0629d812a82e70b0432580ed000217dc0b58875181618fc42086b5119e2dfc1d085b10b2a20140b942c181da00040b5887b0e6a17dc5aa41818c7a4c320aec2af00021b0c2f886d710fe1f8c0ae8181062e2e520aec5f70d861b5c43a8b8702ba317a123c383045100661608701061e0064123928d05821c041878019047e4e1c69a931d188d006638082c1061e1bd437c82c32316006419042c3a51a1582160d33705621bdc37a834f16d50aee627915d176d0ade0908e2d15ea032c2ac4105823a07dc082862701520292159c6bb11090aae090854903ee1e1c9c0862b09910a9604980f90c8e02ec123839126c232e2144c6470a9a07fa143cc7102550a168bc91730a3e426213fc6bb0e5106ee787851f1ec1053e0a78a168187030c6b340bf8dde02fa01ac0350375076601a81d884f300d449440d1806a0342021c0350085021e01a808684ef00d413f426f806a0e3a135c03510e5098601a8d9a84ab00d48f34253806a3e5a128c0351b6d093601a8f90849700d47014245806a0d22121c0350ba9090601a8ea0847700d46414237806a4f0a112c0350a41086e01a8b90842300d4470420d806a2512103c03506b107fe01a88de83f300d46bf41e5806a1c6a0e8c0350d6506e601a86ad05bd06de3228f01114207dc0e68241255906a60b588750d6a079207ec547025501563f98228803f015407580ab073e007c0d480fd045217bc12b82950d6a260c36d887510fe21dc3e287e3036e30345dc8ccb282e1cc431e940b169e066c095864506221e1ca0c8c50836f1ecc88f8c0114ca32545d5405581d602ac07e82290bde095c00a8f35168a01520d4c0eb01fa245411480eb003e3204279819f0bde02ac61e8c76833f1b0c5f640eb81d6007c07640eb81d600de01b8c2281d700540758bd0803f067c00f800101d7308c54390b319ed007e48a8229000206a400f91b913f6000411b8b62803f00040cf8229122a46e470e887d107603ac6ee8a35003e3052075c001122a46e470e88750a8a06a40cf901101d606dc18793ad02422cf48e88c5e81d72454000891f0352067c075839706622aac2fb90a524bd03ae0cf81a9000240441bf89152372247c0dc80eb26ce316a0dbc4ad0a8a168421984ce835306dc0d441b998462b8c2018a86836f06dc00086d32372376430281b9002a14620dbc1750353067c00085f718462b8c14886c321a23ea20cfc6d30c0a08a42fd86d305c228c403285ba831f1b2c373416f8bda01dc14088b682af08743d041538dc61df20a6c4fb0451049e243822882370e1c11440bf8c5e062204ac035024d020e062818280ef06847f5407580ca3bb2028c19f04ed008e2d2802303fe0a8410382c523e100de2fb8037055e1b0c12b86d710ea1ecc5719057150d00de157825717a100d602880bf07c602fc02883dd006e00d435e8075076202fa03acd1f1d9e39ec3368ec0806f014499b80bf00ea014401a87110e261af4387808307e20fb41fa928d048e117401b860f1c3201da041c095010601d402880350e261af43878e210c1e4a3412340958e1e00d4389814d048e01d435e883c80eb025402880350e221c4c35e870f00ea02fc2fb835d251a516417288cf08ba0fcc1f88ec8817f01940284075817e014403a811b00c901d62758051266e00d4389870f00ea50b4123823f08fa09ac6f1411b89d601441ee8e86817f00d4389870f00a24cdc0b08431047e1afc05f8b31251a046a05fc1531b7a00d4389870f00a24cdc0b08431047e155c35e80be82a700d4389870f00a24cdc0b08431047e155c35e808302a602fe2c180bf02ae09e42bd4153806a1c4c387823f0d7e020c73a8e211cae083450f8b4f01c22c020a6d28d00a1039667889fd179102fe35e86bf0a31025602886bf012a3a2405f822901ca0efca178e8481cb2f1c05fc05116ea00d47318153012b01441ee86bd0c0a1af47024089877a08a2028c0950112014405f80e50d7a076c0e7941d1c7d02fe01a8089012a1af471580bf283a39ea072cd611a8e02fc3368d690b8a35b204ac089006a1af42ff8d1f1ad239ec0e78e3e811300d435e80890bfe347c7e88d691cf602540ea8e24812b00d4389870f030e0252044c0e5011201442e585d31d8219b476740e5811200d42e58e7a811300d404480511ce2) (q (ReplayFast.packedGroup 6 0x4aa164c57302550b1e2b3812a824b04940954121824204aa162c54902550b0e2a2812a846712cc09540bb8dee04aa039c073017506be70381ae842f42c410b421d8c8a08ca0dcc6a90371073678081cc80e301c410e42bb8c6e4f6a06cd0b101b1094e1858252856f40fc2ba42ab8d92289214fc6b713010a7631b93dc852b0c2490a40cd8bca0332144d3e30fe90a0e31b823e84f717ac1144273947e02c2136c385045109a60d681a30379099e91f8dda81570c240118091087e02aa130c4850451095e1f4803c84a70a8c2d9425197b232020cfcbd9033d000600082ba847f000469340e78002039a0a3c001028d01b6000806c847300045464211800234aa107c0010c1d08260008860840f0004436420580021f9a101c001256d08060008df483ff000462b41f5800249aa0f8c0010c8107b6000886883d7000469641df80022e4a0eec0012771070e00089ec8383000461941bf800233220dec001168506b60008ba8833f000463a419580022b220c8c0011531060e0008b84830300045ad416b800224420aec001192d05660008cea82af000463341458002346a097c0011855045e0008cfe8227000462140f180022c72076c001189d03ae0008ab281bf000457440c980022bfa063c001154d030e070915c816300045ed93b918de349a056c0011379022e0008b6c807b00045ee403785f245f2018c159016100b6256812a803f1be414d81d0803b1534130401385022fb2000c02d00024a8400e801f0062004c35a85f7035a21d401e80370906216a01bc3110aaa024c939803726c206ac02480df011500f600985f7035a21d43d9803d0f8a1ecc00f802d003a000462f80c317a100f601680010812066c62f8d6717a100de32285a5187607d411981be803f00b400e80310dea0004369801f254200dc2fb863b005e031c321803d04aa03c201bc00116c5007e06380310c8600b400092a1003e05ac43a87b30bee007437a86d30d6a00bc12a885b01922c645ab820318da23fc50f401f8da600bc0b588750f66007a016c02d006e0a340d3801d006210241b28250806f004c00e8037015a1b4c2ff802d034e0b849f040ad84ce070c1369406805b00c40fb8645003a04c400986d31a3e17fc14b82ab035a21ec3cb80eb243e00b444a80a5015900b60cd81f70416181c13a8283046207740ef890d069a00b489840eb8da6004c00085ff0062191401b801d0616023c16e8d210bce308a01bc031003a00dc18593e5032207dc10e92f7018b0a2c61a4037832203b200ec001006e03140a28031000205ac00e88750f6603ac2d0819b022d03ae01880c5003a17dc00980010da623ec2ff902f01d60b94275819102b903ae00088fb018a00c437a86d3209240bc677828905c9031607685f7002606b443a87b3018a007e00f80c6818b17dc00981ad10ea1ecc0008bd111f603a4156401f806200043eb801f0322055c5e8829318bd02ce13d82811651020e2ce8209016607f43ab404d8c8a16740f88d2f0cae09ca009c01300020ec407540138226031c0628083053600c48588113053e0a3c0b588750f66167409781830e660a9c0cd84090b4201341888013011607c40468bbf047242c4322859d1bf63cbc209412f818a020c01890b10c8a044c14f829d051e1ac40b588750f661bd42a181ff028a0a9c0cd85a104de15ac134812e828b00045e8412f86220a9c0cd8324822700c404180c50b3a08240a2812f022608a2097c643073204bc5df411381060a6c0898181000233da0c0c5f709e605720a2c0010062020c14d829d018a044c321828f02d621d43d9859d0dea1b4c100802f082209540c180c9041e0aa459080e30cb5044e062854d1cb10316041828f02d621d43d98157018a020c0c0800900021b4c65191710da6181401886f5044a155439180310c8617dc37a86d3028a01948c38f7d057a081c0894181853617dc00087d719de057600092a103d5055e0008b6326822f42062c0c701060a7414d86b102d621d43d98001040a4a840e080c50812066c0d5804927da055c6b38c3f189213bc7e5415790fa20ec0008bb1174a13bca2240c581060a6c000816b10ea4a840e080310c8a1bd436986b50e46216c3a880c4810700c42ce82110dea4374041411791f60ab2063c6d3119e00ba03bc4a3094a01ae15b812a807b1f5c00f4031852a05ac43a800124fa3492009c6450faa08fa000c00100d6005412b8077000317a401e8acb0026095c03582950c8a0a5c0008031018e067c08b82ab171204ac36c8a46822f2b2c01880130002031c0ae8bea818f18dc565801304ae01ac14a8645052e00c460086c30dae21fc3f180c7062e3112063cc010d860aac818812a807b2b2c01e40138bee004c55d80c7022e055c009816b10fe1f8c43a85f7006218dc622819505364f6403588c90ed9031e0098031018e335c01890e70379031e0b58875108217dc3bd86810d0e031a08bc0130bee2aec0188409006217dc0b588751082045c0cd8e5f19d1045e0ab801302d621d42fb8031022e311408b806b0c8a1bd44208683030231640cd804d03fd065600985f7006231dc4858a4e82af1bcc0f640c782d621d41c492e5018d004e009803d8062332a009c031032a094c0ab829b002604ac51c821080270654129815705360b9c0b5887510a2207c42085f700d6) (ReplayFast.packedGroup 6 0x2416186f10aa2152c4458335107606b402f8146807f00d42a8800903e2154c8c6823f05861bc40238109111600fc3c48239027204dc06d806c808f00d42a880090aa6026c023405f84c215f201fc5530012154401f4047806a154400481f10aa608fc023803f818e00fc0c840478012083c023403f832a068c16186f1007d011e01a8551001207c42a9823f05861bc438c8047019206f401fc03f0665011e0f8918d047e1bc4023805f05360bfc5af9241062a07841ce819e80bf060c11c80db0102495c933404783e204347d387bd00d900d69f98034807f0dfc89f826c806b24540048201047e1b4425589c7099e09ec176837f007e03240b58181060e011c01a80f10de6290c02f87f1106a08a4a22800504d246442578bbf03a2165476d405f908226942d788d304d2084405884af1559011e06482070afa22ac41b403f807a12ac267837f047e271c13d81a3149a21243dd82a70d16288a01bc0eb01c603b2013c3310f7900860138037004a093c010802d9a3e17fc17080e6804300dc012802d0572008403e808301ea02e2016c025006e00d4127823f028a04bc0ac85ed019a122410883b1005900de0128175005d00d6012808a805b1814250820f034e43c2010c6f90042095414b807c804f00bc012c02d02ea009408c811d004e00dc01a80b1007e0cb403880c4807f19140108eb11122029201ac025005a05d4013803702420464084823f006a3ac444a805f00e500d63038025004e0bdc0168175006e048408c86f900420cb436880470a9e05d43238093112a00d46cb8afd007d011e016817500be08fc0128121021201ca013c02d02ea017c0138da9190e07840f7823f005a05d40128121015a011c05881190212008435b90b90b321adc6c583f702b2124c10c4027804a04840138047894a045a013c02d004a04840848175047e009c41080470162191408283f71126045a023c6b70c62502a013c03d004a0bec1478121021208fc35b9255004e02c415390b903362b0c0ac4027a4aa00b401e828f004a05d491086450042009c3d04025805a1be41858025060225ac17f82a302e203ec2a7814b045a07942c7858926ad0096016807f004a162404a4025805a01fc089823f02ea144c0588599015a011c0128253007a07840c6884f0de20aca089c16d02ea00842a7830b011a22240898e7d08f60b3a012c02d02ea01fc28980ad008e0084012803d076a02c410881eb03ce056203fc02d02ea017c03f411385360bd4758823c80ff00b42a7830b067e0c5402386f1005a05d411f86b7040601fc128802d0406011c3788175047e1adc1c4819e80ff00b40ba823904060c54023823f00fe0a6c1818e3903c202c42cc818d10a6216442b884310221f8c40088d30226465c0df8c8107f610b433a8342822700f40708341190101fe0168175022601fc0238021061639f45f882e30d4a1abc15182f504b2411c07d82f1050a47fc1cf418d838e0562089c171005901fe0168171096a011c3588e39005a05d4010807f02260c2c058830303e607bc0f081c3011a00942588f110c9e063410882cb02b106360c683af0409070e2a7814a831b0b94142411386f60bba03fc6b1060607bc2a7830b0c8e024c191849327824832023c02d0a9e011c119812a808f00b40ba80210616153c03f817105a2011c167818d05bd01fe2a7830b06020bfc0f786b11bf60b440954047805a05d4089851323f900b60238159028a08fc35b807f005a0b140e1872304de0774119801505be08240f441c3805a0b1403f80cb819602f611982c9025500b602381450de200b4058815907f608fc37881590d6e227400a8208805b01fc11f804702b218f4016830b0c8a07dc71c8301051e0c5410b8257007a05740cd92350f2101fe016811901b204840848047047e02c400a807382b2045c104807e808f070c122824d0e460d1c08e85550c8e00b437c835703f202f444a8fe300e60bec02386cd04810d1e2aa80930616052a016c30b06920484162802d02b20cfe049814a805b0d241628121042208fc211833f069602c40f58347080a0fdc016820886930d24058834b847e09140ac863d0c8a08442cb814503861be419f8d1f0512218c420911111e208240cd8751243e1c8a144c1f704a6191433b872f0c9609d4052c0a5195909160fb86450df2024c2aa824d112a1c8c1228288869308440a2823f06160d240ac8647152a00f44098015022e424411c434987f60d1e303823f0422165c19f81eb1a3e426a0f3c6ef12f6079a165c03d0d760fec82742c985920b2c720433f89120512089c09306221554090814a810349a409e80f10102044a19dc67114ad0ac648a8175022207b20a9c1ed001e0ac41798152835b06b406d819486733e047b98f14866b000c58d806c86671adc1dc4331847e068401e402d805a0b7a197c5d91a3e145c36585e50bda307200fc6d1003d0cae11982c085cf03f416e82e680ff129403f405b8776016a114c3cf04510ca61e08228864b0f2c1144321878608a202cc05904510c761df822886370f14114431789ea08a2183c48b04510c161e4822885fb0f3411442f989da08a2179c5f904510bc628d841c85df146c20f42e98a3649ba095c53d02550b9e29f812a85bf150409542dd882204aa16ac4150255048e091812a85a315a409542cb8ae2)))) (q (q (ReplayFast.packedGroup 6 0x240308ff7115e40a41948074800b00047c48023004a02040d0800500760184183806700024a84040800f09d6062405f8c59113e0544689898d01fa2192030c00105d6003c27581628077002467b400581020684002803a80470014040806d034200ec000808100da06847c4800900e601845338065004501860008081034210847c48005001201bc5758c1500c20e7c5fd8247205101be000808103423e2400784eb0e3e0a4418f90a3048e024444f806f19a10246033800080e700042108073106a1ecc40780010102003c27580091ff60aa489e8c0480e700047c48307001e13ac2be406d810200bc0bc806c80df03f4125406d800200bc7c48ff7078e3bb402c8a86805f0024002808111f6047c017403b801223ea017c009000a0204013cc6f11f50096000800f0b1a00145ff402380b23bb2002c00100da1c7c0ba8005049a0244004802314fe32cc037902c8047000400281750012003c03680250de21c7c4ee85d9049a020427583070afa20d441c883b0ff6203c39a81330046332c4d98b4f0c720a2467e826304da33da011d09100462992012c175004a148c16281210195009618782c5024202f419381fd0601001600080730012020435d800f09d600145228a6f117e1bcc6fe8a65166e00645458a1f017e00ec5434005800201cc0048081001e13ac38f800518a2038409680bf106a3194a22817318890016039802f004e000437989e30bb2002404086bb001e13ac04e800101020a4c37986bb001e13ac38f80e1004a1dcc9a38005005249549474027800202041498009001e13ac38f8cf7018600943b9802680e7000400481750102003c2758cf118b20a4c53f80e12146045408d8d16804f0014013402f800205d404086bb001e13ac0178a45147629fc3798dfd14ca2cdc00c9367013e287a017c0010102025c2ec800902ea1aec00784eb005e01cc379809b19e2027609d8dfd169e0064665409b8002020404d800f09d60384851806d023501ce000800902ea3164628811500e5026e149829117d100be0ba8d1700020024040871f2542308c67b93c9005e4ad204bc99900010246000811502ea32fa045c11100010066000871f00320892030c54d00c1020e13d829880e718dc08d887100e50186000889900ca0182040c001001e143c08a8bc9060e00040078a31022a0164040800909d62f445dc811b0c6e08a472d87f08103000408a82f280ff01641798f7880df01bc5e4407d8002011c10f407b80b20bcc77c406d822a0002023c001022a019402380618012054c58240478002278c34f8215008e018400c8065034e00f46aa846f07ee34049b28d58808f018c6aa83f7069e01ea01ec77d1a720c746a04037806e00f4036807d0636011c789407da332147c854406d864a0c740dd403d807a0c9418e8f66807b3ddc18d91a0806f0ce4376832900d900be05d80278c5a00a2012c0e1025a041a010c0010326083425040179e7e0c848a3401180f611dc6804001801200f4000801102ad0006000828303da4572000c001005e00940108283004d000600b802f02ea0094141915d18b200040ff818909e208e2017c0110116062c0ab402180fe03b200bc017007a00840ef828322ba01f200bc021007a1aec1418081005e005c0ff86fd0f7600da040c19b005e008406f803d0d760a0c00b81ff0dfa045c040864501c603e44af407385f2046c03940818506008408b8011007a1ae405886ef0dfa1eec06f928502ad008614181170102022c0108157031600f2040c1f5002e05740ff80f301b901fe070823880fb00440e0401586fe005201bcd67006e0ab2039c27b0d1900a618782c503c9008e12382f920b9006e63181872449005e0398017186a07dc184801b25ee0a2a00bc07300360a6c71c81f706124bdc8fd88a10c8a0a5c0128023002e4eec16781b71f620b5435682c1280605ea011c025012e01cc3228297003622840fb82cf081611f4313401b8036009403981f70c8a0a5c11f830900fa25d48e1819b008a008c3a39375005238e414a812504221bc414f407d80360094039807d047e2b4401e89f301be045c0978aa902b1006e00d80731b9e30d200dc02500e612e484f861b010207dc64382a10546427c25c847906120c0403f812300360244053401b812e006c7f7407f83ee321c151909f097211e418483010c8a03649dd91f705ba470a03ec1f70c8a01f4357862900fe1abc040c309186a0874145407f8c8a02ac133407d83ee191418481651b523b547588271238630d4055862680e702b40ee80b1047e1adc43788450b32229401e407184660b1c44782c0806b08cc1638a1080230084008401581fa0b742294011802200f40bc823e802307b4004c0350022376448a803500120044183814480132454008800917fe01c40048035047e004400a802100e601f47e2837f02ea10dc24f80b708e6065c139407d8022111c79a8cbe80e700d400a802e80e30024008891509410026004803500221812020c26d2345002601a8009008101b685a91b10a3e46aa016cef520820bf48214011802200d400483b10059017e86b83051e31011e7b6851f1eed00fe183812719a100d6285800f00120b6c19e4009806a152c004850b001e03da004c0350aa200240f8918d0aa61c0c36884ab007e066c04e827902aa44fc27582390aa6) (q (ReplayFast.packedGroup 6 0x1419b40df800a05da06ec0052439036e0028de481b3001457740a9800a02a2066d0770001032e9b780008193145c00040c796160002062c8030001030e002937a8183001470f40bfa2be000205ec213000102e66af8000816f001418940b58a220002058c6e5000102b636f800081571c7400040a78d960002052c6c90001027e3638000813b0014640409b800a31ca04bc00513e9023e0028a4e811700145c74081800a2e5203fc5fd000101f6002828c80c71b8c000405b8dd6000202bc6e9000101260028c8c808b0014648402d8dc20002015c85d0001000e000802d009217f4031805700fa40840019039005601fc77a8a9b0356011423a80f9039e402c7e88c631b024132015c05700564cdc77a402b80ae061c805807d039e4082001c07d2042015c03f8ef50006061c0e7900a80070004016804900ae01fc77a936100fa408406083f700c6082c011816303563a8c0158045206e000c81e851d0e921cfc02d81cf0202402c3c78fe080ff00b41f1804880fb0014000805700c608bc6088dbb15e62c2c01440579ffa01f481080490bb200246dc807f0342015c5dc407f800a000401680490bfa02a48228063006219146d9900b03960f8c77a407d800209d47fe8063005a01242fe81d503923bd48058fd1251a08f2031c005051a40840d38ffd000a0a045774049a08600b40318577000a0124579902080c717b400092870bca0ec4688404983b6075c77a93371ff900b60028049005a410c0318ef500fe01f400485651ffa075457e902080ff002401690430b96402c02480631dea0db496581cb1ff901260009037005a410c0b18321010100b600080050bb200b4810928715e500b603f800503ae3ff4045903700920db41ff85d91b76008c6e485cd078e00b4269823b05b5022e18d83c71de902060328ef480ff19ac822407d8002058c1908319206d01ee0028b26805300140144077800a0b6a03ac00512ad01ce4e78bb080df00140d7406b800a162a02bc6370cfa4f644314053a50e0002013c00100463de43718f7480470004011802700020024011851100d646141ea91752306014c81684bf1462015c01c8a6880d70004591802280cf00146a5808e80af014c54340278bfa4dba011c001000a009c01180571ea625840338a972055015e000800500ae008c8c1832122ea47ac05a806702f9015e00080232306357c0328f53064245d42e58007080e00244574023800a0004011800100ae01bc36e917500123a2c035406fa2ea461418d80651ea5015e0028d511ea6015c8c281db03a6452c6ff800680af00040048e8b0dba015c036c225073d015e029805680d7014c02b82250675017e18b814d19e1014e02f80531ea50186002817e80bf3a2c02f8091000a0004032928d02fe381c0be9395152e057c0c785fd0369017e3b08065205a41bc07f83e12305014e029906f205a040c26e918280a7014c26a4057800a282c56a4047800a069c0748149051a017c01f4041800a069c0748149051a383a01fc005034e03a40a4828d21b100ee2878000805f00246788bc91a2e046c13d93a4805337941454015802a33da013c001000a008e033817e802b005467880190de2059a00cc001000a0a1a00ac0050c6e32044e789d50bda3e14378868711c61f7424084891082332c88886430029003e0028c81026a2ee2002c001004e008c0048115001e299c0028b21003223ec017400f80020454011800901020684537800580020bcc0118009011633c41838005001e1b8c02c802921e20fe479240298002008c004808b19e20c1c0138005001e1b8c0d383c700322ffc03f40278002008c004808b19e2001400786e30102009c52e8cc5034217b408a8307094201fc1e390f0804f000408a8001004e17b40118009011633c4244800f000a1b8c250839f0081009e00080230012022c6788489000a003c3718a67022a1284032807e8047000400282d90102008c37886f3004e038401d8a45061e0b140908029029601e450f8221147500ee01180270012280a013c0010d161a24040913b001d008e01d8001004e020401180e100120ac4071800f09d603944fc88fb071217b41b480468077009c040802301c2475401d803e808f20d4a22403f804602040708a868053000400780050dc6011c38f80290e2a0c34002812100d6052c358822d128100ee000802300120204070802700760454338403b8002020401180e103421ef452285ed0076003c27585b7108e205403b84c08077000401380050102008c07082b1001e1b8c0d3808500760de450b8a15141e17b4244838921e2015c875403b8002001416c808118de28d2013c0810046038401d803f0002002415880810e3e02143de8a45049a009a01fc0230102002400c80268077002404080e10c6e33d400c88fa8047000400282d9007618ec31b8023161e0004316800f000a1b8c04084eb063e2cf407e807c80470004002800f0dc6011c316918f09d6020431786390c6e00fc18f80fd0116000431b8115004500fe000800505b2020400784eb007e03f44c68fd3102e1eec15482ad051e066c60f8be5212a36a201fc001000a0b645fd403b8002003c2758189010100be0008005001e1b8c012c06500f5008e250803f0002001400786e305e6410a002c001000a1c7c1554005805e00040028f89004a) (ReplayFast.packedGroup 6 0x1fc0328063008d0036004800b001a4aea008c28100250036237801d00360034008401d803e0014005862d0b8a4d9c3ba80ef00fe256c237849f015a0074010800c803b001400581a7015a007403f8065016e37ec748807703f6034c135401f800a002c7af807f0902019403185d9020e008c0d3801f21b20c8478c4023800a041c0058f5f090217640d3801f000a002c03f80651a6a11bc0279207015a436c86980ef088e2adc86a81e50656147c842815b02824eea00fc10b01b1006e002800b00fe0194056822501d602ec0878a9b28210046002800b00fe32fc03b848100ca018c06f80dd006604540ad8011146200548eb800112d629148478293287627fc0b78096801b0014005806300fe03d424f920701ba019403b80db0066364400882e71462005400081cd148a2abc502400b800a0034016801b0056002a00dc005001a006c01b802d003e00ac03082c50aaa154c2758022806f0014022801b001a018401d830b00d6044400f8fbd02821c1438b81a700ea027c26b803709ba0b5c35185d7046e04ac6ba8ab12466265201bc005001a00ec3828037008900ee002800d0036044403a802d007607949518fa506ea340201dc03b000a007c0d3801b02223ef40308995251a043201dc005008a1c04006803789a6046200fc009000a003400d807500c200b4035801f11f24fd4112401f801a007c1e9839e803f0014006801b020201dc03580610622030c03a8111005a027c05a8065003e134c26e84d7076a046416b8bbf0bae023432f8d8104de187c1628143006d008e378855d167a008c08e8ebc804733c499180231f0d007e002803d25464fd200dc03b001b001403b83b100ae027c05880ab0202018465f82a50012006c021805f003e173c006401f8012027c05880ab197e015c0808061054a010c02f839f003601d4088870b0dfe007c26f8d9f0656086c01b815b027e0ba461a865f15b1010e1cf833b232a0bcc8d1401f800a027c05880ab197e002402b810100c20a9400d80750e1a1c2c37f8709003e07440218119057e07845f1861f1422058415b810900f228c402d8a4480af027c05880ab00c2006c1d88cbf008d012e4f7803580b23bdc775831701ed004600881a700fa078a008c009000a01fc0568035002200a42e58015073e0c5c02c805700463d9201ac035044a191c03080f9014500d66a2935117690046002806900ce245403f839f02e202b40ec8311022e082c053803509d20ed42e082ef0b96171400f807101820044063823b045608b4025407180fe016403f85b9055e01c418b800f801e33da038cb13184a0694799406980ce153c188811700e204140348dfa80e31ab405386a90622019c2a7807b0296035403f817105d201c203dc00500ce0c4435480c7015a045c043808d045a06640dc4067801201fc65f81010b96017c033407980be32fc0808067823a23aa02dd1d51391015e77b9023039e4032022c0770009006601480151b5600640228a3101564a9c1a28a450fba02548ea93d8808b00646d58015023e039c06d80571fea02ac1a287dd0f061ecc40793d9027a0ab4316807913421ccc00e8045044e0b747ea40579b56066c1a287e30fba1bf43c192910c5a35aa00ccdab002a069c7fa8085068a1f743c1880f27b204f43168b3d00f20064022cfd3232e0c5c1bf84da8067082c501803300fa09f46d580150c764f649be4033811e018450180810416067415687b7108a00cc062807d034e3fd4059911d00f500ce15687b9102a027418b8fd3003100be873826f1679008e19d811b048e3ee200bc8350ce5001600280b5002d006e94680f2800b005c03380050012032c2ec801b17ae33ec69081a102f212fc916401b81220024090800709e22ee401c8cf6800f2a1c01c8a30800b005c002802307b6032a002c017000a019c05491891d1e01f410584810cd219948c38009017a0244384801b000e096c017864d036204841f183d509122fbc7aa819b044608c48978fc90eb21d2c6658c2d175500be5eb8c6f1a41005e048802f197e048a002c005013e02e403f80570e121c2c055802f0012005c140830700920274011811b05f214940199176802f001405c807f013e015c0558009005e453473282f90135001607d85d9000a2f5c0228d21050218dc7328d70800b00140488110800b00140729277020e03a48674005800e06cc00b805b014e00140b44017802e0f8c3004017815e333c3d48007036602840788f3f002e0f6c1ea8023228e040c00381b3014a02f404887090e1604842bc914f02c2378c272826501ae033a090cbc90072345a081c47b08ea453c8a48579110e040c80e40178242005c23791ea81e30014078866d00460f6c65f40e59fa2071493b80a7244a015a033c07f017100ce667803321c5006e3868fd1007e019c7e7801a81af0b4c166829b01c9035606b80d503a1048e18380228243008c1828f3e823f1ae400a411d860e00ba08cc2bd0485026e0b38cf680ab015467b4013813a046c123809a800b00140094001829e000208bc005035102ce00280b2822b001426c4113800a41ca088c0051c0d04360028a12820f00140a44105846a0002051c0a3000104060028af281ff001457e40fb90f2000207bc0050f8503ce0028a9681e32a7400040ed800a3e82075c00524e5039e0028dca81cb))) (q (ReplayFast.packedGroup 5 0x46c5dc40199462002431b8bb9000a002c00185d900b20c5c00c806500ba01b47b2401980122ee45018dbf0d19004e13d80830f2a0142007c07f0009000600280010c0100160028013003a014c0074005800a28c4543804118dd004e002808f000a47545188053150e1b3c0b7400f81260c442aa810c801b006403040058012001400980e1001d0016022800500360202002c01d001a0c5414d80530616030c0528001000a01bc16b401d80a6018200dcb870de6273c5e8400d80a60184006800916022ee4040863b0d720104949400d8012014c5e48311177202042788281001a12245d5855501260432009c01317a2006c2bb85ed0026020414081012049006e0048001003a006c00980a517922f5c5dc80ab01920c5c04a8ab91755007600980a5004a032400f8021016a0072010c009179213c48ec8072803b004c052802501922f2400f904900421ae45c382810de60072010c0090bda2ec200fc009002602940648bc9013a13c400f80b52091007e2f6808a803700240098bd11772009400d80090026157431b8bc909e22c04040827d068a1f748359320803b16a4990401b814a032200bcaa1025a005a009c01300a600241408179068a1f7467b812d09e2345a009c179009100460c486890d16429a006cfdd0af9001612e8004801702b4002400380c60012000c009000a0004006800b00fe019403185b9073e17142e585c10026000c00d801f003a008403e91f9022603fc4b2825f0416092402691fd00223d6c79c8c19034a0abc15a80d11e0d004618291a5226e46640c28d5d0c1a11a400840219e860c148ac401fa22a0c14796401d8006002c03f8065001a00041cf85c5039e3d8c3368f6a80370014001800b00c601fc0328001073e172c7b291170036073c8ad401b800a002c03f8001073e17140018063234e00342e5911704b6467c23285b904ea01f48fc811301fe25947a2820b009a06148fe919b1aba1834008c7a50fb2194a001c0050016018c03f80650002172c2e280110006006c1948f491e663dfc03e91f9022603fc4b2825f0416013479e91fd030a3dbc64293131ab9006e001800b00fe0004032800d0bb2009c02c833a8007002c03f8001001a022400184bf00a9004e6a28d41011234e2000c005001a002c03f806500c6002400086a90d5635146a0808904ee34e404c90ec8003001400080130012002c03f806500c600a4019801b009628c2000c005003a004c004800b00fe019403180290066006c4f780350001006e009801d0a9a006c32380ed017d0076009806080370014005807f001a0194056806300c202540234013800a002c0568225001a) (q (ReplayFast.packedGroup 3 0x2b8c00582af0b72153c06690a5000a004c197865900620054017827e802b002c11283ef1a99003600482810262005400180e30019006e00c8b630012041c00c8003033a2a1c67b804901c2394c156400b8016001200cc0390005004e300800480072f440028019000601fc02080e9053e2f5a001c01b0236020400c8281000a000c2ec803f01d22c0414e83050025006e00480190c6e01f40d3808105021adc49e8e0f2641006600d8005003201fc0408bd70b5e212442087e310c60aec325864d17b64d5418a909f0eaa2e1a00dc009000a002c5dc83891756006c37886f301fa092c5c3401b939e020200cc0090032) (ReplayFast.packedGroup 1 0x2003c0028d210252000a002c019009200240018019000e001467b8d1701c213c4008812d0df61f7400b4005808a0034001801b0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37108 : (runProg 6 (evenMask 217) (s37108,get4 s37108 0) p37108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h72 h74 h76 h80 h84 h90 h99 h107 h114 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s37108 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R Z7093 u74 74),(R u1 Z5 1)⟩,⟨Z1070,(R Z4747 u76 76),Z1070,Z1070⟩,⟨Z1893,(R (R Z5463 u63 63) u127 127),Z1893,Z1893⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6284,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z267,Z3866,Z7289,Z267⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z4889 u76 76) u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2030,(R (R Z5616 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z6532,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z555,Z4223,(R Z7588 u28 28),Z555⟩,⟨Z1497,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1497,Z1497⟩,⟨(R Z2264 u43 43),Z5819,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3197 126),Z6752,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z811,(R Z4491 u114 114),(R Z7757 u28 28),Z811⟩,⟨Z1718,(R Z5335 u90 90),Z1718,Z1718⟩,⟨(R u80 Z2484 80),Z6052,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3451,Z6881,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R Z7123 u74 74),(R u65 Z30 65)⟩,⟨(R Z1102 u30 30),(R (R Z4787 u76 76) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1923,(R Z5497 u114 114),Z1923,Z1923⟩,⟨Z2764,Z6386,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z303 7),(R Z3992 u76 76),(R Z7360 u28 28),(R u7 Z303 7)⟩,⟨(R u121 Z1279 121),(R Z4944 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5662 u63 63) u127 127),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u121 Z2955 121),Z6584,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z635,(R Z4283 u90 90),Z7623,Z635⟩,⟨(R Z1578 u63 63),Z5237,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2313,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2313,Z2313⟩,⟨(R u126 Z3306 126),Z6801,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u20 Z879 20),Z4563,Z7809,(R u20 Z879 20)⟩,⟨Z1760,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1760,Z1760⟩,⟨(R u121 Z2548 121),(R Z6114 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,Z6909,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R Z7163 u74 74),(R u65 Z64 65)⟩,⟨Z1125,(R (R Z4820 u76 76) u114 114),Z1125,Z1125⟩,⟨Z1959,Z5537,Z1959,Z1959⟩,⟨(R u62 Z2792 62),Z6444,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4055,Z7495,(R u7 Z340 7)⟩,⟨Z1372,Z5000,Z1372,Z1372⟩,⟨(R Z2157 u46 46),(R (R Z5707 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3020 57),Z6682,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z681 80),Z4344,Z7676,(R u80 Z681 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5264,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2346,Z5968,Z2346,Z2346⟩,⟨Z3355,Z6830,Z3355,Z3355⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4643,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1831,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1831,Z1831⟩,⟨(R u99 Z2642 99),(R Z6162 u74 74),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3577,Z6986,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3825,Z7226,(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z4853 u76 76) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z5577,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6492,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z456,(R Z4100 u114 114),(R Z7526 u28 28),Z456⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5045 u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5743,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3116,Z6729,Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4400 u114 114),Z7720,(R u80 (R u71 Z740 71) 80)⟩,⟨Z1650,(R Z5301 u114 114),Z1650,Z1650⟩,⟨(R Z2425 u63 63),Z6010,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3417,Z6857,Z3417,Z3417⟩⟩,⟨⟨Z1023,Z4696,Z1023,Z1023⟩,⟨(R u99 Z1853 99),Z5420,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u56 Z2671 56),Z6224,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3618,(R Z7048 u74 74),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7101 u74 74),(R u1 Z12 1)⟩,⟨Z1075,(R Z4769 u76 76),Z1075,Z1075⟩,⟨Z1899,Z5469,Z1899,Z1899⟩,⟨Z2723,Z6354,Z2723,Z2723⟩⟩,⟨⟨Z271,Z3875,Z7314,Z271⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z4894 u76 76),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u56 Z2044 56),Z5634,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2943 57),(R Z6550 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z599,(R Z4231 u114 114),(R Z7593 u28 28),Z599⟩,⟨(R u126 Z1535 126),Z5212,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2270 107),(R (R Z5831 u63 63) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3201 126),Z6758,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4512 u63 63) u127 127),(R Z7765 u28 28),(R u65 Z843 65)⟩,⟨Z1729,(R Z5341 u90 90),Z1729,Z1729⟩,⟨(R u80 Z2490 80),Z6060,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3456,(R Z6888 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3750,(R (R Z7129 u28 28) u74 74),(R (R u65 Z34 65) u67 67)⟩,⟨Z1108,(R (R Z4792 u76 76) u90 90),Z1108,Z1108⟩,⟨Z1931,(R (R Z5505 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2770,Z6404,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z308 7),(R Z4007 u76 76),Z7372,(R u7 Z308 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2102 57),Z5683,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2959 121),Z6600,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z647,(R (R Z4292 u90 90) u114 114),Z7637,Z647⟩,⟨Z1582,Z5242,Z1582,Z1582⟩,⟨(R Z2320 u46 46),(R (R Z5865 u63 63) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z4575,Z7815,(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1764 u114 114),(R Z5371 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2561,(R Z6124 u74 74),Z2561,Z2561⟩,⟨Z3530,Z6920,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R Z7168 u74 74),(R u65 Z71 65)⟩,⟨Z1129,(R Z4828 u76 76),Z1129,Z1129⟩,⟨Z1963,(R Z5545 u114 114),Z1963,Z1963⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6455 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4064,Z7503,(R u1 Z389 1)⟩,⟨Z1384,Z5010,Z1384,Z1384⟩,⟨Z2183,Z5715,Z2183,Z2183⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6694,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u80 Z693 80),Z4364,(R Z7691 u28 28),(R u80 Z693 80)⟩,⟨Z1634,(R Z5271 u114 114),Z1634,Z1634⟩,⟨(R u126 Z2384 126),Z5980,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,Z6835,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z971 20),(R Z4651 u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1836,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1836,Z1836⟩,⟨(R u99 Z2647 99),Z6172,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3594,(R Z6997 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,Z7242,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R Z4863 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5588,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2884 56),Z6500,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z464,(R (R Z4119 u63 63) u127 127),Z7541,Z464⟩,⟨Z1461,(R (R Z5056 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u107 Z2238 107),(R (R Z5749 u63 63) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3120,(R Z6735 u74 74),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z748 71),Z4415,Z7725,(R u71 Z748 71)⟩,⟨Z1659,Z5308,Z1659,Z1659⟩,⟨Z2429,Z6022,Z2429,Z2429⟩,⟨Z3425,Z6861,Z3425,Z3425⟩⟩,⟨⟨Z1047,(R (R Z4719 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1857,(R (R Z5430 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u56 Z2677 56),Z6245,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3633,(R Z7057 u74 74),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R Z7105 u74 74),(R u1 Z17 1)⟩,⟨Z1082,(R Z4774 u76 76),Z1082,Z1082⟩,⟨Z1905,Z5484,Z1905,Z1905⟩,⟨Z2741,Z6360,Z2741,Z2741⟩⟩,⟨⟨Z292,Z3879,Z7337,Z292⟩,⟨(R u57 Z1239 57),Z4923,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2057,(R (R Z5646 u63 63) u127 127),Z2057,Z2057⟩,⟨(R u57 Z2947 57),(R Z6560 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,Z4248,Z7599,Z620⟩,⟨(R u126 Z1546 126),Z5218,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2276 107),(R Z5838 u114 114),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3205 126),Z6773,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4524,Z7783,(R u65 Z851 65)⟩,⟨Z1739,(R Z5348 u90 90),Z1739,Z1739⟩,⟨(R u80 Z2500 80),Z6079,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3503,(R Z6892 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7139 u74 74),(R u1 Z38 1)⟩,⟨Z1114,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),Z1114,Z1114⟩,⟨(R Z1948 u46 46),Z5517,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2777 62),(R Z6412 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4019 u76 76),Z7385,(R u71 Z326 71)⟩,⟨Z1352,Z4971,Z1352,Z1352⟩,⟨(R u121 Z2119 121),Z5691,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6656,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,Z4316,(R Z7650 u28 28),Z652⟩,⟨Z1600,Z5248,Z1600,Z1600⟩,⟨Z2330,Z5947,Z2330,Z2330⟩,⟨Z3323,Z6813,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z4587 u63 63) u127 127),Z7846,(R u20 Z921 20)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5376 u90 90) u114 114),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2582,(R (R Z6132 u28 28) u74 74),Z2582,Z2582⟩,⟨Z3563,Z6957,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,Z7179,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4838 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,(R (R Z5550 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u56 Z2829 56),Z6470,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4079,Z7513,(R u65 Z427 65)⟩,⟨Z1390,Z5017,Z1390,Z1390⟩,⟨(R Z2188 u74 74),(R Z5732 u114 114),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6712,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4376,(R Z7695 u28 28),(R u7 Z719 7)⟩,⟨Z1639,Z5288,Z1639,Z1639⟩,⟨(R u126 Z2391 126),Z5988,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,(R Z6842 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z977 20),Z4667,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u99 Z1845 99),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2656 99),Z6192,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3608,Z7025,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R Z7255 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z4877 u76 76) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2012 71),Z5598,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 Z2891 56),Z6514,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R Z517 u43 43),Z4199,Z7559,(R Z517 u43 43)⟩,⟨Z1476,(R Z5197 u90 90),Z1476,Z1476⟩,⟨Z2255,(R (R Z5773 u63 63) u127 127),Z2255,Z2255⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6740 u74 74),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 Z788 80),Z4431,(R Z7739 u28 28),(R u80 Z788 80)⟩,⟨(R u65 Z1694 65),(R Z5316 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2438 107),(R Z6030 u74 74),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3433,Z6871,Z3433,Z3433⟩⟩,⟨⟨Z1053,(R Z4736 u76 76),Z1053,Z1053⟩,⟨Z1862,Z5447,Z1862,Z1862⟩,⟨(R u20 Z2681 20),(R Z6255 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3653,(R Z7082 u74 74),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R Z7112 u74 74),(R u65 Z22 65)⟩,⟨Z1095,(R Z4779 u76 76),Z1095,Z1095⟩,⟨Z1919,Z5490,Z1919,Z1919⟩,⟨Z2755,Z6370,Z2755,Z2755⟩⟩,⟨⟨(R Z296 u72 72),(R Z3976 u76 76),(R Z7354 u28 28),(R Z296 u72 72)⟩,⟨(R u57 Z1254 57),Z4935,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2078 u72 72),Z5653,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u121 Z2951 121),(R Z6568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z628,(R Z4267 u90 90),Z7618,Z628⟩,⟨Z1556,(R Z5229 u114 114),Z1556,Z1556⟩,⟨(R Z2294 u76 76),(R (R Z5849 u63 63) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3209 126),Z6795,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z859,Z4540,Z7803,Z859⟩,⟨Z1751,(R Z5353 u90 90),Z1751,Z1751⟩,⟨(R u57 Z2512 57),Z6094,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3515,(R Z6897 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R Z7158 u74 74),(R u1 Z42 1)⟩,⟨Z1119,(R Z4809 u76 76),Z1119,Z1119⟩,⟨Z1952,Z5530,Z1952,Z1952⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6432,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R Z4027 u76 76) u114 114),Z7489,(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨Z1360,Z4981,Z1360,Z1360⟩,⟨(R u121 Z2126 121),Z5700,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6668,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4332,Z7663,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1604 u127 127),Z5260,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2339,(R Z5960 u74 74),Z2339,Z2339⟩,⟨Z3341,Z6821,Z3341,Z3341⟩⟩,⟨⟨Z956,(R Z4627 u114 114),Z956,Z956⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2613,(R Z6151 u74 74),Z2613,Z2613⟩,⟨Z3569,Z6969,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3809,Z7209,(R u20 Z161 20)⟩,⟨(R u7 Z1146 7),(R Z4845 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,(R (R Z5571 u63 63) u127 127),Z1974,Z1974⟩,⟨(R (R Z2872 u120 120) u127 127),Z6480,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R Z436 u74 74),Z4091,Z7518,(R Z436 u74 74)⟩,⟨Z1427,(R (R Z5035 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u107 Z2222 107),(R Z5738 u114 114),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6723,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4391,Z7707,(R u7 Z725 7)⟩,⟨Z1643,Z5294,Z1643,Z1643⟩,⟨Z2403,Z5996,Z2403,Z2403⟩,⟨Z3390,(R Z6847 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u20 Z986 20),(R Z4680 u114 114),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u99 Z1849 99),(R Z5413 u90 90),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2666,Z6200,Z2666,Z2666⟩,⟨Z3613,(R Z7041 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z247,Z3861,Z7267,Z247⟩,⟨(R u20 Z1194 20),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u71 Z2019 71),Z5609,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6524,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4211,(R Z7578 u28 28),(R u107 Z538 107)⟩,⟨Z1487,(R (R Z5202 u90 90) u114 114),Z1487,Z1487⟩,⟨Z2259,Z5781,Z2259,Z2259⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6746 u74 74),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),Z4472,(R Z7745 u28 28),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5321 u90 90) u114 114),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2459,Z6040,Z2459,Z2459⟩,⟨Z3445,Z6876,Z3445,Z3445⟩⟩,⟨⟨Z1060,(R Z4740 u76 76),Z1060,Z1060⟩,⟨Z1876,Z5456,Z1876,Z1876⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6271,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3671,(R Z7086 u74 74),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3679,(R Z7096 u74 74),(R u1 Z6 1)⟩,⟨Z1072,(R Z4749 u76 76),Z1072,Z1072⟩,⟨Z1894,Z5466,Z1894,Z1894⟩,⟨(R (R Z2716 u84 84) u114 114),Z6288,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z268,Z3868,Z7308,Z268⟩,⟨Z1210,(R (R Z4890 u76 76) u114 114),Z1210,Z1210⟩,⟨(R u56 Z2033 56),Z5628,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2940 57),(R Z6536 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z561,Z4224,(R Z7589 u28 28),Z561⟩,⟨Z1498,Z5208,Z1498,Z1498⟩,⟨(R Z2266 u43 43),(R Z5824 u114 114),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3198 126),Z6753,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4492 u114 114),(R Z7759 u28 28),(R u1 Z817 1)⟩,⟨Z1723,(R Z5336 u90 90),Z1723,Z1723⟩,⟨(R u80 Z2487 80),Z6054,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3452,(R Z6884 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7124 u74 74),(R u65 Z31 65)⟩,⟨Z1103,(R (R Z4788 u76 76) u90 90),Z1103,Z1103⟩,⟨Z1924,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1924,Z1924⟩,⟨Z2766,Z6392,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z304 7),(R Z3995 u76 76),Z7364,(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R (R Z4946 u90 90) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z5666 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6588,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z641,(R Z4284 u90 90),Z7625,Z641⟩,⟨(R Z1579 u63 63),Z5239,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2316 u46 46),(R Z5858 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6802,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z882,Z4564,Z7810,Z882⟩,⟨(R Z1761 u114 114),(R Z5363 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 Z2550 121),(R Z6116 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,Z6911,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R Z7165 u74 74),(R u65 Z65 65)⟩,⟨Z1126,(R Z4822 u76 76),Z1126,Z1126⟩,⟨Z1960,Z5540,Z1960,Z1960⟩,⟨(R u126 Z2806 126),Z6448,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4056,Z7496,(R u7 Z341 7)⟩,⟨Z1373,(R (R Z5001 u63 63) u127 127),Z1373,Z1373⟩,⟨(R Z2159 u46 46),Z5710,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3022 57),Z6686,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4348 u114 114),Z7677,(R u80 Z682 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5266,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2377 126),Z5974,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,Z6831,Z3359,Z3359⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4645 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1833,(R (R Z5397 u90 90) u114 114),Z1833,Z1833⟩,⟨Z2643,(R Z6163 u74 74),Z2643,Z2643⟩,⟨Z3589,Z6990,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3827,Z7232,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R Z4854 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u127 127),(R Z6494 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z459,Z4107,(R Z7527 u28 28),Z459⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5046 u63 63) u114 114) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z5745,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3117,(R Z6731 u74 74),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z742 71),Z4404,Z7721,(R u71 Z742 71)⟩,⟨(R u80 Z1651 80),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6012,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3420,Z6858,Z3420,Z3420⟩⟩,⟨⟨Z1032,Z4704,Z1032,Z1032⟩,⟨(R u99 Z1854 99),Z5423,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 Z2672 56),Z6232,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3619,(R Z7049 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R Z7102 u74 74),(R u1 Z13 1)⟩,⟨Z1076,(R Z4771 u76 76),Z1076,Z1076⟩,⟨Z1900,Z5471,Z1900,Z1900⟩,⟨Z2732,Z6356,Z2732,Z2732⟩⟩,⟨⟨Z272,Z3876,(R Z7322 u28 28),Z272⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z4900 u63 63) u76 76) u127 127),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2047 56),(R Z5641 u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2944 57),(R Z6552 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z606,Z4239,(R Z7594 u28 28),Z606⟩,⟨(R u126 Z1536 126),Z5214,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2271 107),Z5833,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3202 126),Z6763,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4515,(R Z7768 u28 28),(R u65 Z845 65)⟩,⟨Z1734,(R Z5342 u90 90),Z1734,Z1734⟩,⟨(R u80 Z2495 80),(R Z6064 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3458,(R Z6889 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3752,(R (R Z7131 u28 28) u74 74),Z35⟩,⟨Z1109,(R (R (R Z4793 u76 76) u90 90) u114 114),Z1109,Z1109⟩,⟨Z1937,(R (R Z5508 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2771,Z6406,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z317 7),(R Z4008 u76 76),Z7375,(R u7 Z317 7)⟩,⟨(R Z1312 u28 28),(R Z4960 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5685,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2960 121),Z6608,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z649,(R Z4307 u90 90),Z7641,Z649⟩,⟨Z1584,Z5245,Z1584,Z1584⟩,⟨Z2323,(R (R Z5868 u63 63) u127 127),Z2323,Z2323⟩,⟨Z3320,(R Z6808 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4576,Z7835,(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2576,(R Z6127 u74 74),Z2576,Z2576⟩,⟨Z3531,(R Z6922 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3784,(R Z7169 u74 74),(R Z87 u74 74)⟩,⟨(R u7 Z1132 7),(R Z4830 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1965,Z5546,Z1965,Z1965⟩,⟨Z2825,(R Z6456 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),Z4068,Z7506,(R u1 Z392 1)⟩,⟨Z1386,(R (R Z5011 u63 63) u127 127),Z1386,Z1386⟩,⟨(R Z2185 u74 74),(R (R Z5716 u63 63) u127 127),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u121 Z3048 121),Z6700,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z703 u74 74),(R (R Z4367 u63 63) u127 127),(R Z7692 u28 28),(R Z703 u74 74)⟩,⟨(R u80 Z1635 80),Z5273,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u126 Z2386 126),Z5982,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,Z6837,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z973 20),(R Z4652 u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1837,(R (R Z5403 u90 90) u114 114),Z1837,Z1837⟩,⟨(R u99 Z2649 99),Z6180,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3595,(R Z6999 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3832,Z7244,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z4864 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),Z5590,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2885 56),Z6504,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z493,(R Z4192 u90 90),Z7544,Z493⟩,⟨(R Z1469 u30 30),(R Z5193 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2242,(R (R Z5752 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3121,(R Z6737 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z749 71),Z4416,Z7728,(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R (R Z5309 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,Z6024,Z2431,Z2431⟩,⟨Z3427,Z6862,Z3427,Z3427⟩⟩,⟨⟨Z1049,(R (R Z4731 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1858,Z5432,Z1858,Z1858⟩,⟨(R u56 Z2678 56),Z6247,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3635,(R (R Z7058 u28 28) u74 74),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R Z7106 u74 74),(R u1 Z18 1)⟩,⟨Z1083,(R Z4776 u76 76),Z1083,Z1083⟩,⟨Z1909,(R (R Z5487 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2744,(R Z6362 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z293,Z3881,Z7338,Z293⟩,⟨(R u57 Z1242 57),Z4926,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,Z5648,Z2058,Z2058⟩,⟨(R u57 Z2948 57),(R Z6562 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z621,(R (R Z4251 u63 63) u127 127),Z7606,Z621⟩,⟨(R Z1547 u90 90),(R (R Z5221 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2280,(R Z5839 u114 114),Z2280,Z2280⟩,⟨(R u126 Z3206 126),Z6774,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4528,Z7784,(R u65 Z853 65)⟩,⟨Z1740,(R Z5350 u90 90),Z1740,Z1740⟩,⟨Z2501,Z6080,Z2501,Z2501⟩,⟨Z3505,(R Z6893 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R Z7141 u74 74),(R u1 Z39 1)⟩,⟨Z1115,(R Z4803 u76 76),Z1115,Z1115⟩,⟨(R Z1949 u46 46),Z5519,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2780 62),Z6416,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4020 u76 76),Z7386,(R u71 Z330 71)⟩,⟨Z1353,Z4977,Z1353,Z1353⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5692 u63 63) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2964 121),Z6660,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z657,Z4319,Z7654,Z657⟩,⟨(R Z1601 u127 127),Z5251,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2332,Z5954,Z2332,Z2332⟩,⟨Z3326,Z6814,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4588 u63 63) u127 127),Z7851,(R u20 Z926 20)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5377 u90 90),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨Z2584,(R Z6136 u74 74),Z2584,Z2584⟩,⟨Z3564,Z6960,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3805,Z7182,Z141⟩,⟨(R u7 Z1141 7),(R Z4839 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,Z5562,Z1971,Z1971⟩,⟨(R Z2851 u63 63),Z6472,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4080,Z7514,(R u65 Z428 65)⟩,⟨Z1391,Z5019,Z1391,Z1391⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5733,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3071,(R Z6713 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),Z4380,(R Z7696 u28 28),(R u7 Z720 7)⟩,⟨(R u80 Z1640 80),Z5290,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2393 126),(R Z5990 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,(R Z6843 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z4671 u63 63) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u99 Z1846 99),(R Z5408 u90 90),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u99 Z2658 99),(R Z6194 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3609,(R Z7037 u74 74),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,Z7259,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,(R Z4878 u76 76),Z1177,Z1177⟩,⟨(R u71 Z2013 71),(R Z5602 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 Z2894 56),Z6516,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z518 u43 43),Z4200,Z7563,(R Z518 u43 43)⟩,⟨Z1479,(R Z5198 u90 90),Z1479,Z1479⟩,⟨Z2256,(R Z5774 u114 114),Z2256,Z2256⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6742 u74 74),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4447 u114 114),(R Z7742 u28 28),(R u80 Z794 80)⟩,⟨(R u65 Z1695 65),(R Z5317 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2440 107),(R Z6032 u74 74),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3437,Z6872,Z3437,Z3437⟩⟩,⟨⟨Z1054,(R Z4737 u76 76),Z1054,Z1054⟩,⟨Z1863,Z5450,Z1863,Z1863⟩,⟨(R u20 Z2682 20),(R Z6256 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3663,(R Z7083 u74 74),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z7114 u74 74),(R u65 Z23 65)⟩,⟨(R Z1098 u30 30),(R Z4780 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1920,(R (R Z5493 u63 63) u127 127),Z1920,Z1920⟩,⟨Z2757,Z6380,Z2757,Z2757⟩⟩,⟨⟨(R Z297 u72 72),(R Z3983 u76 76),(R Z7356 u28 28),(R Z297 u72 72)⟩,⟨(R u121 Z1274 121),(R (R Z4936 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5656,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u121 Z2952 121),Z6572,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z629,(R Z4271 u90 90),Z7619,Z629⟩,⟨Z1574,Z5231,Z1574,Z1574⟩,⟨Z2295,(R (R Z5852 u63 63) u127 127),Z2295,Z2295⟩,⟨(R u126 Z3210 126),(R Z6796 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z864,(R (R Z4551 u63 63) u127 127),Z7804,Z864⟩,⟨Z1753,(R Z5356 u90 90),Z1753,Z1753⟩,⟨(R u57 Z2518 57),Z6100,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z6898 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R Z7159 u74 74),(R u1 Z44 1)⟩,⟨Z1121,(R (R (R Z4812 u63 63) u76 76) u127 127),Z1121,Z1121⟩,⟨Z1953,(R (R Z5531 u63 63) u127 127),Z1953,Z1953⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6436,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4035 u76 76),Z7490,(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),Z4989,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),(R (R Z5701 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6672,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4339,Z7673,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),Z5261,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2342,Z5962,Z2342,Z2342⟩,⟨Z3351,Z6823,Z3351,Z3351⟩⟩,⟨⟨Z958,(R Z4628 u114 114),Z958,Z958⟩,⟨Z1818,(R Z5392 u90 90),Z1818,Z1818⟩,⟨Z2620,(R Z6152 u74 74),Z2620,Z2620⟩,⟨Z3570,(R Z6972 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z163,Z3818,(R Z7217 u28 28),Z163⟩,⟨(R u7 Z1148 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,(R Z5573 u114 114),Z1975,Z1975⟩,⟨(R (R Z2873 u120 120) u127 127),Z6484,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z452,Z4092,Z7519,Z452⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5036 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z5739 u114 114),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6725,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4392,Z7708,(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1644 80),Z5296,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2422 u43 43) u63 63),Z6000,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3412,Z6848,Z3412,Z3412⟩⟩,⟨⟨(R u20 Z989 20),(R Z4687 u114 114),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u99 Z1850 99),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2667 56),Z6212,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3614,(R Z7042 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z259,Z3862,Z7278,Z259⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z4883 u76 76) u114 114),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5611 u114 114),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6526,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4212,Z7582,(R (R Z540 u67 67) u76 76)⟩,⟨Z1490,(R Z5203 u90 90),Z1490,Z1490⟩,⟨Z2260,(R (R Z5782 u63 63) u127 127),Z2260,Z2260⟩,⟨(R u62 Z3181 62),(R Z6747 u74 74),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z4475,(R Z7746 u28 28),(R u80 (R Z808 u72 72) 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6046,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3446,Z6878,Z3446,Z3446⟩⟩,⟨⟨Z1062,(R Z4743 u76 76),Z1062,Z1062⟩,⟨Z1879,(R Z5458 u114 114),Z1879,Z1879⟩,⟨(R u20 Z2686 20),Z6272,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3672,(R Z7089 u74 74),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R (R Z7097 u28 28) u74 74),(R u1 Z7 1)⟩,⟨Z1073,(R (R (R Z4750 u63 63) u76 76) u127 127),Z1073,Z1073⟩,⟨Z1895,(R Z5467 u114 114),Z1895,Z1895⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6292,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z269,Z3873,Z7309,Z269⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z4892 u76 76) u114 114),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2041,Z5630,Z2041,Z2041⟩,⟨(R u57 Z2941 57),(R Z6538 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4227,(R Z7591 u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1499,Z5209,Z1499,Z1499⟩,⟨Z2268,(R Z5826 u114 114),Z2268,Z2268⟩,⟨(R u126 Z3199 126),Z6755,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4496,(R Z7761 u28 28),(R u1 Z823 1)⟩,⟨Z1724,(R Z5338 u90 90),Z1724,Z1724⟩,⟨Z2488,Z6056,Z2488,Z2488⟩,⟨Z3454,(R Z6885 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7126 u74 74),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z4789 u76 76) u90 90),Z1105,Z1105⟩,⟨Z1925,Z5499,Z1925,Z1925⟩,⟨Z2767,Z6394,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z305 7),(R Z3996 u76 76),Z7366,(R u7 Z305 7)⟩,⟨(R Z1282 u90 90),(R Z4948 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2089 57),Z5670,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z6592,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z644,(R Z4288 u90 90),Z7628,Z644⟩,⟨Z1580,Z5240,Z1580,Z1580⟩,⟨(R Z2318 u46 46),(R (R (R Z5859 u63 63) u114 114) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3317,Z6804,Z3317,Z3317⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4567 u114 114),Z7811,(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1762 u114 114),(R (R Z5367 u90 90) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u121 Z2551 121),(R Z6120 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3525,Z6912,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R Z7166 u74 74),(R u65 Z67 65)⟩,⟨Z1127,(R (R (R Z4825 u63 63) u76 76) u127 127),Z1127,Z1127⟩,⟨Z1961,(R (R Z5541 u63 63) u127 127),Z1961,Z1961⟩,⟨(R u126 Z2807 126),Z6450,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4059 u90 90),Z7497,(R u7 Z344 7)⟩,⟨Z1375,(R Z5006 u114 114),Z1375,Z1375⟩,⟨(R Z2161 u46 46),(R Z5711 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3033 57),Z6688,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z686,Z4352,(R Z7688 u28 28),Z686⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5267 u63 63) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z5976,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,Z6833,Z3372,Z3372⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z4647 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1834,(R Z5399 u90 90),Z1834,Z1834⟩,⟨(R u99 Z2645 99),(R Z6164 u74 74),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3591,(R Z6993 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z3828,Z7234,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R (R Z5583 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2881 56),(R Z6495 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z461,Z4108,(R Z7529 u28 28),Z461⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5050 u63 63) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R (R Z5746 u63 63) u127 127),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3118,(R Z6732 u74 74),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z745 71),Z4407,Z7722,(R u71 Z745 71)⟩,⟨(R u80 Z1652 80),Z5305,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6016,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3422,Z6859,Z3422,Z3422⟩⟩,⟨⟨Z1044,Z4715,Z1044,Z1044⟩,⟨Z1855,(R Z5425 u114 114),Z1855,Z1855⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6240,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3620,(R Z7052 u74 74),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R Z7103 u74 74),(R u1 Z15 1)⟩,⟨Z1077,(R Z4772 u76 76),Z1077,Z1077⟩,⟨Z1902,(R (R Z5472 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2735,Z6358,Z2735,Z2735⟩⟩,⟨⟨Z290,Z3877,Z7326,Z290⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2048,(R (R (R Z5642 u63 63) u114 114) u127 127),Z2048,Z2048⟩,⟨(R u57 Z2945 57),(R Z6554 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4240,(R Z7595 u28 28),Z609⟩,⟨(R u126 Z1541 126),Z5215,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2273 107),(R (R Z5834 u63 63) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3203 126),(R Z6769 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4516,Z7770,(R u65 Z847 65)⟩,⟨Z1735,(R Z5344 u90 90),Z1735,Z1735⟩,⟨(R u80 Z2498 80),Z6068,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3500,(R Z6890 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,(R (R Z7132 u28 28) u74 74),(R u1 Z36 1)⟩,⟨Z1112,(R (R Z4795 u76 76) u90 90),Z1112,Z1112⟩,⟨(R Z1945 u46 46),Z5509,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2772,Z6408,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z324 71),(R Z4011 u76 76),Z7383,(R u71 Z324 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4965 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2115 121),(R (R Z5686 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6611,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z650,(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7646 u28 28),Z650⟩,⟨Z1590,(R (R Z5246 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2325,(R (R Z5871 u63 63) u127 127),Z2325,Z2325⟩,⟨Z3321,Z6810,Z3321,Z3321⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4583,Z7844,(R (R Z915 u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5374 u90 90),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2579,(R Z6128 u74 74),Z2579,Z2579⟩,⟨Z3533,Z6926,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,Z7176,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4834 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1966,Z5547,Z1966,Z1966⟩,⟨(R u56 Z2826 56),Z6460,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4075,Z7510,(R u1 Z398 1)⟩,⟨Z1388,Z5014,Z1388,Z1388⟩,⟨(R Z2186 u74 74),Z5727,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6708,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z705,Z4371,(R Z7693 u28 28),Z705⟩,⟨Z1637,Z5275,Z1637,Z1637⟩,⟨(R u126 Z2388 126),Z5984,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,Z6838,Z3380,Z3380⟩⟩,⟨⟨(R u20 Z974 20),Z4659,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1838,(R (R Z5404 u90 90) u114 114),Z1838,Z1838⟩,⟨(R u99 Z2651 99),Z6184,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3596,Z7003,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R Z7251 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z4866 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),Z5596,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2888 56),Z6510,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z514,Z4196,Z7552,Z514⟩,⟨(R Z1470 u30 30),(R Z5194 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2253,(R (R Z5767 u63 63) u127 127),Z2253,Z2253⟩,⟨Z3124,(R (R Z6738 u28 28) u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4419 u63 63) u127 127),Z7729,(R u71 Z751 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5312 u63 63) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u107 Z2432 107),Z6026,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3428,Z6869,Z3428,Z3428⟩⟩,⟨⟨Z1050,(R (R Z4732 u63 63) u127 127),Z1050,Z1050⟩,⟨Z1859,(R (R Z5442 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6248,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3637,(R Z7062 u74 74),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R Z7107 u74 74),(R u65 Z20 65)⟩,⟨Z1086,(R Z4777 u76 76),Z1086,Z1086⟩,⟨Z1911,(R Z5488 u114 114),Z1911,Z1911⟩,⟨Z2746,(R Z6364 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R Z294 u72 72),Z3914,Z7347,(R Z294 u72 72)⟩,⟨(R u57 Z1248 57),Z4927,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,(R (R Z5649 u63 63) u127 127),Z2061,Z2061⟩,⟨(R u121 Z2949 121),(R Z6563 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z624,(R Z4256 u90 90),Z7607,Z624⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨Z2282,(R Z5841 u114 114),Z2282,Z2282⟩,⟨(R u126 Z3207 126),Z6777,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4532 u114 114),Z7785,(R u65 Z854 65)⟩,⟨Z1743,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1743,Z1743⟩,⟨Z2507,Z6084,Z2507,Z2507⟩,⟨Z3509,(R Z6895 u74 74),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R Z7146 u74 74),(R u1 Z40 1)⟩,⟨Z1116,(R (R Z4807 u76 76) u114 114),Z1116,Z1116⟩,⟨(R Z1950 u46 46),(R (R Z5520 u63 63) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2781 62),Z6426,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4023 u76 76),Z7390,(R u71 Z331 71)⟩,⟨Z1358,(R (R Z4978 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5696 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6664,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4328,Z7661,(R (R Z674 u16 16) u46 46)⟩,⟨(R Z1602 u127 127),Z5254,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2334,Z5956,Z2334,Z2334⟩,⟨Z3335,Z6816,Z3335,Z3335⟩⟩,⟨⟨Z943,Z4623,Z943,Z943⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5378 u90 90),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2585,(R Z6146 u74 74),Z2585,Z2585⟩,⟨Z3566,(R Z6961 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3806,Z7185,(R u20 Z158 20)⟩,⟨(R u7 Z1143 7),(R Z4842 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,Z5564,Z1972,Z1972⟩,⟨Z2863,Z6476,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z430 65),Z4083,Z7516,(R u65 Z430 65)⟩,⟨Z1392,(R (R Z5020 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u107 Z2219 107),Z5736,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3092 u64 64),Z6718,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4383,Z7699,(R u7 Z722 7)⟩,⟨Z1641,(R (R Z5291 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u126 Z2394 126),(R Z5992 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,(R Z6844 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u20 Z982 20),(R Z4676 u114 114),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u99 Z1847 99),(R Z5410 u90 90),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u99 Z2659 99),(R Z6195 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3610,(R Z7039 u74 74),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,Z7262,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z4879 u76 76),Z1182,Z1182⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5606,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u56 Z2897 56),Z6518,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z519 u43 43),Z4203,(R Z7568 u28 28),(R Z519 u43 43)⟩,⟨Z1484,(R Z5200 u90 90),Z1484,Z1484⟩,⟨Z2257,(R Z5777 u114 114),Z2257,Z2257⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6743 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z800 80),Z4455,(R Z7743 u28 28),(R u80 Z800 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5319 u90 90),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2451 u127 127),Z6036,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3441,Z6874,Z3441,Z3441⟩⟩,⟨⟨Z1056,(R Z4738 u76 76),Z1056,Z1056⟩,⟨Z1864,(R (R Z5453 u63 63) u127 127),Z1864,Z1864⟩,⟨(R u56 Z2683 56),Z6260,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3668,(R Z7084 u74 74),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R (R Z7118 u28 28) u74 74),(R u65 Z28 65)⟩,⟨(R Z1100 u30 30),(R Z4782 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1921,(R Z5494 u114 114),Z1921,Z1921⟩,⟨Z2758,Z6382,Z2758,Z2758⟩⟩,⟨⟨Z298,(R Z3984 u76 76),(R Z7357 u28 28),Z298⟩,⟨(R u121 Z1276 121),(R Z4940 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5657 u114 114),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u121 Z2953 121),Z6578,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z631,(R Z4275 u90 90),Z7620,Z631⟩,⟨(R Z1575 u63 63),Z5233,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2308,(R Z5853 u114 114),Z2308,Z2308⟩,⟨(R u126 Z3302 126),Z6797,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u20 Z875 20),Z4559,Z7806,(R u20 Z875 20)⟩,⟨Z1756,(R Z5359 u90 90),Z1756,Z1756⟩,⟨(R u121 Z2544 121),(R Z6104 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,(R Z6899 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7160 u74 74),(R u1 Z45 1)⟩,⟨Z1123,(R Z4813 u76 76),Z1123,Z1123⟩,⟨Z1954,Z5534,Z1954,Z1954⟩,⟨(R u62 Z2789 62),Z6440,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4036 u76 76),(R Z7491 u28 28),(R u7 Z337 7)⟩,⟨Z1369,(R (R Z4990 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2136,Z5703,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6676,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4340,Z7674,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1606,(R Z5262 u114 114),Z1606,Z1606⟩,⟨Z2344,Z5964,Z2344,Z2344⟩,⟨Z3352,Z6825,Z3352,Z3352⟩⟩,⟨⟨Z961,Z4635,Z961,Z961⟩,⟨Z1829,(R Z5393 u90 90),Z1829,Z1829⟩,⟨Z2635,(R Z6154 u74 74),Z2635,Z2635⟩,⟨Z3572,Z6976,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z3823,Z7221,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z4849 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,(R Z5575 u114 114),Z1976,Z1976⟩,⟨(R Z2874 u120 120),Z6486,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z453,Z4095,Z7520,Z453⟩,⟨(R (R Z1442 u84 84) u90 90),Z5038,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z5741 u114 114),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3114,Z6726,Z3114,Z3114⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4396,Z7718,(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1646 80),(R (R Z5297 u63 63) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2423 u43 43),Z6006,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3413,Z6850,Z3413,Z3413⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z4688 u114 114),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u99 Z1851 99),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2668,Z6216,Z2668,Z2668⟩,⟨Z3615,(R Z7044 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z261,Z3863,Z7279,Z261⟩,⟨(R u56 Z1197 56),(R Z4884 u76 76),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5613,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6528,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z548,Z4215,Z7584,Z548⟩,⟨Z1495,(R Z5204 u90 90),Z1495,Z1495⟩,⟨Z2261,(R (R Z5785 u63 63) u127 127),Z2261,Z2261⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6750,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z4476,(R Z7754 u28 28),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨(R u65 Z1704 65),(R Z5330 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6047,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3447,Z6879,Z3447,Z3447⟩⟩,⟨⟨Z1064,(R Z4744 u76 76),Z1064,Z1064⟩,⟨Z1885,Z5459,Z1885,Z1885⟩,⟨Z2700,Z6276,Z2700,Z2700⟩,⟨Z3674,(R Z7090 u74 74),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R Z7099 u74 74),(R u1 Z9 1)⟩,⟨Z1074,(R (R Z4768 u76 76) u90 90),Z1074,Z1074⟩,⟨Z1897,Z5468,Z1897,Z1897⟩,⟨Z2719,Z6352,Z2719,Z2719⟩⟩,⟨⟨Z270,Z3874,(R Z7310 u28 28),Z270⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2042 56),(R (R Z5631 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2942 57),(R Z6548 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4228,(R Z7592 u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u126 Z1530 126),Z5211,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2269 107),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3200 126),Z6756,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4499,(R Z7764 u28 28),(R u65 Z840 65)⟩,⟨Z1726,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1726,Z1726⟩,⟨(R u80 Z2489 80),Z6058,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3455,(R Z6887 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R (R Z7128 u28 28) u74 74),(R u65 Z33 65)⟩,⟨Z1107,(R (R Z4791 u76 76) u90 90),Z1107,Z1107⟩,⟨Z1928,(R (R Z5502 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2769,Z6400,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z306 7),(R Z3999 u76 76),Z7367,(R u7 Z306 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4950 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),(R (R Z5671 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2958 121),Z6596,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z646,(R (R Z4291 u90 90) u114 114),Z7629,Z646⟩,⟨Z1581,(R Z5241 u114 114),Z1581,Z1581⟩,⟨(R Z2319 u46 46),(R (R (R Z5862 u63 63) u114 114) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3318,Z6805,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4568 u114 114),Z7814,(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1763 u114 114),(R Z5368 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2556 u114 114),(R Z6122 u74 74),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3527,Z6918,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R Z7167 u74 74),(R u65 Z68 65)⟩,⟨Z1128,(R Z4827 u76 76),Z1128,Z1128⟩,⟨Z1962,Z5543,Z1962,Z1962⟩,⟨(R u126 Z2818 126),Z6452,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,(R Z4060 u90 90),Z7499,Z387⟩,⟨Z1379,Z5007,Z1379,Z1379⟩,⟨(R Z2162 u46 46),Z5712,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3046 121),Z6692,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z692 80),Z4356,(R Z7689 u28 28),(R u80 Z692 80)⟩,⟨Z1633,Z5270,Z1633,Z1633⟩,⟨(R u126 Z2382 126),Z5978,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,Z6834,Z3373,Z3373⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z4648 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1835,(R Z5401 u90 90),Z1835,Z1835⟩,⟨Z2646,(R Z6168 u74 74),Z2646,Z2646⟩,⟨Z3593,(R Z6995 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z194,Z3829,(R Z7238 u28 28),Z194⟩,⟨(R u71 Z1167 71),(R (R Z4862 u76 76) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2882 56),(R Z6496 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z462,Z4115,Z7533,Z462⟩,⟨Z1447,(R (R Z5053 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u107 (R u99 Z2235 99) 107),Z5748,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3119,(R Z6734 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z746 71),Z4408,Z7723,(R u71 Z746 71)⟩,⟨Z1654,(R (R Z5306 u63 63) u127 127),Z1654,Z1654⟩,⟨(R u107 Z2428 107),Z6020,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3424,Z6860,Z3424,Z3424⟩⟩,⟨⟨Z1046,Z4716,Z1046,Z1046⟩,⟨Z1856,Z5427,Z1856,Z1856⟩,⟨(R u20 Z2675 20),Z6244,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3632,(R Z7055 u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z7104 u74 74),(R u1 Z16 1)⟩,⟨Z1079,(R Z4773 u76 76),Z1079,Z1079⟩,⟨Z1903,Z5483,Z1903,Z1903⟩,⟨Z2740,Z6359,Z2740,Z2740⟩⟩,⟨⟨Z291,Z3878,(R Z7333 u28 28),Z291⟩,⟨Z1235,(R Z4921 u90 90),Z1235,Z1235⟩,⟨Z2052,Z5645,Z2052,Z2052⟩,⟨(R u57 Z2946 57),(R Z6555 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z615,Z4247,(R Z7596 u28 28),Z615⟩,⟨(R u126 Z1542 126),(R Z5216 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2274 107),(R (R Z5837 u63 63) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3204 126),Z6771,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4523,Z7782,(R u65 Z849 65)⟩,⟨Z1738,(R (R Z5346 u90 90) u114 114),Z1738,Z1738⟩,⟨(R u80 Z2499 80),Z6071,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3501,(R (R Z6891 u28 28) u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R (R Z7135 u28 28) u74 74),(R u1 Z37 1)⟩,⟨Z1113,(R (R Z4797 u76 76) u90 90),Z1113,Z1113⟩,⟨(R Z1946 u46 46),Z5511,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6410 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4012 u76 76),Z7384,(R u71 Z325 71)⟩,⟨Z1341,Z4969,Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R Z5687 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6628,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z651,Z4313,(R Z7648 u28 28),Z651⟩,⟨Z1591,Z5247,Z1591,Z1591⟩,⟨Z2328,Z5930,Z2328,Z2328⟩,⟨Z3322,Z6812,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4585 u63 63) u127 127),Z7845,(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u99 Z1797 99),(R Z5375 u90 90),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2581,(R (R Z6130 u28 28) u74 74),Z2581,Z2581⟩,⟨Z3534,Z6953,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,(R Z7178 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,Z5549,Z1968,Z1968⟩,⟨(R u56 Z2828 56),Z6464,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4076,(R Z7512 u28 28),(R u65 Z424 65)⟩,⟨Z1389,(R Z5015 u114 114),Z1389,Z1389⟩,⟨(R Z2187 u74 74),(R (R Z5731 u63 63) u127 127),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u121 Z3059 121),Z6710,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4375,(R Z7694 u28 28),(R u7 Z716 7)⟩,⟨(R u80 Z1638 80),(R (R Z5276 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 Z2390 126),Z5986,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,(R Z6840 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u20 Z976 20),Z4660,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1844,(R (R Z5406 u90 90) u114 114),Z1844,Z1844⟩,⟨(R u99 Z2655 99),Z6188,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3606,Z7022,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R Z7252 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5597 u63 63) u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u56 Z2890 56),Z6512,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R Z515 u43 43),Z4197,Z7557,(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),(R Z5195 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2254,(R Z5768 u114 114),Z2254,Z2254⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6739 u74 74),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4420 u63 63) u127 127),(R Z7735 u28 28),(R u80 Z787 80)⟩,⟨(R u65 Z1692 65),(R Z5313 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2434 107),Z6028,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3430,Z6870,Z3430,Z3430⟩⟩,⟨⟨Z1051,(R Z4734 u76 76),Z1051,Z1051⟩,⟨Z1860,Z5446,Z1860,Z1860⟩,⟨Z2680,Z6252,Z2680,Z2680⟩,⟨Z3641,(R Z7064 u74 74),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R (R Z7108 u28 28) u74 74),(R u65 Z21 65)⟩,⟨Z1088,(R (R Z4778 u76 76) u114 114),Z1088,Z1088⟩,⟨Z1914,Z5489,Z1914,Z1914⟩,⟨Z2752,Z6368,Z2752,Z2752⟩⟩,⟨⟨(R Z295 u72 72),(R Z3975 u76 76),Z7348,(R Z295 u72 72)⟩,⟨(R u57 Z1253 57),(R Z4931 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2067,(R (R Z5652 u63 63) u127 127),Z2067,Z2067⟩,⟨(R u121 Z2950 121),(R Z6564 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z625,(R Z4260 u90 90),Z7608,Z625⟩,⟨Z1554,Z5227,Z1554,Z1554⟩,⟨Z2285,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2285,Z2285⟩,⟨(R u126 Z3208 126),Z6793,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4539,Z7786,(R u65 Z856 65)⟩,⟨Z1749,(R Z5352 u90 90),Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z6092,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,(R Z6896 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R Z7147 u74 74),(R u1 Z41 1)⟩,⟨Z1118,(R Z4808 u76 76),Z1118,Z1118⟩,⟨Z1951,Z5524,Z1951,Z1951⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6428,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4024 u76 76),Z7391,(R u71 Z332 71)⟩,⟨Z1359,Z4979,Z1359,Z1359⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6666,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4331,Z7662,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1603 u127 127),(R (R Z5257 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2336,(R Z5959 u74 74),Z2336,Z2336⟩,⟨Z3337,Z6818,Z3337,Z3337⟩⟩,⟨⟨Z954,Z4624,Z954,Z954⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5380 u90 90),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2586,(R Z6148 u74 74),Z2586,Z2586⟩,⟨Z3568,Z6965,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z159,Z3808,Z7203,Z159⟩,⟨(R u7 Z1145 7),(R (R Z4843 u76 76) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1973,(R (R Z5565 u63 63) u127 127),Z1973,Z1973⟩,⟨Z2864,Z6478,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z431 65),Z4084,Z7517,(R u65 Z431 65)⟩,⟨Z1393,Z5034,Z1393,Z1393⟩,⟨(R u107 (R u99 Z2220 99) 107),(R (R Z5737 u63 63) u127 127),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6720,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4384,Z7706,(R u7 Z723 7)⟩,⟨(R u80 Z1642 80),(R Z5292 u114 114),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨Z3388,(R Z6846 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u20 Z983 20),(R Z4679 u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u99 Z1848 99),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2661,(R Z6196 u28 28),Z2661,Z2661⟩,⟨Z3611,(R Z7040 u74 74),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,Z7266,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1193 20),(R Z4881 u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2018 71),(R (R Z5607 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6520,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4208,Z7572,(R u107 Z535 107)⟩,⟨Z1485,(R Z5201 u90 90),Z1485,Z1485⟩,⟨Z2258,(R (R (R Z5778 u63 63) u114 114) u127 127),Z2258,Z2258⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6744 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R (R Z4467 u63 63) u127 127),(R Z7744 u28 28),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5320 u90 90),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2454,Z6039,Z2454,Z2454⟩,⟨Z3443,Z6875,Z3443,Z3443⟩⟩,⟨⟨Z1058,(R Z4739 u76 76),Z1058,Z1058⟩,⟨Z1871,Z5454,Z1871,Z1871⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6264,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3670,(R (R Z7085 u28 28) u74 74),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7122 u74 74),(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1922,(R Z5495 u114 114),Z1922,Z1922⟩,⟨Z2761,Z6384,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3988 u76 76) u90 90),(R Z7358 u28 28),(R u7 Z302 7)⟩,⟨(R u121 Z1277 121),(R Z4942 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5661,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u121 Z2954 121),Z6580,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z632,(R Z4276 u90 90),Z7621,Z632⟩,⟨(R Z1577 u63 63),(R (R Z5234 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2310,(R Z5855 u114 114),Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z6800,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u20 Z877 20),Z4560,Z7808,(R u20 Z877 20)⟩,⟨(R Z1759 u114 114),(R Z5361 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u121 Z2547 121),(R Z6108 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,(R Z6900 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R Z7162 u74 74),(R u65 Z62 65)⟩,⟨Z1124,(R Z4816 u76 76),Z1124,Z1124⟩,⟨Z1957,(R Z5536 u114 114),Z1957,Z1957⟩,⟨(R u62 Z2790 62),Z6442,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4045 u63 63) u76 76) u127 127),Z7492,(R u7 Z338 7)⟩,⟨Z1370,Z4992,Z1370,Z1370⟩,⟨Z2151,(R (R Z5704 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6680,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4343,Z7675,(R u80 Z680 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5263,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2345,Z5966,Z2345,Z2345⟩,⟨Z3353,(R Z6829 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4636,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1830,(R Z5395 u90 90),Z1830,Z1830⟩,⟨(R Z2637 u35 35),(R Z6155 u74 74),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3574,Z6980,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3824,Z7223,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u71 Z1158 71),(R Z4852 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1977,Z1977⟩,⟨(R (R Z2875 u120 120) u127 127),Z6488,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z454,Z4096,(R Z7525 u28 28),Z454⟩,⟨(R (R Z1443 u76 76) u90 90),Z5040,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3115,Z6727,Z3115,Z3115⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4399 u114 114),Z7719,(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1649 80),(R Z5299 u114 114),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2424 u43 43) u63 63),Z6008,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3415,Z6855,Z3415,Z3415⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R (R Z4691 u63 63) u114 114) u127 127),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u99 Z1852 99),Z5418,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u20 Z2670 20),Z6220,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3616,(R Z7047 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z264,Z3864,Z7280,Z264⟩,⟨(R u20 Z1199 20),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2023 71),Z5615,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2938 57),Z6530,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z550,Z4216,Z7586,Z550⟩,⟨Z1496,(R Z5206 u90 90),Z1496,Z1496⟩,⟨Z2262,(R (R Z5788 u63 63) u127 127),Z2262,Z2262⟩,⟨(R u126 Z3195 126),Z6751,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z4483,(R Z7755 u28 28),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1712,(R Z5332 u90 90),Z1712,Z1712⟩,⟨Z2482,Z6048,Z2482,Z2482⟩,⟨Z3449,Z6880,Z3449,Z3449⟩⟩,⟨⟨Z1067,(R (R Z4745 u76 76) u114 114),Z1067,Z1067⟩,⟨Z1888,Z5460,Z1888,Z1888⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6280,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3675,(R Z7091 u74 74),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37108 ok37108)
