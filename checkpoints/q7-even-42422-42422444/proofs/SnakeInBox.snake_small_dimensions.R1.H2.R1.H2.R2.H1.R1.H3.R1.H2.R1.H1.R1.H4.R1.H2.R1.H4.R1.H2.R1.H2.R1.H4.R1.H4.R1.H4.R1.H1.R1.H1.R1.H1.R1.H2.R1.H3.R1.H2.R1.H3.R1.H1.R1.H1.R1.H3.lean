import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255656) (lf 57349) (lf 57349)) (node (lf 12819243183) (lf 123152416636980) (lf 12819243183) (lf 12819243183)) (node (lf 51133398212635) (lf 8191020978444014092300) (lf 51133398212635) (lf 51133398212635)) (lf 3252619)) (node (node (lf 918828891447050372) (lf 116561118134336) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638576050203) (lf 1144050653250650170) (lf 34638576050203) (lf 34638576050203)) (lf 6913024067) (lf 3408183)) (node (node (lf 12416458905) (lf 1144008871808172072) (lf 12416458905) (lf 12416458905)) (node (lf 46734143692867) (lf 1130484879725854732) (lf 46734143692867) (lf 46734143692867)) (lf 1941677) (lf 3342701)) (node (node (lf 55528894275619) (lf 9150503889449974857772) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731143) (lf 1103512761596231716) (lf 7449731143) (lf 7449731143)) (lf 16712130743) (lf 125351036780555))) (node (node (node (lf 1597603) (lf 105564659515436) (lf 1597603) (lf 1597603)) (node (lf 106114751783085) (lf 1116992771199549494) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510321755) (lf 6493992585651732906004) (lf 6510321755) (lf 6510321755)) (lf 3260687)) (node (node (lf 2214731789) (lf 17046683720) (lf 2214731789) (lf 2214731789)) (node (lf 106115691372703) (lf 1117004865827602504) (lf 106115691372703) (lf 106115691372703)) (lf 13134604257418382180388) (lf 3506497)) (node (node (lf 6375612447) (lf 954868679756480552) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276495052932) (lf 101165002874900) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1144045712428351662) (lf 3219847)) (node (node (lf 10846928731713944436742) (lf 1116987273641803820) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12396644407632502259728) (lf 1130514568553513002) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1007723) (lf 136348770959418))) (node (node (node (lf 11074183301) (lf 14227767348) (lf 11074183301) (lf 11074183301)) (node (lf 100067571941522) (lf 1008906379203444790) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825498701915) (lf 828750302701420570) (lf 69825498701915) (lf 69825498701915)) (lf 3244315)) (node (node (lf 5570256915) (lf 123159932829786) (lf 5570256915) (lf 5570256915)) (node (lf 175926222913568) (lf 9150593979034708475980) (lf 175926222913568) (lf 175926222913568)) (lf 15503777959) (lf 3277139)) (node (node (lf 35736342700049) (lf 1117018059967332392) (lf 35736342700049) (lf 35736342700049)) (node (lf 113813212455107) (lf 1130494776270176282) (lf 113813212455107) (lf 113813212455107)) (lf 111830139851395718072385586) (lf 83569997447175)) (node (node (lf 10994736873683535806474) (lf 139646432919604) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1744981) (lf 16443179088) (lf 1744981) (lf 1744981)) (lf 2007277) (lf 100065759117336))) (node (node (node (lf 1155211) (lf 126456051843126) (lf 1155211) (lf 1155211)) (node (lf 855785096552530086) (lf 1026932871938015290) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9371954918371161129118) (lf 828759099599880230) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326251)) (node (node (lf 954846693886673028) (lf 136354877866086) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9445602263833815416992) (lf 9371972930014716657754) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 61030076801067) (lf 3539297)) (node (node (lf 2885984291) (lf 7822239236948668891180) (lf 2885984291) (lf 2885984291)) (node (lf 121509793800333) (lf 1130500274231050272) (lf 121509793800333) (lf 121509793800333)) (lf 991349) (lf 14228217940)) (node (node (lf 11068532857727317475340) (lf 981896874993221684) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 2023623) (lf 138003608223824) (lf 2023623) (lf 2023623)) (lf 9445881521099734106334) (lf 8412490000317058220056)))) (node (node (node (node (lf 286739) (lf 13690830888) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 1144039658134208564) (lf 16040452267) (lf 16040452267)) (node (lf 50033349713947) (lf 7453223273088327909388) (lf 50033349713947) (lf 50033349713947)) (lf 3326211)) (node (node (lf 1187979) (lf 126456722931776) (lf 1187979) (lf 1187979)) (node (lf 11585104749883086422042) (lf 8265123235300205346880) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15369789603) (lf 3522871)) (node (node (lf 50031738707987) (lf 123151745187880) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 1130493675819008012) (lf 55531042054213) (lf 55531042054213)) (lf 1957999) (lf 3482023)) (node (node (lf 55528894308389) (lf 9150539918246993887276) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972619) (lf 138001058676774) (lf 14966972619) (lf 14966972619)) (lf 2023655) (lf 100064886702132))) (node (node (node (lf 2483134469) (lf 119858310889516) (lf 2483134469) (lf 2483134469)) (node (lf 12953460909) (lf 8412580088802280210486) (lf 12953460909) (lf 12953460909)) (node (lf 6510321741) (lf 855785094202769428) (lf 6510321741) (lf 6510321741)) (lf 3195157)) (node (node (lf 5436088337) (lf 125358016593996) (lf 5436088337) (lf 5436088337)) (node (lf 140200551833775) (lf 1035951066443415624) (lf 140200551833775) (lf 140200551833775)) (lf 15369543845) (lf 3227975)) (node (node (lf 4228112407) (lf 112157300195368) (lf 4228112407) (lf 4228112407)) (node (lf 12027628456416746422278) (lf 137999446966294) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2105521) (lf 3441021)) (node (node (lf 100067236438178) (lf 1026920777309929524) (lf 100067236438178) (lf 100067236438178)) (node (lf 6107586627) (lf 134702523875376) (lf 6107586627) (lf 6107586627)) (lf 2056411) (lf 1026932871938015243))) (node (node (node (lf 319495) (lf 15435874356) (lf 319495) (lf 319495)) (node (lf 11363716796102272647188) (lf 9371972910223507357750) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321435) (lf 909828290536620064) (lf 15101321435) (lf 15101321435)) (lf 3227943)) (node (node (lf 14161240211) (lf 136354072559706) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389105) (lf 1117004865827848268) (lf 106115691389105) (lf 106115691389105)) (lf 135805189808295) (lf 3490133)) (node (node (lf 106113677910169) (lf 819749693805723692) (lf 106113677910169) (lf 106113677910169)) (node (lf 927853687049044106) (lf 1130507970409906202) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007251) (lf 11543085067)) (node (node (lf 783720904639398026) (lf 981890277923356724) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308438262509879316) (lf 1130511271360757822) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1941693) (lf 116558433779736))) (node (node (node (lf 1155085) (lf 12885426234) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311014) (lf 1144030862041055290) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332555735073) (lf 101166210482214) (lf 53332555735073) (lf 53332555735073)) (lf 3457325)) (node (node (lf 84022336846697872777953286) (lf 139654620758136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 1144034160576118874) (lf 5033746499) (lf 5033746499)) (lf 109412288167125515646877738) (lf 3457381)) (node (node (lf 11208532131) (lf 864785690750566444) (lf 11208532131) (lf 11208532131)) (node (lf 1062970472097464460) (lf 1130514567882424352) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2040053) (lf 15033171979)) (node (node (lf 95119232770189) (lf 1117004865827602484) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745049) (lf 5682263784414951669772) (lf 1745049) (lf 1745049)) (lf 2105599) (lf 7084369463003828371480)))) (node (node (node (node (lf 1204357) (lf 15301640232) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 139646433312820) (lf 1450033) (lf 1450033)) (node (lf 104576584816600607743361050) (lf 828759097855049740) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3383707)) (node (node (lf 1302667) (lf 13690830920) (lf 1302667) (lf 1302667)) (node (lf 35738356244535) (lf 9371954901322555981888) (lf 35738356244535) (lf 35738356244535)) (lf 1876069) (lf 3473723)) (node (node (lf 86871821664394) (lf 1026920777309929512) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377182403) (lf 134702523580428) (lf 125908377182403) (lf 125908377182403)) (lf 69826438291535) (lf 3375481)) (node (node (lf 125905692565637) (lf 981879283881033772) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040845519) (lf 137999850012710) (lf 16040845519) (lf 16040845519)) (lf 206716307161204) (lf 139646432870411))) (node (node (node (lf 4630814725) (lf 11543593004) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 8412634131997808754742) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 7453367392674450538516) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 11879456909) (lf 139651667968076) (lf 11879456909) (lf 11879456909)) (node (lf 1144019871287656606) (lf 8265096220299510841420) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 13208400242012121219142) (lf 3342667)) (node (node (lf 12819112095) (lf 1117009263874179112) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 138001460477974) (lf 44535120453701) (lf 44535120453701)) (lf 974931) (lf 3359103)) (node (node (lf 26940786663461) (lf 4832313396) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698586323) (lf 138000521101360) (lf 14698586323) (lf 14698586323)) (lf 2105595) (lf 1117015862219309152))) (node (node (node (lf 1179780) (lf 12214288438) (lf 1179780) (lf 1179780)) (node (lf 65425170161687) (lf 9372062982216054931510) (lf 65425170161687) (lf 65425170161687)) (node (lf 140202833862863) (lf 828755800930730020) (lf 140202833862863) (lf 140202833862863)) (lf 3408169)) (node (node (lf 46732801155093) (lf 15033253984) (lf 46732801155093) (lf 46732801155093)) (node (lf 141300197744801) (lf 8412724220483030745172) (lf 141300197744801) (lf 141300197744801)) (lf 2040039) (lf 3342685)) (node (node (lf 123708011454609) (lf 918828887084269612) (lf 123708011454609) (lf 123708011454609)) (node (lf 1679437) (lf 137999044706330) (lf 1679437) (lf 1679437)) (lf 2023603) (lf 12214255627)) (node (node (lf 1417261) (lf 105560230330420) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 1130525565012131902) (lf 14295916741) (lf 14295916741)) (lf 69826975227967) (lf 126454038577176))) (node (node (node (lf 81000834017446539126980612) (lf 14630469690) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105565532897432) (lf 1026943867054456890) (lf 105565532897432) (lf 105565532897432)) (node (lf 1585320401323032608) (lf 909834889216999492) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3309873)) (node (node (lf 1253401) (lf 864785690750451752) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 1117015860944126048) (lf 15235326147) (lf 15235326147)) (lf 7315742797) (lf 3408231)) (node (node (lf 11476983971) (lf 1026915279751823404) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 1103473179177041956) (lf 5436465227) (lf 5436465227)) (lf 8523817079) (lf 15436177510)) (node (node (lf 6936768500368374268044) (lf 1035944469373550644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101239449) (lf 6272559594774731063308) (lf 15101239449) (lf 15101239449)) (lf 17249018049) (lf 83569997725720)))) (node (node (node (node (lf 1335435) (lf 17046683688) (lf 1335435) (lf 1335435)) (node (lf 11215908654132547092496) (lf 1008906378532044854) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9224371956933029609626) (lf 101164465651724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221)) (node (node (lf 1695903) (lf 15301640264) (lf 1695903) (lf 1695903)) (node (lf 69823216705591) (lf 9372062987713613070400) (lf 69823216705591) (lf 69823216705591)) (lf 13134604257418382426180) (lf 3350935)) (node (node (lf 1302559) (lf 125351036928040) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1130534357749841932) (lf 125908377182341) (lf 125908377182341)) (lf 17114718439) (lf 3473785)) (node (node (lf 1026915284114751620) (lf 1026915280154820652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750363153) (lf 138001058709546) (lf 53331750363153) (lf 53331750363153)) (lf 2040055) (lf 100062672109579))) (node (node (node (lf 1613957) (lf 475188) (lf 1613957) (lf 1613957)) (node (lf 3959873587) (lf 8486457137089800208438) (lf 3959873587) (lf 3959873587)) (node (lf 14832804045) (lf 101166075904022) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 981896876067078220) (lf 1581121) (lf 1581121)) (lf 15504007335) (lf 3178833)) (node (node (lf 14966841503) (lf 1144034160575987752) (lf 14966841503) (lf 14966841503)) (node (lf 50033081278531) (lf 138003608223766) (lf 50033081278531) (lf 50033081278531)) (lf 1007667) (lf 3506559)) (node (node (lf 162730942472228) (lf 125351036928052) (lf 162730942472228) (lf 162730942472228)) (node (lf 1728707) (lf 138001461477438) (lf 1728707) (lf 1728707)) (lf 2105589) (lf 1144050654123114616))) (node (node (node (lf 106507) (lf 116560447045686) (lf 106507) (lf 106507)) (node (lf 105015777091763) (lf 105560230330426) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070879) (lf 891813892295540772) (lf 14967070879) (lf 14967070879)) (lf 3195179)) (node (node (lf 10182981059645284720658) (lf 15301689444) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 9445602264933595545776) (lf 8486511200076538052698) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 61030211084331) (lf 3408225)) (node (node (lf 8265006124671624741008) (lf 94565113954348) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535388872717) (lf 1103472079396962336) (lf 44535388872717) (lf 44535388872717)) (lf 1859795) (lf 12886040640)) (node (node (lf 59926403964965) (lf 119852807815220) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002017000365523092) (lf 1130534361642156102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902398014) (lf 774702701744554008))) (node (node (node (lf 112711552835717) (lf 868410) (lf 112711552835717) (lf 112711552835717)) (node (lf 1116998273120780440) (lf 1144039658134208570) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 6913040483) (lf 3473717)) (node (node (lf 1253525) (lf 1026915279751708712) (lf 1253525) (lf 1253525)) (node (lf 14161633475) (lf 1144050653250650218) (lf 14161633475) (lf 14161633475)) (lf 7315497005) (lf 3441003)) (node (node (lf 15235113123) (lf 7822338316140471222316) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 1130507971080994852) (lf 5302214727) (lf 5302214727)) (lf 8523800631) (lf 16644137080)) (node (node (lf 8707709974640019669132) (lf 1026940568519524404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (lf 3162371) (lf 9371900836136794882072))))) (node (node (node (node (node (lf 155659) (lf 475176) (lf 155659) (lf 155659)) (node (lf 16040468655) (lf 1144037459110920244) (lf 16040468655) (lf 16040468655)) (node (lf 52232909905995) (lf 8781316788803793485836) (lf 52232909905995) (lf 52232909905995)) (lf 3260675)) (node (node (lf 647185) (lf 119859653066816) (lf 647185) (lf 647185)) (node (lf 11585104751532957909034) (lf 1116998268757803072) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6913024035) (lf 3424567)) (node (node (lf 1515673) (lf 100059182432296) (lf 1515673) (lf 1515673)) (node (lf 55530236715075) (lf 137998104707084) (lf 55530236715075) (lf 55530236715075)) (lf 15906676941) (lf 3211631)) (node (node (lf 29140078370853) (lf 9371864818334892130348) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 1130534359360454692) (lf 7449862223) (lf 7449862223)) (lf 17114783975) (lf 139646432772107))) (node (node (node (lf 873787397950750852) (lf 11543314476) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879702701) (lf 1144014369366425654) (lf 11879702701) (lf 11879702701)) (node (lf 6241869909) (lf 828752501322055700) (lf 6241869909) (lf 6241869909)) (lf 3293455)) (node (node (lf 3288473613) (lf 116561923440716) (lf 3288473613) (lf 3288473613)) (node (lf 140200686117047) (lf 1026937269984591944) (lf 140200686117047) (lf 140200686117047)) (lf 15369789637) (lf 3522881)) (node (node (lf 2080595991) (lf 1026926274868150312) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839556) (lf 1130507970007253012) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1958125) (lf 3375485)) (node (node (lf 10847144904496058220550) (lf 1144008871808679980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728595) (lf 138000118448170) (lf 1728595) (lf 1728595)) (lf 1007707) (lf 1116998270033264704))) (node (node (node (lf 13221666949) (lf 14630469684) (lf 13221666949) (lf 13221666949)) (node (lf 29140480991253) (lf 9150593966940080570422) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701903) (lf 828752502127362080) (lf 69825498701903) (lf 69825498701903)) (lf 3277083)) (node (node (lf 10403094675) (lf 125358956118106) (lf 10403094675) (lf 10403094675)) (node (lf 106115691421881) (lf 1026932872340865100) (lf 106115691421881) (lf 106115691421881)) (lf 131407143526599) (lf 3391829)) (node (node (lf 53330676293657) (lf 1144039658134208552) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410416455883) (lf 1130496975293464602) (lf 120410416455883) (lf 120410416455883)) (lf 2023669) (lf 83569997447179)) (node (node (lf 10994736881380184383498) (lf 105557948629044) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 51132995625029) (lf 134705074077790) (lf 51132995625029) (lf 51132995625029)) (lf 2007261) (lf 10201022488))) (node (node (node (lf 1269899) (lf 12214681654) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 112157300195386) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 882806693175001126) (lf 1843297) (lf 1843297)) (lf 3375405)) (node (node (lf 116558434312338) (lf 139653412798566) (lf 116558434312338) (lf 116558434312338)) (node (lf 1597507) (lf 1035947768177016922) (lf 1597507) (lf 1597507)) (lf 61030076604459) (lf 3375461)) (node (node (lf 6644080675) (lf 8412535047308448284716) (lf 6644080675) (lf 6644080675)) (node (lf 1062970472097464516) (lf 134702523744288) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 958565) (lf 14630469639)) (node (node (lf 97318390292645) (lf 1008918473160097844) (lf 97318390292645) (lf 97318390292645)) (node (lf 135254830104774) (lf 138004682096720) (lf 135254830104774) (lf 135254830104774)) (lf 9445881521099734106302) (lf 1026904284635496472)))) (node (node (node (node (lf 548883) (lf 14227767336) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 126450951569460) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357961290) (lf 828753600296828940) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3449251)) (node (node (lf 1302673) (lf 12885770304) (lf 1302673) (lf 1302673)) (node (lf 12953559213) (lf 9371927879724791709760) (lf 12953559213) (lf 12953559213)) (lf 15504007363) (lf 3359035)) (node (node (lf 10404224882845061103626) (lf 126450682724392) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55531042086981) (lf 1130494775330652172) (lf 55531042086981) (lf 55531042086981)) (lf 69826438324327) (lf 3359091)) (node (node (lf 55528894341157) (lf 9371900847131911159852) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714443) (lf 1130507971215212582) (lf 16040714443) (lf 16040714443)) (lf 16577781943) (lf 125351036878859))) (node (node (node (lf 4630618117) (lf 123156845821996) (lf 4630618117) (lf 4630618117)) (node (lf 11879686289) (lf 864791191127326774) (lf 11879686289) (lf 11879686289)) (node (lf 6241820749) (lf 882806691967041556) (lf 6241820749) (lf 6241820749)) (lf 3227925)) (node (node (lf 5436219409) (lf 126457528238156) (lf 5436219409) (lf 5436219409)) (node (lf 140200551833759) (lf 1117018059967332424) (lf 140200551833759) (lf 140200551833759)) (lf 9003074083391570215076) (lf 3260743)) (node (node (lf 6375596055) (lf 1117004865827602472) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 134701180551190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753462198448) (lf 3473789)) (node (node (lf 126455515504802) (lf 100062672109620) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107586579) (lf 138001058758704) (lf 6107586579) (lf 6107586579)) (lf 1007725) (lf 112157300195339))) (node (node (node (lf 581639) (lf 868404) (lf 581639) (lf 581639)) (node (lf 1387172460461588500) (lf 9371981917422762115126) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 140202833862875) (lf 101165807829024) (lf 140202833862875) (lf 140202833862875)) (lf 3260711)) (node (node (lf 945853788618653843) (lf 139652607492186) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115691389089) (lf 1144026463994724428) (lf 106115691389089) (lf 106115691389089)) (lf 9076870067985174806694) (lf 3539285)) (node (node (lf 123708011454623) (lf 94561892728876) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982156300426) (lf 1130511268944838682) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007219) (lf 425991)) (node (node (lf 95669055742090) (lf 1008911876090232884) (lf 95669055742090) (lf 95669055742090)) (node (lf 12544308434414017740820) (lf 1130512370872401982) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1810621) (lf 119856968712216))) (node (node (node (lf 24740152582149) (lf 589882) (lf 24740152582149) (lf 24740152582149)) (node (lf 1107989974220161190) (lf 1008926169741606970) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348688) (lf 999900283486847014) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522861)) (node (node (lf 10256524826167014998022) (lf 94561490010152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277955) (lf 1026943867457142880) (lf 13356277955) (lf 13356277955)) (lf 109412288176132714901618730) (lf 3506533)) (node (node (lf 11476967587) (lf 94562832302124) (lf 11476967587) (lf 11476967587)) (node (lf 8707854107422429315212) (lf 137999447359520) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007269) (lf 15301640199)) (node (node (lf 103915460059277) (lf 1144026463994478644) (lf 103915460059277) (lf 103915460059277)) (node (lf 2040033) (lf 5903624713299868942348) (lf 2040033) (lf 2040033)) (lf 17249067233) (lf 819738702179123224)))) (node (node (node (node (lf 1335429) (lf 15435874344) (lf 1335429) (lf 1335429)) (node (lf 35737416605737) (lf 918834384642457654) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245066955) (lf 855785093665898508) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 1433739) (lf 14227767368) (lf 1433739) (lf 1433739)) (node (lf 69823350956091) (lf 9371972915721065496640) (lf 69823350956091) (lf 69823350956091)) (lf 59930162520101) (lf 3506491)) (node (node (lf 119857371897994) (lf 1035927976698888232) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377247941) (lf 1130507969470382092) (lf 125908377247941) (lf 125908377247941)) (lf 1648378493627318350) (lf 3408249)) (node (node (lf 94569074278532) (lf 8412724198492798189612) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535523156041) (lf 1130525563401519142) (lf 44535523156041) (lf 44535523156041)) (lf 206716307161204) (lf 100059450884103))) (node (node (node (lf 1155205) (lf 136350985551916) (lf 1155205) (lf 1155205)) (node (lf 3691421747) (lf 918834386655871030) (lf 3691421747) (lf 3691421747)) (node (lf 14832853197) (lf 882786896194338836) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 1319057) (lf 119860995244116) (lf 1319057) (lf 1319057)) (node (lf 1144019871287591070) (lf 8412670172889455689804) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 13208400242012121219110) (lf 3457357)) (node (node (lf 14966595743) (lf 1144030862041055272) (lf 14966595743) (lf 14966595743)) (node (lf 180325276262468) (lf 138001997414422) (lf 180325276262468) (lf 180325276262468)) (lf 974899) (lf 3383707)) (node (node (lf 1333091880732508196) (lf 112155286782004) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295916739) (lf 1130525564072607792) (lf 14295916739) (lf 14295916739)) (lf 2056429) (lf 1144039658134208523))) (node (node (node (lf 1245316) (lf 105565330604086) (lf 1245316) (lf 1245316)) (node (lf 11437512784544503578662) (lf 981890277923356730) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862815) (lf 828759099465662500) (lf 140202833862815) (lf 140202833862815)) (lf 3457321)) (node (node (lf 46732801122309) (lf 136354475212896) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115557171377) (lf 9150611997831264501844) (lf 106115557171377) (lf 106115557171377)) (lf 2040037) (lf 3277151)) (node (node (lf 864779649745617040) (lf 1008900880973856812) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 44535388921925) (lf 1130525562596212762) (lf 44535388921925) (lf 44535388921925)) (lf 2056419) (lf 475143)) (node (node (lf 26941055131685) (lf 1116998268757737524) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832804037) (lf 1130534361105285182) (lf 14832804037) (lf 14832804037)) (lf 69826438225983) (lf 10201415704))) (node (node (node (lf 9887797121270329483268) (lf 15033172026) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 136352328261814) (lf 123152416636986) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321377) (lf 107764488208452) (lf 15101321377) (lf 15101321377)) (lf 3375413)) (node (node (lf 18143619768341) (lf 918828887084204072) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 9372063005305799114848) (lf 13624729795) (lf 13624729795)) (lf 7315742765) (lf 3457383)) (node (node (lf 12013854883) (lf 94565114003500) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 1130496975964553252) (lf 5436465223) (lf 5436465223)) (lf 8121147495) (lf 868363)) (node (node (lf 8707709976289488486564) (lf 1117009263874179124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711852185) (lf 6493920523659648335884) (lf 16711852185) (lf 16711852185)) (lf 2105569) (lf 1143997876692008984)))) (node (node (node (node (lf 1597579) (lf 11543150636) (lf 1597579) (lf 1597579)) (node (lf 1369121227708629008) (lf 1026920777309962294) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9224362949183415074970) (lf 101165002047508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 1695919) (lf 15435874376) (lf 1695919) (lf 1695919)) (node (lf 69823216672799) (lf 954875276826345544) (lf 69823216672799) (lf 69823216672799)) (lf 13134604257418382426148) (lf 3375425)) (node (node (lf 2214846491) (lf 7114014760) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276964839618) (lf 1130488178797658132) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 17114718415) (lf 3506553)) (node (node (lf 125355869642884) (lf 9150611975841031946284) (lf 125355869642884) (lf 125355869642884)) (node (lf 101553310987325458780586000) (lf 1130507971483648042) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2039993) (lf 125351036928011))) (node (node (node (lf 10000375941) (lf 12885426228) (lf 10000375941) (lf 10000375941)) (node (lf 3959840787) (lf 8265123229802647207990) (lf 3959840787) (lf 3959840787)) (node (lf 1008927827197329612) (lf 101166210138134) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3522841)) (node (node (lf 1812111379) (lf 14227947604) (lf 1812111379) (lf 1812111379)) (node (lf 35738356162593) (lf 9150566957436944203852) (lf 35738356162593) (lf 35738356162593)) (lf 16040911047) (lf 3211601)) (node (node (lf 1318945) (lf 1026943867054456872) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 138004682096662) (lf 58829979639883) (lf 58829979639883)) (lf 811091) (lf 3539327)) (node (node (lf 1400875) (lf 126450682773556) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 134703329247300) (lf 1728659) (lf 1728659)) (lf 2105581) (lf 10200875032))) (node (node (node (lf 221195) (lf 119858981978166) (lf 221195) (lf 221195)) (node (lf 101717107957927) (lf 1116998268757737530) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699612367) (lf 101166076264484) (lf 140202699612367) (lf 140202699612367)) (lf 3244331)) (node (node (lf 117108257235091) (lf 136354743648356) (lf 117108257235091) (lf 117108257235091)) (node (lf 9445602264933595545760) (lf 9150593986731289870426) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 59930565173291) (lf 3440993)) (node (node (lf 1008911880453030032) (lf 1116987273641361452) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 100344827939109294114947140) (lf 1130493677161185312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1859763) (lf 13690830859)) (node (node (lf 26941055082509) (lf 125351037042740) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827027) (lf 138002265931850) (lf 1827027) (lf 1827027)) (lf 14093884496544365527102) (lf 83566373699608))) (node (node (node (lf 774698310208405636) (lf 16643981370) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 136352328261784) (lf 126450951569466) (lf 136352328261784) (lf 136352328261784)) (lf 7181475939) (lf 3506485)) (node (node (lf 12416393365) (lf 1035922479140667432) (lf 12416393365) (lf 12416393365)) (node (lf 15235375299) (lf 138000118751274) (lf 15235375299) (lf 15235375299)) (lf 13429720636300764741676) (lf 3457387)) (node (node (lf 8338730055520019054755) (lf 8043699245025388494892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989323) (lf 1130514568150859812) (lf 6375989323) (lf 6375989323)) (lf 7986798647) (lf 17046683659)) (node (node (lf 8707709976289488437388) (lf 119853881704500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52233044189211) (lf 7305577262904345001996) (lf 52233044189211) (lf 52233044189211)) (lf 3187075) (lf 1026904285038542872))))) (node (node (node (node (node (lf 286731) (lf 12885426216) (lf 286731) (lf 286731)) (node (lf 11745452199) (lf 1035953265466703924) (lf 11745452199) (lf 11745452199)) (node (lf 52232909905947) (lf 6272631652368769122316) (lf 52232909905947) (lf 52232909905947)) (lf 3293443)) (node (node (lf 647175) (lf 123158187999296) (lf 647175) (lf 647175)) (node (lf 11585104751532957909018) (lf 9150503900445091135552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15504023779) (lf 3473719)) (node (node (lf 1269787) (lf 3892740136) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1130488178260787212) (lf 46734412161093) (lf 46734412161093)) (lf 15906676909) (lf 3285391)) (node (node (lf 55528357437477) (lf 8486457131592242069548) (lf 55528357437477) (lf 55528357437477)) (node (lf 100949364644900102929465414) (lf 1130496976098770982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2089207) (lf 918828887084204043))) (node (node (node (lf 1089541) (lf 112161729380396) (lf 1089541) (lf 1089541)) (node (lf 12953460911) (lf 8043645207327418089526) (lf 12953460911) (lf 12953460911)) (node (lf 6241869901) (lf 828753600833699860) (lf 6241869901) (lf 6241869901)) (lf 3326223)) (node (node (lf 5435957261) (lf 119860458373196) (lf 5435957261) (lf 5435957261)) (node (lf 140200686117039) (lf 1117009263874179144) (lf 140200686117039) (lf 140200686117039)) (lf 15369789605) (lf 3547567)) (node (node (lf 4228112411) (lf 136347495497768) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1130534358286712852) (lf 1630279) (lf 1630279)) (lf 2105583) (lf 3391869)) (node (node (lf 10847144912192639614982) (lf 100059450884148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107603027) (lf 1130525563669954602) (lf 6107603027) (lf 6107603027)) (lf 1007675) (lf 981896878281670732))) (node (node (node (lf 13221798021) (lf 15033172020) (lf 13221798021) (lf 13221798021)) (node (lf 1387172460461703204) (lf 9371954895824997842998) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825364451407) (lf 828753601639006240) (lf 69825364451407) (lf 69825364451407)) (lf 3244321)) (node (node (lf 12013707411) (lf 126458467762266) (lf 12013707411) (lf 12013707411)) (node (lf 106115691421873) (lf 9150611993433217990732) (lf 106115691421873) (lf 106115691421873)) (lf 127008828350631) (lf 3424597)) (node (node (lf 53330676293649) (lf 136347495776296) (lf 53330676293649) (lf 53330676293649)) (node (lf 120410282221763) (lf 1130500273828397082) (lf 120410282221763) (lf 120410282221763)) (lf 2056437) (lf 83572212711448)) (node (node (lf 10994736881380117200906) (lf 918839882200645684) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995624981) (lf 134706147819630) (lf 51132995624981) (lf 51132995624981)) (lf 2007229) (lf 105563317338136))) (node (node (node (lf 1400971) (lf 136351656640566) (lf 1400971) (lf 1400971)) (node (lf 1107989974287311026) (lf 1117004865827602490) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 53332690051105) (lf 891813892429758502) (lf 53332690051105) (lf 53332690051105)) (lf 3391789)) (node (node (lf 954846693886673028) (lf 16643981418) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4765294659) (lf 9371981937213971415130) (lf 4765294659) (lf 4765294659)) (lf 109412288176133265261609034) (lf 3391845)) (node (node (lf 2886000675) (lf 819749697295401004) (lf 2886000675) (lf 2886000675)) (node (lf 990904631520952460) (lf 101165808181280) (lf 990904631520952460) (lf 990904631520952460)) (lf 958549) (lf 14630469643)) (node (node (lf 103915728511147) (lf 1026932871938015284) (lf 103915728511147) (lf 103915728511147)) (node (lf 1843413) (lf 1130534363252768862) (lf 1843413) (lf 1843413)) (lf 9445881521099733975230) (lf 83569997676568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 1144040757645852724) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961242) (lf 7453232280287582666764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3514795)) (node (node (lf 1433745) (lf 136352327729216) (lf 1433745) (lf 1433745)) (node (lf 12886450348) (lf 8412724209487914467392) (lf 12886450348) (lf 12886450348)) (lf 15504007331) (lf 3391803)) (node (node (lf 10404368998033136959498) (lf 136347495333928) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747289283) (lf 1130496974353940492) (lf 117111747289283) (lf 117111747289283)) (lf 61030076833871) (lf 3391859)) (node (node (lf 55528894275589) (lf 8265123224305089069100) (lf 55528894275589) (lf 55528894275589)) (node (lf 14966972615) (lf 1130512369261789222) (lf 14966972615) (lf 14966972615)) (lf 2023607) (lf 125353654517812))) (node (node (node (lf 2483200005) (lf 125355869110316) (lf 2483200005) (lf 2483200005)) (node (lf 12953460881) (lf 9150449851752004452406) (lf 12953460881) (lf 12953460881)) (node (lf 12839366271999406669900) (lf 891813891221798932) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3162391)) (node (node (lf 1187981) (lf 13691076684) (lf 1187981) (lf 1187981)) (node (lf 864796144030826654) (lf 136347495776328) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892455) (lf 3342663)) (node (node (lf 6375858207) (lf 1008922871206674472) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 138000118136854) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007735) (lf 3506557)) (node (node (lf 126456052375714) (lf 1116992771199516724) (lf 126456052375714) (lf 126456052375714)) (node (lf 12470404363979179180050) (lf 1130507971886301232) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 893021) (lf 1117004867103031372))) (node (node (node (lf 10201727108) (lf 16643981364) (lf 10201727108) (lf 10201727108)) (node (lf 1499191) (lf 1116992771199942710) (lf 1499191) (lf 1499191)) (node (lf 123710025195679) (lf 6272640672762163413028) (lf 123710025195679) (lf 123710025195679)) (lf 3309863)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (node (lf 141300197744825) (lf 9372062994310682837068) (lf 141300197744825) (lf 141300197744825)) (lf 1892581) (lf 3391835)) (node (node (lf 106113677861009) (lf 864785690750517292) (lf 106113677861009) (lf 106113677861009)) (node (lf 981896882577490058) (lf 1130512368456482842) (lf 981896882577490058) (lf 981896882577490058)) (lf 2056439) (lf 425995)) (node (node (lf 94569476931722) (lf 1026926274868150324) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974726246480931749908) (lf 1130514569895690302) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9445858999802391134396) (lf 123155503644696))) (node (node (node (lf 9887652990688889487364) (lf 13690830906) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106115288719513) (lf 119853881704506) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457348640) (lf 1071957877524906022) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178801)) (node (node (lf 10256632912558071889926) (lf 819749693805658152) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624713411) (lf 9371972933313251541088) (lf 13624713411) (lf 13624713411)) (lf 1941613) (lf 3539301)) (node (node (lf 12013838499) (lf 918828887084318764) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472097415308) (lf 1130525562998865952) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007253) (lf 15301640203)) (node (node (lf 103915460010125) (lf 981901273039798324) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843353) (lf 6051198665889813790732) (lf 1843353) (lf 1843353)) (lf 17249067201) (lf 9371765728147973521432)))) (node (node (node (node (lf 1597573) (lf 868392) (lf 1597573) (lf 1597573)) (node (lf 26941055115281) (lf 954863182198292534) (lf 26941055115281) (lf 26941055115281)) (node (lf 9224371956933029675210) (lf 882806691430170636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149)) (node (node (lf 1695883) (lf 14630469704) (lf 1695883) (lf 1695883)) (node (lf 69823350956087) (lf 1116998268758081600) (lf 69823350956087) (lf 69823350956087)) (lf 55531981545509) (lf 3522875)) (node (node (lf 119857170497674) (lf 112155286781992) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289221) (lf 1130514566540247052) (lf 117111747289221) (lf 117111747289221)) (lf 1648386740300103758) (lf 3424633)) (node (node (lf 125355869642914) (lf 9150593961442522431532) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750412361) (lf 1130534359494672422) (lf 53331750412361) (lf 53331750412361)) (lf 206716307161204) (lf 100064886734902))) (node (node (node (lf 1220741) (lf 139649520484396) (lf 1220741) (lf 1220741)) (node (lf 3959857203) (lf 9150503894947532996662) (lf 3959857203) (lf 3959857203)) (node (lf 15101305045) (lf 909808493958610964) (lf 15101305045) (lf 15101305045)) (lf 3293463)) (node (node (lf 1450129) (lf 123159530176596) (lf 1450129) (lf 1450129)) (node (lf 9371810785588483047582) (lf 954875278302806092) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 13208400242012120989734) (lf 3490125)) (node (node (lf 12819095707) (lf 1008926169741606952) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 138002265882646) (lf 1663051) (lf 1663051)) (lf 1007715) (lf 3408255)) (node (node (lf 162730472685604) (lf 119852807700532) (lf 162730472685604) (lf 162730472685604)) (node (lf 14295916691) (lf 1130534360165761072) (lf 14295916691) (lf 14295916691)) (lf 2056413) (lf 136348770959466))) (node (node (node (lf 1245328) (lf 12214403126) (lf 1245328) (lf 1245328)) (node (lf 11437512784544503578646) (lf 1008911876090232890) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967070927) (lf 7453277329477995986980) (lf 14967070927) (lf 14967070927)) (lf 3522857)) (node (node (lf 10182836929063844724740) (lf 139653010145376) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288670369) (lf 9371981933915436531796) (lf 106115288670369) (lf 106115288670369)) (lf 16644882660) (lf 3318163)) (node (node (lf 1008894837821472912) (lf 1026915279751774252) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388921869) (lf 1130534358689366042) (lf 44535388921869) (lf 44535388921869)) (lf 2056403) (lf 475147)) (node (node (lf 26941055131661) (lf 1144019866924613684) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832803989) (lf 1130514570432561222) (lf 14832803989) (lf 14832803989)) (lf 14093884496544902529118) (lf 136349643374616))) (node (node (node (lf 112709673787525) (lf 15301640250) (lf 112709673787525) (lf 112709673787525)) (node (lf 1116998273120780440) (lf 1144037459110920250) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1153045214564941984) (lf 111063023091786) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391797)) (node (node (lf 153933775577108) (lf 981879282806915112) (lf 153933775577108) (lf 153933775577108)) (node (lf 14161600707) (lf 1117018059967381604) (lf 14161600707) (lf 14161600707)) (lf 7315693645) (lf 3359083)) (node (node (lf 15235080355) (lf 8412580083304722071596) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 134702523777060) (lf 6376005711) (lf 6376005711)) (lf 8121147447) (lf 16643981319)) (node (node (lf 8707655931444491223180) (lf 1144030862041055284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711950489) (lf 828743704692031500) (lf 16711950489) (lf 16711950489)) (lf 2105537) (lf 7822284261949826400280)))) (node (node (node (node (lf 1335443) (lf 100067101294636) (lf 1335443) (lf 1335443)) (node (lf 1369129474381414416) (lf 1035927976698921014) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 9224371956382669815962) (lf 828750302298767380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535)) (node (node (lf 927837191354318986) (lf 868424) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11732417495893935570974) (lf 1035940071326974024) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 13134604253569890156580) (lf 3408193)) (node (node (lf 2214846487) (lf 136347495383080) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 1103472078591655956) (lf 954875284410613892) (lf 954875284410613892)) (lf 17114718383) (lf 3539321)) (node (node (lf 1368103) (lf 9371972904725949218860) (lf 1368103) (lf 1368103)) (node (lf 12396576851988690042896) (lf 1130511270018580522) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056315) (lf 7114014727))) (node (node (node (lf 11074117765) (lf 589876) (lf 11074117765) (lf 11074117765)) (node (lf 12282388643) (lf 981884781439172662) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 104465953177622) (lf 1826911) (lf 1826911)) (lf 3162395)) (node (node (lf 5570207763) (lf 136353669906516) (lf 5570207763) (lf 5570207763)) (node (lf 175926223028272) (lf 9371927886321861476428) (lf 175926223028272) (lf 175926223028272)) (lf 16040911015) (lf 3244369)) (node (node (lf 35736342749209) (lf 1117015860944044072) (lf 35736342749209) (lf 35736342749209)) (node (lf 58829979607107) (lf 1130491477735243802) (lf 58829979607107) (lf 58829979607107)) (lf 811059) (lf 10200743943)) (node (node (lf 58827831877675) (lf 7114014772) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 134703463465030) (lf 14698569923) (lf 14698569923)) (lf 2105565) (lf 94568200896536))) (node (node (node (lf 352267) (lf 123157516910646) (lf 352267) (lf 352267)) (node (lf 105015777091751) (lf 1144019866924613690) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587343) (lf 1071957877390688292) (lf 17114587343) (lf 17114587343)) (lf 3260715)) (node (node (lf 117108257235077) (lf 139653278580836) (lf 117108257235077) (lf 117108257235077)) (node (lf 9445602264933595480224) (lf 9371954915616207143002) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 59930564976683) (lf 3490145)) (node (node (lf 1335331) (lf 1144008871808237612) (lf 1335331) (lf 1335331)) (node (lf 100344827939107644646129676) (lf 1130494776672829472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1728691) (lf 14227767303)) (node (node (lf 11068262641749675245580) (lf 139646433034292) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728711) (lf 1130525565817438282) (lf 1728711) (lf 1728711)) (lf 140204310388959) (lf 1026904284635398168))) (node (node (node (lf 918813498284261508) (lf 17046683706) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638576115755) (lf 136347495776314) (lf 34638576115755) (lf 34638576115755)) (lf 6778806339) (lf 3522869)) (node (node (lf 12416458905) (lf 94565113888808) (lf 12416458905) (lf 12416458905)) (node (lf 8338874188302428700867) (lf 138001460928574) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941733) (lf 3539307)) (node (node (lf 1351717) (lf 8412634126500250615852) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 134701180911652) (lf 7449731147) (lf 7449731147)) (lf 17114800375) (lf 94560953106443)) (node (node (lf 11879702699) (lf 1144034160575987764) (lf 11879702699) (lf 11879702699)) (node (lf 51133398278219) (lf 7453151215494289850380) (lf 51133398278219) (lf 51133398278219)) (lf 3195139) (lf 11543085096))))) (node (node (node (node (node (lf 548875) (lf 589864) (lf 548875) (lf 548875)) (node (lf 12819226795) (lf 1117018059967332404) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 828752500785184780) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 9961593097067841011718) (lf 125357211287616) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11585104751532957843482) (lf 8486457142587358347328) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15369789635) (lf 3506487)) (node (node (lf 50031738740763) (lf 105557411659816) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 1130491476795719692) (lf 55530505183301) (lf 55530505183301)) (lf 15906480301) (lf 3342703)) (node (node (lf 29139809902597) (lf 954857686116761644) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893198023) (lf 1130500274633703462) (lf 13893198023) (lf 13893198023)) (lf 17114783927) (lf 1026915279751708683))) (node (node (node (lf 1409392645) (lf 116559775957036) (lf 1409392645) (lf 1409392645)) (node (lf 106114751766673) (lf 8265006136212335362102) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321749) (lf 6494019607249497178132) (lf 6510321749) (lf 6510321749)) (lf 3178773)) (node (node (lf 3288604689) (lf 123158993305676) (lf 3288604689) (lf 3288604689)) (node (lf 140200686117023) (lf 1144034160575987784) (lf 140200686117023) (lf 140200686117023)) (lf 125909316706469) (lf 3211591)) (node (node (lf 6375596059) (lf 1026932871938015272) (lf 6375596059) (lf 6375596059)) (node (lf 43435608825923) (lf 137999044263958) (lf 43435608825923) (lf 43435608825923)) (lf 1958065) (lf 3416479)) (node (node (lf 127005875364007) (lf 1008906378532012084) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704933443) (lf 1130534359763107882) (lf 5704933443) (lf 5704933443)) (lf 2089211) (lf 1008918476045942860))) (node (node (node (lf 188423) (lf 15301640244) (lf 188423) (lf 188423)) (node (lf 1387172460461703188) (lf 1026920777712959542) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12913153249393756454942) (lf 855785095008075808) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277089)) (node (node (lf 12013756563) (lf 14630600794) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421857) (lf 9371972922318135263308) (lf 106115691421857) (lf 106115691421857)) (lf 131407143297191) (lf 3473749)) (node (node (lf 10625756950164884619280) (lf 139646433312808) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8043708269824413548682) (lf 138001058578458) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007267) (lf 327691)) (node (node (lf 96218878664867) (lf 954868679756480564) (lf 96218878664867) (lf 96218878664867)) (node (lf 12544308438262509879364) (lf 138004682702958) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1941725) (lf 10201137176))) (node (node (node (lf 1663115) (lf 139650191573046) (lf 1663115) (lf 1663115)) (node (lf 1107986675685277862) (lf 116555346772026) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332689952801) (lf 909828290939273254) (lf 53332689952801) (lf 53332689952801)) (lf 3440941)) (node (node (lf 116558434312324) (lf 17046683754) (lf 116558434312324) (lf 116558434312324)) (node (lf 5570601027) (lf 1117012562409242714) (lf 5570601027) (lf 5570601027)) (lf 109412288176133265261609002) (lf 3424613)) (node (node (lf 3422904355) (lf 9150404810258172526636) (lf 3422904355) (lf 3422904355)) (node (lf 1062962225558880396) (lf 1130507970812559392) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 958517) (lf 14630871130)) (node (node (lf 97318390292621) (lf 112157300195380) (lf 97318390292621) (lf 97318390292621)) (node (lf 2040021) (lf 666609712141336588) (lf 2040021) (lf 2040021)) (lf 17249067257) (lf 819738698957897752)))) (node (node (node (node (lf 1138821) (lf 15033172008) (lf 1138821) (lf 1138821)) (node (lf 16040583343) (lf 136347495776308) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825608357357895706) (lf 828755799320117260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3547567)) (node (node (lf 1695889) (lf 139650862661696) (lf 1695889) (lf 1695889)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (lf 1035953273856082082) (lf 3440955)) (node (node (lf 10404369013426501148682) (lf 139646432870440) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 125907840311491) (lf 1130500272888872972) (lf 125907840311491) (lf 125907840311491)) (lf 69826438324303) (lf 3252619)) (node (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714439) (lf 1130514568285077542) (lf 16040714439) (lf 16040714439)) (lf 2039929) (lf 136348770959412))) (node (node (node (lf 4630683653) (lf 126455380754476) (lf 4630683653) (lf 4630683653)) (node (lf 864788446912544912) (lf 8043699250522946633782) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305051) (lf 101165002522644) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 10805715085) (lf 136353133035596) (lf 10805715085) (lf 10805715085)) (node (lf 1144019871287656622) (lf 139646433312840) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 61029808136231) (lf 3457353)) (node (node (lf 10805829787) (lf 1035944469373550632) (lf 10805829787) (lf 10805829787)) (node (lf 126457663250626) (lf 16443179030) (lf 126457663250626) (lf 126457663250626)) (lf 974947) (lf 3539325)) (node (node (lf 126456052433063) (lf 1144014369366392884) (lf 126456052433063) (lf 126456052433063)) (node (lf 1745107) (lf 1130514568956166192) (lf 1745107) (lf 1745107)) (lf 1711434936395595868) (lf 1008926172627337306))) (node (node (node (lf 10201727108) (lf 17046683700) (lf 10201727108) (lf 10201727108)) (node (lf 34638307581975) (lf 1144014369366818870) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603743) (lf 828753601907441700) (lf 17114603743) (lf 17114603743)) (lf 3326247)) (node (node (lf 46732801122323) (lf 126458870415456) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691323553) (lf 9371927890719907987540) (lf 106115691323553) (lf 106115691323553)) (lf 16711999717) (lf 3440987)) (node (node (lf 123708011454617) (lf 94562832252972) (lf 123708011454617) (lf 123708011454617)) (node (lf 981897982089117834) (lf 1130514567479771162) (lf 981897982089117834) (lf 981897982089117834)) (lf 2023651) (lf 1138740)) (node (node (lf 95668988559498) (lf 1035933474257109044) (lf 95668988559498) (lf 95668988559498)) (node (lf 12544308438262509764628) (lf 138001460625470) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2089087) (lf 125354526933016))) (node (node (node (lf 9887797105876965343236) (lf 14227767354) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136902151184567) (lf 1144034160575987770) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457250336) (lf 828759099868315690) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244337)) (node (node (lf 10256632915856606773254) (lf 94561892663336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 1035951066711900256) (lf 14161584323) (lf 14161584323)) (lf 7315742821) (lf 3359079)) (node (node (lf 15235063971) (lf 981879282807029804) (lf 15235063971) (lf 15235063971)) (node (lf 1695823) (lf 1130534359092019232) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 15435874315)) (node (node (lf 130303739076749) (lf 1008922871206674484) (lf 130303739076749) (lf 130303739076749)) (node (lf 2039961) (lf 6124985642184786214924) (lf 2039961) (lf 2039961)) (lf 2105593) (lf 864774695634288664)))) (node (node (node (node (lf 1204363) (lf 16643981352) (lf 1204363) (lf 1204363)) (node (lf 35737416572945) (lf 981884780365168694) (lf 35737416572945) (lf 35737416572945)) (node (lf 9224371956933029675162) (lf 909828289194442764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244301)) (node (node (lf 1433759) (lf 15033172040) (lf 1433759) (lf 1433759)) (node (lf 69823350956063) (lf 1144019866924957760) (lf 69823350956063) (lf 69823350956063)) (lf 59930162274341) (lf 3277119)) (node (node (lf 981871590588432522) (lf 123151745237032) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311429) (lf 1130525561656688652) (lf 125907840311429) (lf 125907840311429)) (lf 1648386740300070990) (lf 3449251)) (node (node (lf 125355399856260) (lf 8486529189186280128556) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395977) (lf 1130500274902138922) (lf 53331750395977) (lf 53331750395977)) (lf 25233924212) (lf 1026920777309929483))) (node (node (node (lf 1351813) (lf 12214255668) (lf 1351813) (lf 1351813)) (node (lf 3557187619) (lf 9371864823832450269238) (lf 3557187619) (lf 3557187619)) (node (lf 15101305037) (lf 765702099425329174) (lf 15101305037) (lf 15101305037)) (lf 3326231)) (node (node (lf 11879587985) (lf 125358553464916) (lf 11879587985) (lf 11879587985)) (node (lf 1144019320927797406) (lf 9150539935839179931724) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15504007367) (lf 3359055)) (node (node (lf 14966579355) (lf 119853881704488) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 16844980246) (lf 58829979623499) (lf 58829979623499)) (lf 1007699) (lf 3441023)) (node (node (lf 162730942472230) (lf 123151745237044) (lf 162730942472230) (lf 162730942472230)) (node (lf 1794259) (lf 134702926594110) (lf 1794259) (lf 1794259)) (lf 2056381) (lf 139646433312779))) (node (node (node (lf 1138699) (lf 112162400469046) (lf 1138699) (lf 1138699)) (node (lf 11437512780695877238806) (lf 1026926274868150330) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114587355) (lf 882806693040783396) (lf 17114587355) (lf 17114587355)) (lf 3162411)) (node (node (lf 10182981044251920580612) (lf 126459138850916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7121298999747529801888) (lf 8412724223781565628506) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 61030211084363) (lf 3342687)) (node (node (lf 1008911880453079192) (lf 1035922479140732972) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 42336231399437) (lf 738678307671015456) (lf 42336231399437) (lf 42336231399437)) (lf 2056371) (lf 12885426187)) (node (node (lf 24741897609229) (lf 112155286896692) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295802005) (lf 138001997496390) (lf 14295802005) (lf 14295802005)) (lf 14093884496544902529086) (lf 139648178307096))) (node (node (node (lf 112711552868493) (lf 15435874362) (lf 112711552868493) (lf 112711552868493)) (node (lf 136351858475160) (lf 125351439925306) (lf 136351858475160) (lf 136351858475160)) (node (lf 1859683) (lf 909834882237677636) (lf 1859683) (lf 1859683)) (lf 3424565)) (node (node (lf 12416393365) (lf 1008900880973791272) (lf 12416393365) (lf 12416393365)) (node (lf 15235342531) (lf 1144039658134257764) (lf 15235342531) (lf 15235342531)) (lf 7315693613) (lf 3391851)) (node (node (lf 12013887651) (lf 918828887084433452) (lf 12013887651) (lf 12013887651)) (node (lf 7449747535) (lf 1103486373316771876) (lf 7449747535) (lf 7449747535)) (lf 8523800679) (lf 16643981323)) (node (node (lf 8707709976289488486540) (lf 1008926169741606964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136354475966616) (lf 7010429357724455305228) (lf 136354475966616) (lf 136354475966616)) (lf 17248821441) (lf 9371810764144247308312)))) (node (node (node (node (lf 1597587) (lf 11543199788) (lf 1597587) (lf 1597587)) (node (lf 1369129474381381648) (lf 100062672142390) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1810525) (lf 6272631656766815633428) (lf 1810525) (lf 1810525)) (lf 3244303)) (node (node (lf 1187857) (lf 16643981384) (lf 1187857) (lf 1187857)) (node (lf 106115691372719) (lf 112157300195400) (lf 106115691372719) (lf 106115691372719)) (lf 107598678076771388835266596) (lf 3440961)) (node (node (lf 4228128799) (lf 139646432919592) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878448541828) (lf 134702523645972) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 140203773452495) (lf 3187075)) (node (node (lf 56628540153895) (lf 9371981911925203976236) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644407632502292496) (lf 1130512369530224682) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1040507) (lf 7114014731))) (node (node (node (lf 13221601413) (lf 13690830900) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 9371927874227233570870) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034767) (lf 12348686358) (lf 53332690034767) (lf 53332690034767)) (lf 3195163)) (node (node (lf 1812127763) (lf 139652204838996) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028256) (lf 8412724216084984234060) (lf 175926223028256) (lf 175926223028256)) (lf 16577781959) (lf 3342673)) (node (node (lf 53330676293663) (lf 1144037459110920232) (lf 53330676293663) (lf 53330676293663)) (node (lf 99740291179273090748661770) (lf 1130493676758532122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 679987) (lf 10200743947)) (node (node (lf 10994520700901422022666) (lf 136347495383092) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14698569875) (lf 138002266783818) (lf 14698569875) (lf 14698569875)) (lf 2105533) (lf 10200973336))) (node (node (node (lf 614411) (lf 125356540198966) (lf 614411) (lf 614411)) (node (lf 135802102669479) (lf 981896874993221690) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114587295) (lf 7231889380094826070054) (lf 17114587295) (lf 17114587295)) (lf 3309867)) (node (node (lf 83572884127876) (lf 15435907174) (lf 83572884127876) (lf 83572884127876)) (node (lf 9445602264933327044768) (lf 1026940568922259546) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 61030076801099) (lf 3514795)) (node (node (lf 2617548835) (lf 7527091331768779194412) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 1130496975696117792) (lf 112713566560397) (lf 112713566560397)) (lf 9224480056518695862450) (lf 14227767307)) (node (node (lf 11068532859376786292772) (lf 954875276826345524) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1827015) (lf 1130534361910591562) (lf 1827015) (lf 1827015)) (lf 140203773386943) (lf 774702702281457688))) (node (node (node (lf 918828891648401546) (lf 112163071557696) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638576115739) (lf 139646433312826) (lf 34638576115739) (lf 34638576115739)) (lf 7181492323) (lf 3359031)) (node (node (lf 1319065) (lf 1116987273641295912) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 1103463281961631756) (lf 1613893) (lf 1613893)) (lf 1941709) (lf 3244397)) (node (node (lf 29139809902627) (lf 918828889097732140) (lf 29139809902627) (lf 29139809902627)) (node (lf 6375989319) (lf 1130525563267301412) (lf 6375989319) (lf 6375989319)) (lf 2040055) (lf 4832165899)) (node (node (lf 11879702695) (lf 1026943867054456884) (lf 11879702695) (lf 11879702695)) (node (lf 51133398278171) (lf 666609716033650700) (lf 51133398278171) (lf 51133398278171)) (lf 3227907) (lf 426024))))))
set_option maxRecDepth 524288 in
private def p23602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xabc57e811704720a1434586950e661a9433987110e7608ec63e87150f322844122818909a62bda3ccc59d04720a1434787170d061a2c399867315fa20546b28cbd0362067c12284d114151c562ce85a715f2336c2cac5a715f216a4573844107da2bc211dc5a705720abc1388bb8822f169c15c82af17722d240318b310b5208ec3f582790b2a2f4409b81170022030c59180f3193e2d9a2cac5a9147a169c527844107d6290211dc5a7149e1e6440a82b9055e2cc457e859d01e2291c526857119d20a141438167047635a434f87170e2a16526b4c047057a0afc109811d038203a4318865a99d3169c527857105720abc57e8ce8948f169c15c82af102a2bf42ce89ab046a0a1434587330ce609140c484d3148d359e38b87148c47188c04346c38e4e1b0a6b1c567046a091a64dc2b91ace358c64d4d678b4e359c1488299152d359e2d38a4f052628aa34dc69b050935966ae869b857a1a6c3454d63852a287a6b0c2350489357e09a82b69abb08e414c82848e631ccc3988ce09ab7158411a8cea9ab32d0c2718b4e9aa7159c6a94d578b4e14841b7821c9aab16cc2954d53846a350a6a8c0e9017e02e458d4d4f8382342e0438d0b0cb1195e38f86569613351c5848b0c9a9b02b40264d4b806e014a6a4c70f0c91351e0ed81d516e5351601a805281d7011c0754601808e18026a1c24519a60a126a0c7330d1534fe2b3824519be164a584c1d3161134f613382b69a772e3c2578bd48c2b1c8430a466d8cda086a648c5410b5e324438546118c22176269cc7210cb134de30d871f0c2534060308d009a6b0df41c08bd49a67187c0434d318e1e1aa2697c60704352e36024804b171934b65a68cb7169d34a62d985b10a5534866878b469a3b00d402646718ce2021a318c70f0c6119c6318870f0c3d1806043861f0c0218c4077421d810e188c10e86078c0e19c2686c05b00ba2d0a684c50b12ad341e0308d088c5b1c7c3164d01806601ea678c0471a412ed63828642964b12b419645fb8bf634a431ec03300a117ee2fd80910c7917ee58c8bb51a5634045b780a100b216dc2d985fb03f218f409c813517ca2cec5aa8cf101e203cc5924cf1808e341c6868d208c7b2ed469582010b4e18f2592cb25008232e231ecd1d056517ee58c8bb51a5634045b780a11a1a080402c81d10b52169c0f181cf17060074010802919e22d5403686130bf618f469682b3013204e41a78be516762f7c05f8407021934b65da8d1d1a5716dc2d981f703f601941038d249a532ed42db85b30b4e0224045808d0566089c05681f71a4f07ec692c16b039d348e043863f1a171c8430e4d018262169c10082cf05652ed65e385a71a1634045da82c90566345e045822e9a03066c5d38d0103a62e0c0ea8d171631348605f8d1f810e187c300863101d5345e01e8061015a01ea678c13519e1342e680819b174e02340498201176a074c0ea8b83163200f403d46298e4218a2680cd1f178e0b245da8d0b0ffa34042d38195170606c45ca8d1704ba0ada68fcd0b0b4e0acc68bc7fd1a02082c1008b95176a06c40ca8b829a1716a42aa854d027204d45f28d0b1a2d34761648bc6833701940cd4d1b81522f8a653c067194d3466303864c9a2f2f7c68accb707c5344e019804c9a231cd437bc7270ded066e10381ca832b0654009819a9a1f16a4089c0630225343608e8b3a84330864336c0870cda1c7c30d4d0b96aa16a420388289a1300ec03d4d078b520dfc1bd8bd9196e2f7a682c5a70116023415b4d0382d206a2680ccff0b6e16c42d3805300a2040c07f808b011a02d417082b299ff16cc2a98545006e00e42554cfd816a33ee01c805099f315c42eb8cf79906164267ac0150042064a679c5d70c231cc430887238e4616ba678c5a9190b018c08b42b18ae23212157c2b1012e0aba677c5a7041e1484676c09905651a262f485190bc5183e307868899d70a14674c68b0c221c442c94cd399a61a2a673c17302ea157a672c3c90d921654306c60d0e35338e2b9859099c315c466b4ccb99961a2a66fc7130ceb1c9c33a460b8e2a182c34f82bc99bb084415e469b8c221a6a66dc5790bb133660a182be8cff1ccc33f4cd78b3e176233bc677057e182c34f4cd58e62334e399867299a3091c0b7c5af02de19da667c4ff0b993336119819f04a51b1638b86c48c73183431c4ccb8e661c42664c60b0d060952662ccc50abd331e38b8676844b08b4112809c8a47148c2e64cc5803a007c2474cc38872140c1898362998311ac65fc7150e2e1b6a65ec579052a094a65dc011003e0c7265cc0b5009932561798c94996f019c1c382f3069d32d62d385ed19670a2c2e64cb1811e02640aa4caf8e0a18ca656c387097f0cbc25b84bf0abd32ae2b184a1195316bc373816f8e2e1ca20b6c16d02de157a653c389069d32962cd810107ed328e1c8809c994310dc1b44c9f816603f40264c9d816603fc027415b886e0db20abc15b0116055a64dc5a714fd326605a8050992f1c7c35c4c9580ce0e1c1a34c938b5e0af439287270d3932463998722991f08240e54c8d8ac2164c24d8c8b8e261b9639386e49913077c2d786690e121caa643c421081932162c985d719071c44640c7330e61165e2b0859698ff158463ec5750b2931ee1d983b5004531e62d2823905220a0a2c8c5610b21) (q (ReplayFast.packedGroup 6 0x1ae035806503fa1e560e784df80263262204ca4100e101ae0358527166233fa035cd0d0a4e33fc20484df00d62f342fd84e307be1e4e19285a9196e231a035c5570a9a09ac2d3828100d62e3c59a8bdf0092059405f824f1446287c285863398fa0692035c2810aae153413585a9016a01ac3198a6d1672138c1278b948c6702d403583df067b101c681824f172501ae14085a90f261e5450b8a1f06762ce4271833d017e2e540b28bd701de18cc38286030cba00340df802500d6074403d8b1889bf1024293854d0aa6132c6b2854d0a4e154c265840919fe155c135828109be2e3c59a8bdf1a76093c50e44df8812149c67f85570a9a09ac68687eb09be02d42d485a70e2a11822e8c851052a21a226fc2810b52174451e84df142d28f62a68553099628f45ca84e319362e2416a8a58947b093c5998b3b167229ea2e8c2810b5228f45368a1709c617445ca4a3d850233a45c684df0ba22e545c88a3d16b917465c68165049e2ccc5948b3716762ce425780a91971137e04785b50b66287c19b8a130c7a0da2204c52719fe2e6c5d08b85165a2e9c1be8bd7016a2e8c052863d1619100603080b500f909fe13f84090802174426f84d719212f8e5f285b50b622f8a6b2cd6917992f8e23a8d6517c533fe67f80fa9ad32e2c5e585fb095e138c46f4a3d815228f431f4d658b520a045378a6b08ce2dba6accbdb01522da26a8cbcf01522d9a6a1c4071a6f119c223436f86de0de42638bca96732ce459d4d2d91e223bc149890088e711cc2304b3989c62cb251fc129025a2ce2512ca3f1449341615d8a2497ab0dbc6828d2d17a929be2d485a70502174c5374b31824a048c5984d35824a049c5e8434b80ce0d2a692c22b01390d3e033834e97a707fc04e463f8c7e19645e944c7841a131a57ec5a715f92f5e092805b1a492f4e140812500b6138c5e94afd841a2bf25eacd3517aa0dc45eb4d3586f20dcc5ed4d2d8b4e082425d85209a4b02fc127860094f712bc53d41e783fa079a5e9c1c50012042a2fdc5fb17a5348658a81f712d307544b44d0580ca08240e780210b520e2c1a74d039672101c59a4cb78b522f2c5e88cb7080e2f3267fcd5916a933ae19287ea8c4b189404343a188ce0e82263c5a7098d33a669a8bd906f22f7a672c61b010d25a615d828112d10dfe2d4837b06fe34b265fc527168932e659d85a90aa615340e28a7b0cb2132c3908cb70c3a2cd41be8086992f166c13a470d8e4e1c342a04c7d8c9a1b5431a80ee95170a4c4334a3f8b52169c51f8291052a29ba512c5a90b4e2894545829914a52eae140829c9647188404344c7898e148258dc2bb043d2bf625e8520947f16a42d38a3f0526285a57bc7050d2d2bbe0e8822e95d70dec04346418c621902571cc9b14b1197e36a865e949b019469241e382d6078a523c16b03ed1ab634c86ac83cf01840f381ca948334dc0434a3d8e4228ae30e80868743021c1d08c970c35282e0328a0a83c701940f181cc8ff70b2413547f1850206fa3f2c05d037d17662b085d8836706cc38c479984260b023a0c0630b521e6234dc2930579194e2db85b303f607e40fe81ce83671c2432981b28d1b1cd430cc7270d19045e382865c81f703ec08b8d45163503ee08b8b1b01f62d1a165c6bf0d32186208bc2cb168e04043a08b47022e0b2c136859d0b4e212c44588e710f208d4149869a8e832cf408b82cb168e09b440a859d1096222c43c82bb1aa62d240d8825d168115166b3869e85970b2c5a3859b04f50b2e08b8815168e15143f282cb167e1d043a2c0b500a91d062db85b10e8915165a38117102a16dc2d8874105962cfc0c485450e8b2d140d88b4104ba0b743a1c0b300a9151605a804d19fe2362165cb47019a0b2c2a24741968e16743f8874116821d0c59f8d53051e15123a1c815031206c43fd8b4519fe32e23a0c7430e8a1d045a38117019a093440a825d164e2d240948d510c661c1432e8545167e05fc0c181c11686282e0b88205039d15162db85b10a8a327c65c82dc8a8b03342da85450aaa01141ec884b14031f4c06888ba93f707fc0d445938b2626ae2d787130e4e1c924b2c7090ca5045e431811710f20a642d388e68fd715342aa83e28f33004408a46cd8ac20e942118ce48c1b1834364468b83fe340a11dccbf08d9045e43c859d0476045c0be8d531355045e34585a7022e08ec3668799026a0adc1038a2b059220542db859d0b6607cc4d589650ace08d40c18d428f3328ac1648799041e34a23cccd050b5228f42d38a4f056e04e45a9844114821c561f680548d9b1a2c5a381351a411a2e5dc823b13562bf411d85a7149e167411a82850d161ccc38885d90b3629322ecc5710b25165639386cc847708ec2bc8239102a16743cc87150ace0a14345868f0d2a1ccc38b86a50ce61a0c39d824504a606240cf87eb15ea17642ca82771772341467f804c8fd7167466d87eb099e16a4571844107d62bba3f5c5a915be11041f58aea8e2b08ec3cc8a0f0b3a1fac66d87150e691fae2d489fb08820fac50047998af216742b085930e261c56393868d1ab908ee11c859d0b4e08ec57c85610aea33aa165cb1b05962cf40798b26847708e42d38a110ace169c40a859d050a1a2c39986730b362ee45a38135056e082c1008a1117122eac0d88244822f20542ce85a70572) (ReplayFast.packedGroup 6 0x1ac5058d0d00e6149c05a8125038a0a040e1821d071a01442608263802a0cba10ecce9010e012c3ce84e317b1070e14080b503fe187431087210e0a196434b81e7045e07440e187f102c2014401b84e31705079e05a812505722eac12681cd80a2004c4fd41c5941607fc5d38ba306fa07145cf84df098206aa0e2c0b500960ba4043861f0e1e1aa41948a0b0662014401c8b9c80e701ac5058d0d1a6a01cc5e68b9b17a2101c0e285fb09c61e4c6758bca838b2f441bd8b6701f62f3c6a88bcb08ce012c0dfc0870c421c14369844680e701ac505807317420a045ee8b690b6a16c423a8bdb08ce21ca039cd3500d6282c6868527016a282c0d081c5037e2db4054837100e507165f08a3d174501ce2d885b508ea01cc0df8be5174a0a0427181610f3a342c0e241bf8b6216d423a85a90b4e101c51e8ba7143a2d7a07dc38f098d01ce2d48b7316fe2d6c1408407142d01ae03980fb00d6073467f81bf168d07362d485a704c501ae07d8073169e017c0358b49168207345a38b450b6e169c2d98a6f037e2cfc5a181f30362074c69641cd969228fc5a2804916a60dfc2db85b105720b645378b3f036207343f58b0481f701cc5a7806b168a16dc2d882dd167a34a45a48b4101f6155c2a681e7067609fa0f3c05f014e047c02482bb043a07440f38b43067b019464741e783aa2c140aec0ad0c7901ce03585b10b6605745e680730a5616a42d381e704c704cc23941e797162f442038bb9175a29bc5bc81b1037e2eb45bc85b70b5216cc5cd81f303a623d2039c15d00d62f346948bb9171601cc0f341a1806e0142039c391175a2d9c053811b0b6216dc16e8b8b0092016c5e786d50c361c7c3098263012e022c31e80511626009401b835500e606846a342638b52155c2a685a708c20fb41f5826b04f1079e5b3811b00b62eb4053804917a20dec04386210e0a1b4c2038d37179d078e140859c837f02cc03280fd14de06fc02641cd83b6028c10c41bf802600cc32981cc834301942db85b31a4e072a0aec5b100d635542d985b700d606fc03282090396073c0b581fb02ba02bc0fe415d837e082403281cf02d6072c0e8806b024a016c0ae8b8f175e2dec5b4804903620aec0538bd50431057603581bf00ca08240e7815d011607f20aec5b30b6e019410481cb039e05ac0fd815d03420e44056809c834316c42db82dd0b6a16a40f180ad013a0e3c23a8b8d03422e445ae81e71725068602d81250f2a187c38786490b6216dc16e85570a9a09ac5128407067a2dfc0d881a083c716d42d485a70b622d845d9840708ea2ec42338a8914d60a4c56e41bf824a169c0df80970132148425681e3171e2e843198b3483c706fc045863d03c5046631e8118837f01ac092805b04c62e3c5d0804902ca0a044b781bf0066327c5df41bf97422ebc2db85b50b6607dc58a81d5014606fc32c87210c3a021c5ed836912da0e4c4b5496f97420a045d785b70b52169c2d882dd16d20aec4b480ad006629642d48a530b4e29745ee8441144629524b4cba1175e16dc2d98d208fd700cc64f427f84d6341208cc5b70b6607dc13f828102321fac2038b6d12d22c5a3f5c5a914a625bc15d81d5160d04662d481191765098e0358263170a0a043f58a1f0066327c5c44a1f970e2e145c885b70b6a16cc0fb836916160d540ea896c8fd7098c5c2828100d62e1c2db85a90b4e16c416e81e316ba02b401982bb14a6101c52c8b9284c701ac2d485a7143e098c239c39108e5098e0248125145e297c140816504c62f841b887ea84c728bc0198407193e098a3f5c0b300b62ecc05587eb010d297e0198ba5080e098c07e8d4c945f16dc2da85a90b6607dc1b48a2f050229ec52f8bb117c20754203896e94f716dc2d981f70b522c3c58b840712de2c241318a6f806e327a131c5b70aae15342d8826305b2289252fc5a906aa25b452f81d5080e2eca517c5b70b6607dc2d485570a9a169c5cb8b0d174a2e8c203835512f6297c55e8b09053200dc64f8263145d287e03585b70b52169c2d882dd03c602b40198a1f14b30e442308a2387da013a50fc0ad0092049402d827f050205943ca87eb8c3a1c8432c81bf03a234023cac6d517622dac5f080a715d51b561b88087015602a45b0427f8b6216d423a85a9172e2d7c5d28ba303cf0aec20384671511078e2ab854d04d61faa08cc40710e101ae0358091012e046413f8b4f1682017c02486d519fe2d540f181e703960df459f8b0503a200a43ca8409014a2d423cac35516a11b561088cbe84ff01ac04b809104fe1b543ca8b9a8dab01ac13f8bcd0a4e17ec271808b0c9b18f45e78bcd0b6a16cc589836906aa22b213fc06b012e02442ab854d0a4e09fc5c7826b166a093c3268795174119365c7804917be016c08c85a7050205945118a1f0ba6143c2858bdd034a04cc32686d51ab2188a13fc06b012e02443ca852704fd16762718ae284ff155c2a6826b04fe0a0452c8b951676093c428427f8b5216742d38ba715f62e14596824f10b62144431827f10cd29662718878947b101c5378be2943b174c2338adc8c67093c05f804902ca18ca3f5c5b50b660da451e82810fd629641278b91143a2c2a52ccb37143a2c0a51ecba3170a2c345968355049e215a50ec35510d9285e2338a6a8fd716a450f8a17066e284a0fec01300a1))) (q (ReplayFast.packedGroup 6 0x187c0f0472b8b0a0dba394c5ff098d1c9e27d852d0b210a2639182351a820a22392c45706dd1c8611a82888e3f017c02e870e8e2f359c37c470f88f613a2208c3a508211c2e1038d5e8e130184057809c8e0f00440c947058b92172c1b1470388660a02380c03f00f91bfe1a5834f05da056a026c027008e0284036804d0c5b18b430946fb8ad6065a37ac03300f91bce22a83b704fd1bbe2c2837c8dd312a418f412f825e0442373c1110226032413f46df9a5e18d236ec0b700a90bd617b82f50abd1b5e28d837a8dab0e9420546d387ae0c82368c3750c7d1b262c285eb089e0dba360c42109551afe2f6837c8d6f10e42e646b582721ac2289c1470a26105a359c2e506511ac61078ca28c5718ac30b46af846a0a0a354c35900dd1a9601b810300a51a8e01081968d3332bc20b41ef83de07b42e642cd859a173234bc2eb06391906075864102191a2e34582ac8d2b0bac197468b841e0dea344c2e506551a0e2c2837a83eb009c03641f183ea17240f8467d9952127a178c4fb0c760afa177c2f105de157a32ec5eb0b0a113c1bd464b8cfe19ca077c64b195e03ba134c58d04d50986130855104d10a7632e8af7053918462cf86108cd715d46ad466985e632b2158c59f0561013608e804c8ccb16946a946598b4a357232ac59f19f1194e2cf8cda89d7168427544e98b4213a2273c5a109cd13962d084e4881f168c207440b8b46102a24ec5630939127e2b1849e80e3016403841c180ba0702086c05b02190cae025832a80db0164036433f80be0cfa194c04b06510cb6025832c821f016c08741a5809206920d1c049034503be02380ee81db011c076406f80b201ba124c5670491091e2b382468497159c12543cb8aca0f2a1e7c565079d0f362b283cc879315941e442458ace09122eac59f0ba90a0e2d282828823168c208440d8b461032326c5a3190d0a262d28288850f169414342858b4a0a121e3c565078d175e2cf85d68bb7167c2ed44a18ac6128224cc5630931126e2b1849a8c931c5c34146478e2e1b9a26fc72709bd190e3938664882b1c3c20a462b8e1e18aa31fc71f19c9101e38f84068c771a9435146338d4a1a52310c6a50cf9187e352866a8c3b1a9432a461b8d4a18ea304c6df0db9181636f86c88c071b7c35a45ff8e121bea2fec7090de517ee38486b28bf31c2435745e58e121ba2239c73308e50e1639983848bc71ccc37a45e18e661bba216c6990859106e34c841a8b5f1a64383459d8d321b5a2a0c6990d7d0eb638283ac8a271c1432344098e42102227dc72f0b5d138e39685ae89bf1c942d744c78e5616ba255c7290b5d11ce3858540885b1c0427d441d8dfe13ea20dc6d108590eb636083ac870b1adc1c2400d8c12003220cc6050019105e301800c882b17fc00644098bfa0032203c5f900190f6610381ce8217046c0854393815a344a1c6c5671ac10dfe2d38688868f019c1a3408180c202021a4c06706910d36033834c839f01940e741c980ca07220e5c06503950df62d385e286f7169c2f0436f8b4e179216fc5a9082d0b5e2d48418850316a420d427f8b52105203ec06100f901ee030807a80ff018403f421d8ad612aa10dc56d07b104460318110822b018c08a41e78b5210720f1c0371931071601c8c9c838717ac2e641a18a061732085c05b0176042a092c6790e1219a208cc28b03e5045e28381f281fb029c58d40fb8362086a074c461076e106a043c1170c85020e2de85cb05b101ce16f85bf05ad01ae34c86b0804b00943a0806b01160142035cd0f0049013605c80f301d100960358a0b00e62d3c67f80fb169a012c1bc82e90106021c5a28b49168e02cc5058b431a1a03f4537804d167e0094019803903a62c145a58b2701460d5c0948408810f282c6868b49167a047c07d8b4d00962d1405380870c3e1c3c35482bb041a04640b48b25035504665a280fb169a012c1068a0b1686343459f81d3097a355a041c07300d6282c2938cfe80e704645dc811900d601cc0418bad0166282c5cd8bcd0b6e16d42d980fd14de01345bc81f3006600e40e98b1303862f22041c0b3141616dc2d98083024a07e4019804d01fa2ee208cc1c500e601ac2ab854d0232078c13281e703422f1a0f3c20d0aae153413284bd035d078e05981e2823301cc05981190b6e16c416c81e381fa01520e2c07300d6282c08c8b9901662e845cb85b70b6a16cc07e8a6f009a07cc0198039161a2c245ce81c386d60d5c41241a183c62efa08cc06b00e6282c2db80830b6604940fc8033016e04640264125816e07fc2ab854d045e049416a801304ca27ea041ca6f0105049605b8050823303fc03940838aae1534132868a80e7020c5e6806b141634340398d2906de2d9c08d8bad014e03ec5e5804b010e188438286d3179e2bf41c88d4317a1020e2d885b700e60b740358a0b01062da40ae8968810701cc694806b00e616c42db82dd14162bf40478391023101ce0398bcd00d6282c5cd85270bf6138c05a864c80e701cc0e180b500d6149c5ef8a0b174204946868bdb1ab20ddc04380830341070e0238b34834302d40ff861d0c421c8438286590d2e1fc40f38aee8107282c5d0816103422dea039c52700d601cc0e18083016a07fc0e284e30c7e1c843818513095a07f60fe81aa838b346c5b741c394162d7c0548ba280e7) (q (ReplayFast.packedGroup 6 0x11ec5124c098b3e15c42c949ab9356165a4dec5a50b4226f2508c59f0b42284257bcd670bb1130e1f084c28dd315e457b46b1808a1ba2335c5a50cd501b6053806c843f02ac10f407180c21ac2014c02900e130160248ca2973313bc5cc4b9f8ada2e7a354c0a50d51103e210840e84b705cc12d4ba381fe1d0a59ac5f5166925be14a86528f57108c4b747a98b52045400f811301320d3c09a80248f0f17b469a471f8bd22e8a30fc05900ba1dcc3a4861f0ed906663c3819900b2017c28084fd0e9a1c7c0ca8c088e3f13f4280871e8f030d2c1a483b103c30bb410d41998e9a14043c381e106a2016402e84fd0f52023c3c08349004200540cc47a98f521e1c02c805d0e9a140427e81950f5506660cc87ab8e3e30123d4c74d0a0207841a88051002600540e4809b06911e1e3a680ad03c20d44280807e8e3f1c7c0c481830f0d1e1602d805d0e411e06046808f039200841a4471f8f02062c3be46fd8b3e131a331c5670b4a131a0f0c4fd03c213fc3d441e189fe078230fc71f0316187c37e41e18a0213b402c805d0f0a062c3d581e10cc61c7a69ac2a3178d34be0c284f715dd34b60ff81ae8d7f161435f425b84b606b2694c1690359349e22b87409a4317ac1b74d1f884610ac45246b1815a1ac237ac0ad0de9346e1d882de9a2704dc0614d0f891a008a675c57119d534362fa852a9a1712ec1c74d059a0a342c40d81891059342e0c18185108d34163fe881103161ffa681c01501bd340601f807a99ff13d424c4cf989ea32320d1c4af034533de21c821a99e3108c1d283c699d733dc2ea4b0d961a11c2674c0b919c304746704ce583260872606c05900be3032670c0a71615336e2f485cc9993047465fc0b901d501b60ed806c997310cc1b44cb7804e0284037462b804e02843154cb38ab2086a657c3f7195b10e41d7821a99470164051862480e3076c0384c9f8e32165a31bc4470b3a18da64dc71d0b2d15063128541073d32660de8c788c1b18342cb4c9196e61282398c7310bb12d762118b5c965b2cb46b14c8f8e2619d45b74c8b8b2211cc38846ab8d5634c46578d33000603aa643c47b09de126a169c5290b9a0b4c13d4c7d8cea092a63bc11d17cd0c8e2b58322981f11ec5f2cba50b2d2f8e1d78be1887228fa5efc5710ba92f762c484d497b70a4c670412380b6048c6784bd98e262f5e33a824497ab0fa413d4bd183120e325bfcb7f0b2d18ae037862b01ad2e2627b8b88979f14142e64bcd81a20f3a5e5cb73048903be07781a496a72d4c6b14bc98072014a1c7c38f065d1b5e2f486d6978f161c1be4bbf87720bec2af46f388660d0c37940bf824602fc079864097731cb42cb4bb382a211d25d8c38b05f60d225d7c4c70bfe13925d6c6ff19412eae2f18672974f211c3e780d1116d2e9638986e509312e8e28c8ba18b060dea5cfc3af173b16342af4b9189ea2e425cdc5f719652e661848b9788f612625cac58d17252d6e298853316b52d3e2c382a3169d2e4e1db827f157a0f8a5c8c30709312e3e2108441081505be2b3816e86ff160c1bf4b8d851e0df25c5c1db181d2e260c284a0970f2c342364b61886e2d825c2c14f05c12e0e30283c696ff1c4c33a8d6296c313fc5b04b7b8a120df200cc061001e019400c819703f12de624d8b738bca19e25a6c28b00c201941148b4c96df08cc1234b6d998e0e325b5c089001e01425b4c2110a550ac62b08299056105be0b7838c96cf1c4c33a838c96c3019c030836896bf11ec24d4b5d874a0f225a8c06700c610c45a844e9866e13a25adc3c916ab091c5a9c6210d952d461d88280969f17b41b746fb851601840078065003232d437d81f8969b14040fb4b4b898e179424c4b498bfe139a5a3c4850abd1ca639484e6968b019c0318b43876e115c0f34b418b4a137a593c5a5164d2cf62ba8b3c967f332439b4b3d84aa2cee2c8860f0e392ce61db8280966f091c596c62116592cd6145822905c125ae4b584aa94d729ac1e34b338b960b82598c5610b221c4c37284df0a6a126a596c71d0b212ca6102817103552c9e27981bd0e463504141417982ee05e42af4b2582d206aa58dc4330e812c66098809c816f02dc099809c8e631cc43884b179916164258ac35506a62fe2589c307066e31da587c38f06f5130e1ef82f706f6130c1974b0d8c12138a585c0471a3d2c262548196960f17ac1bd4227844e0a2c283807703ed2c1610e85030a0a0202581c16103a607020fec09b011e07f255ec38715792bf609a820705592bee663869e95ef0a6463f8c8319ad2bbe23c849a95d717c42e640e7886a1732061c0c30221038e073801101c52b8e17f83c6957b0bcc1974a898c8e1be2191c4fd0b990c6e18d8015064529ee2f785cc94df08cc310824494d718142714a5f888210842364a5d89de1c7a52cc6c30dca126429d83c694ab0ec410d4a5385260a1a51fc313043528f62c683e2945f08cc14a8254944b131c2ff84e88cc7178c3314a238626087250fc68f198e358a50ec58d04c9285e21e82de881f110420749fb8c0a1c6c2c8496f80b6017c20883a50d9e25ae36283c892d3081c15948f58e2616423f8c5f50b991e563ca82468fd70bfc24c479d8912121c01147958a6616423c9c3b104fd1d061db82de8e67088c692441188461042397c51d01391cb62a282be8c3f) (ReplayFast.packedGroup 6 0x139623d84e4856b080415a4e73852a0af2550c30b154139c6227871e9cdf0b2c1cf4a6f887a29ba550c309154139b61838b889cd717d416e4c098ac2387c6048a489a2b392468a4e19819a3342687ce190935122e2458d0e9baf15d46eb449f89ee127a6ebc47b09de375a64fcc9f0935127e2b1818b0956191c663824b048a033429e849f043539a627f836c8c87190c34e49a189ee13bc4d04e6781560e72732c5e906dd398e2f4837c993f179464f4e618bd22f1a6c7cd8f1cb5397e055866c991715d46454ccf8bd2333a6c1c2331b0537460c58dd112b90f2606884ab19a21b141e4449f85fe127a72ec4ff14f5396e23d84e696bf06245af4de18b4237823edc1850fb539661848cf096bf37145b98b5e9caf062c72acbcb16bd2d26263847b1691394e66c8e5195f6091a4bfc19f09650d6e19b835a92fb25f44bf4d9f8ac6367a1e7c0d1079d393e10486be9c9b0cd41b14e4b8ac23022724c3890695391e1dc855e9c8b0cd417f83629c87168c2d08ab89c8314fc7144b5581a22d545ae4ce9872e33a271fc429084e277a2eac4df0e6a175271ec59f0b422be271dc4df0e6a176a71cc389069133060688b5c958710f41b745fb874a0cdc1828397078e0d6c2fd86c693f7168470f49e78aea27ec6784987998216424bcc97909f213c44c34979956a13cc4bc49599586279c4ac464d874a1932711c53114d52d1e2b58b468e4f168471145938e4e188412285390a66164a71bc5750ae628e271ac2330aea094a719c2130579292e2b885750ae6292a4f3c4f913cd38c61d78d9282f712240bd4cd18ace3342573c5a30b422b9a393c71d0e4d336e2b584fd19b538be17683489c5b15c459b49a3934613c427989829347268c27c8aca9b0b0e8c29f8d849c5713f453d4e29830609126c2cd850435389e0be8d3e9c4b05b40c94e238b3e168c5744e218306371270fc5751b51387621488ac9ae735cc2968539166d386e2ec8bd7991a1c4c29e8bd69c3314cc5e54c7d98fa165a70bc18910292b6e5b98aee933313dc4cc4ac191b213dc41848f78316062447b4abb957610942108ac095772b6c2148aba9c2b11046ed499983162662246c58b091a157a709c18b031223fa708c8d308422322707c561135538364228421108535ce2b08d729c170e5c2354e0991121cdc6ed498f89e6263a703c88308422212702c5610b25380e2c885710ae6238a700c1430fa924ee0c1893a9bff13bc279882c9bfb275442f4dfb915e10a44694df9852a31fc6c4871108ca32043294df7919a10a44544df5910a37ce214887e9be3235421488b09bdf2114214883e9bdb10c41d880450082086a17dc4fd05f526662b389989bd713c42778ab29aa713f41a5834d0716354c17d4de98a02354a6f2cde51165182e30585909bcf33042ec4de5884222d258bc4ef162e2e5a688cce51a22376a6f1c4f709bd2e0e5c186ea91e3062c0c488f09bc332a45cb4ddf884610ac4f04ddd86120f1a6edc50b0aee1752645c233191537661858a589baf06146464dd58846109c4604dd381a22d6a1e7cb55079d37460c489009b9f109c42e4dcd8bc21c426e5c2330af611ca66ec28f19b93726266888899d3050c5864b478b1a2d1a535c56514d52f662878ce893ab2f6463f46cb884e211230dc6cb0c3603d24e7c9cf13a93426684895c9b8f062c6e2c233048925f6277897c85f7008400a82fa99cb11fc28584e4958713cc278895094df04ec6ae499994de13ea4bfc99909ee13d44bf4999933213e4561497d89e613c44be42fb85f60bb46724dc3863a08726e0cdbf114610a445a4dbf8856109c4534b698a122da26dec03d00f936de2b98da884931bac37686210c0a36dc1244ca3842207ca5adcb5b194536ee1db8a3c9b73133442449cf8a16273a6dbc53f079936d627884ef158936ce2b289aa9b6313c427788a89b5f0e2c2954dad83122bba6d5c567181136a62b385929b4f0bcc1c383489b4b0e2c2904da389de137a6d0c3a51af9367e2d0847b09de3676654849a97b308cc5ec4baf8b4211ec2778bae944b28943c54589890a16242af4d938b4e364a6cdcd63048e08cc50d4d99846235da6cbccdf0b2d36562cf8b0c83c3019c01180df03c1364e2c2855e83d307a41b64d9187d2037a575c28b15d5363e37c8647172d36362b08563140d1cae2f4872a9b170a443964d3b8bce34ea6c4c2950e59361e09a82b29b0b03341234d8381a2091a387c4ef0e1d36062bc82950bad35fe17d834e9afb168423f8573191535ee66986ae9af3358c66f85d895ef0e2c10481cf00420d3a39bcaf70e6d335666a85d69947164438986750d86328a1e4c53f079135de5ec85969aeb1c4c2cb4d7389be12ac3898cc70f2935c61f78a009adf03443eb4c7d98fa1c4a6b6c3bb0abd35ae06887c49ad315640654d658776032a6b0c4410e6129ee2b48a7a9abf00540cb4d5d8be611d26adc5430b992bae2b48aea8e431c84669838c89d711fc28584ea991f323c63f472d8e5a31fa6acc3171aaf064410e4d558ac215944f94d53845234326a8c7130bb11f3606887cc8ccb0a4c33247178e2e165a512c5631449353625f83e29a8f050c3df4d43811a022c0e7801d022134ee2be836e9a6f12145c9466b852219aa512c5a109de289269acaf70d1d328e1e4853f048d0a262d28288944b)))) (q (q (ReplayFast.packedGroup 6 0xb2e165839c961709ec50e400b96160d9c00583288fd31f4445c80d110911f9e3f387e89e8335bc4274f3d9e7a1eea50cc293052a286279fc42710153cf640781431009248e0638110920f241c478892292ef13d44bb4f3b816a3b2e08180548f4f140c3d34ccb98fe332c63c47a788720c4c76547a59e761e9c21087a49e77109421487ae9e7308d45aa40e98b520254048806700c603a279bc06100ca16ec2df81f89843075c0ea8c209e6b0a8c3644baf8ac62eba728c2351ca10ba669882e89e6706f45c54f318042007c1204f2f8a0229ea659c439062632cc0514b5f89de2d7a77dc873084e21ba381c01f077a1c0c77d827e9e5b22f421388d29e5716b47894f29884e22da793c871084621ba0e1c5a703853c96438842110e53c8e21488729aaf141418c8d56880310040fc4f218912063c0514ee788ae1a0a4ffc2931dce3a624a9c4f517ad03b605c80ec927723740c48818921324244ff818512a51a8e02286a3064123de47b893b13253c7e0c488168a7b14f41224f1d8ad6341278ac4f71e2937862778de08daf117436b4f1b917a03444264ca383122d9a4bfc57b12fd1786119857b033e38a425985e10ce5104e1488c79057a06ec65142f985f2104c1a74f19819a2dfa78bcd1304fd2e362848b8c9e2b062c5eb4a5994b223d2789c18917ad35b66b68022816f0e4405b4f118b0a117c1b74347876e0d1a771c19f1dc5386e2b884f71c353c3e13e82a3178e01cc0a6872e9e1b15b42d484310b992f7e2208bde9e17159c4264f098b8e172c0fb4033806602024a5c971129606244774f07853208e41414f05823e02a43124f038412073a76cc57b033e3b62780c941121a062c47f4a07830606145034eff9dfe26a40c189629dff06240c2894884bf06bc0d5825f19cd0bbe00882ee9dfb08e41424efb826e0442177c01f063d0866010801f05dd081602e81d3043106a646787d1028622220b8c171040a06a2072c03501c9056605981589df3223c46a81430fad3bde1768e3888d70e0c1bb846a8d33011c02482568233140408c40eb84ae03ac02386989deb10bc22582de9a1f08340d74c8b8862349a5ebcbd70a5e343a5ebcbd70b212cc62b38c8a853b158c598852f0a5a3672075c25304ae04a4075427d82920a84039416784fa059c14e87e49cb711ec2f285ff1cb6126a735c28b045239aa5a4c56316912cfe2bc8b3f0ca52b2657a84f515913bce67381ac9de304ac65f437980ca081404e42e986f20ba419442d18176046c08642c785a20b1c2e64ee79dce1a7268dc4311a352b0e561846c9ddf140465a4eed851e2b0a775c2911dc93ba61a8834888df1c7431d871b0c12051423780ab05813b9e30c8ee5846a0a12771c23904a53b860828658847708ec6714edf876e115c1f14edd8b4a08d42394edb8cea169411a847309be107c6c24ed984720a441294eb789de1b9437b8aef1cb735640be81bb03e537962ad826a9bab32cc10e406d804e01b2664c0f31991139627784e49ab313bc72d4cdb8b4e336a5cbcdd51bc9288e2838d5883eb13bc5cb40a38a06288a038c13900e100a60518028814302840fa49ed885e27b26c6c59f1d6d1aae2b38d8c86cf011c355436586ce171c1b24de38ac6378a76bc5eb089e11d276ac4250955038665d80e09da7114c23a472f8a361cba768c34304fd080e22886d6816f080c05b4ecf854e0a9404e4e519ca23a62110c1fb03f208840e74ecd8882194a765c06100ce0daa764c06300ce0a02763cabd06c535b67448d6c93630a4c4d84ec58126008a3f3c2930fcd3b0e09c82b29d8306ac130434b86960092628c48918a1391e2c68e469d7f3a342954ddf83f207ec11181ce99ab0a4c66a838c975706f40ef49ed88921d024efcddf13da10944ef44e7837a3a445d584e69d7b08d41174ebb86260db275cc18707193ade2d285a114fd0ece18883b304353a5e27c84f314c5335e2998cd69b87074c3574c6f85263a5a628c4fd1b852e2e6378b8b18a12c3627c839708522c32753c0671d4d3ad62d48eb4845f0a4c14240898112024c1174eb59d122e761db8b9c81d303a416b4eb385f60d22756c09b1d593ac60de82829d5f084c0dc4d17812e345a756c08f045d3aae17d834e8d5300ac3544ea9826a3212390c1bd0e411c1e00e87069d4f0bb40114dc3802600846e14ea5845207ea751ce8d1a193a862fa822903e60f6416e4a0f941e256a1a3c2f9068d19de33b8244880b18643868405050935562b38d549d073a0c50e8e9f841606aa74ec20f0a413a6e2bc8a2e9d330a4c15f4e979c662bec1c64e959c720a02749cdaf06952496492893d072e24aa2c5c58b1cfb3a242af49d19cfa2742674c42919d13a460c1838c9d1f023404582b294d713cc5354a0f937e06f45074d6d8b1a35b26d0c5611b413a2611e8e889d1b023404785209d1708d46bec5611af93a2611f80229d0f08340d54cef99de009252dc14308e310a423849d194b60a645164471872e11c24e7c9cf13a117ee27885fa9d0b16341dd823f0abd3a0e2c682669d0308d46bb42898ace0a2273fc29305051fce14887f285df09041774e7d852a0a4c5104e7b87720bf26bdc38d052635ea73cc235046628625b3cb670bb139de0cf8cbc9943149c0f946ff877a0d221a0cca10dfe0d046534e758612378270dc18b1c35) (q (ReplayFast.packedGroup 6 0x166c59a4aa38ac611e427a8ca91721039e2b680e694af17cc21b847494a325647024a3b80ee0d0212ec28b0bea09721b5c4330a060d14187836a945f11fc28584b293fb158c2b28aa293ef3c0c0f846d380ba353a021c0430da5160679882f481c3010c1eb80e084cb16041378787054613441328261047a3a1a4d5c3d701c5002613282670416002205bc0b706dd26362ba8e04927306243f649358b4a08e438647f388ae10cc5ca47ef848608bc05d808688cb1cc42328bb8810f1abc117808716051fb62b384c709f61794310853d09351f461498e4b0bb21cc438e84650fa11f9e14987af0e611f4631d8e988e172cfc39a873b0cea186431d870b1ac51ebe21e84650e8204144ff477f8af20a5411985670b3e137c27d861119a21a0434e8633088228bc385ce99017e08ba1e4c4270ace0f22368c195032e140452346bd8852382a35ac0d111011ace1c6824b01a221ba356c6ad09de1f4a356c7bb031213443e88aef0dda18841c687c28d4b13bc73a468b8ad6288c75a451f872a110c6f342db9d9e18f439742d98a3e0dea05bc5ed05b60b6405b837c87030e241c046898222045409b827e80d301a40ea8b8a80ff02bc03f466f86da10cc1a783648cdb1a2c1b7464f8516140478646239e2e2ce2300c03b00f91776218872711ce0f9c4748561087222c4278841f135516762c28e628a83274452844c183121304125413982720dfa264c189098b08d469f40e78be6039a257c4ef16910c5618a8cf6888f14d46464379893a111c2b98ad906fe127449a849d0ae62b6426284af09da15d424e8a3b088e0aac3d783790ade13dc4c685e90dae1ccc29544c5893a27dc24e857315b23c4c257c4cd15ad127622383790cb9111e2b885330a5e2b742578ae113fa24e40c482450cf2179424e8447154d13065b9849c895f15c42b984cd15c90de61bc85710ae62b9457484cd0ae227f45708571127213bc29981891ca9111e18483e5159d0f4e28381f103f6172c57b836887430db41b4838185da0d3a1bcc5730a3223121b3c45f14790cae00f8d0285f3034442242f791660ba6068884285cb130455e425d84520b6212dc3b10ae2086c17f8b16843f0774092824483fb141410e41a5814e19b2043c0870219068e0de8f0682eb083c58c41738fce1fb414a82990fdd057e05486d081fb0f4c18d40ef813a006c197400999ce06aa001c003180600245fd8d0b002a3d12004c00318063cec5f98bff01de2e8c5f58be7023a011c1b980fd01e22f246a58bf917da0cc40af8d331a62087c12e8bef036200220afc05d0efe2fc40d881a481fb2e8c5f58be717fe03bc1b9811d01fa3d1c00540fd97ce2ffc1b98ba317d6047407780071e8e0ca2001cf3b17e6000c5fd8bff02be2fbc59780fc80072ffc1bb850901de2e8c5f58be7023a2fd40b98bef02ea017402f805b17e22ff45f48abd095a000c0028bf707be093417c417582ea2ffc077837717ce011c5d18beb023a18942ce8bf508ce15041a881fd03462ff20fecbff162a040c5e4417396022bfc26081fd04b605cc17b8e470359057e52b815e84bb0dcc198868882bf2e8c5f582e917fa0dcc3a280551792014c10f8bf3011e2fe400a8d3106621af47748e6681fb2fec07e86a502be2fb207ec0fd0cde34c452b821f86e601545e48053011a2fe4009833105ca06ac256832a81fb2e8c5f5821f01fa0ae45fb8bf504ba30ca196c2eb1a150be657e870b0bda2e8215dc23f1ac9081626284c90abd06965f784bd1651068e64a83f9088d0026077804917462fac5e48bf900120cc4600877f0741057e5f7815f17f6068c3278d190d5a0e04257804917462fac196800717fe03bc63b862280132e8c5f582e917fa0e2403381a500122fcc05a8bd30a4e2fbc2578c02801312b410286a517da06c45fa8bef02060154029808d001108165d18beb18ee2c7c2568ba317d60ba45fe837301de012c5808aff040a0d9c5f882bb180612bc5948bee857702341c48e8d05f2177409442058712019c1b980ef0096069404e837917de12bc60186b504122fdc5f882bb04090de60d2837917e201740e98e5e86cf01740e9866c86530d9c19440ef815203ba127c3310d6506960458ecb17e904a60bc81ce81df2e8c5f54009802606aa002c129008e093c0018d330c02352400481a48007000c00280ee82eb0f7c600417382e605d45808aff0fe50e861ba83a083fb13040fe832e86e302d404e411f823e18fa174cf470152012c1b8805f05d231dc6994f3b9e762fd27a3c33117f200e47a2ca5700a530d60088c9c81f7074c07d4c33820609c2597c1b1163f2fb4352c6a517e9295e0818bf49493177c74e439d8b420e724c1c4f709ea260a514ca4915260a4453c47f78fee28a414c8a568fef0a541498a1a8fe70f841ee855e8fdb1f9c3f987f68fcf1f9c3f64b1198fe29223fccf410ff128767448a1c94db1ef441380d1103518f62f48f10873b168c2d28a6c81cb2c5461940a1814230d41ab8bfe81430d641a98bfc809b08a47a2804d17462d8a026c39d0ada03941148569009a09341398b1f03a218f45888b2f0142185e30b8631199118f6115863c9e8b15a47a1404d845215a40ae804d1e87040c13d404d873a15b40e88b11165e013458f80e581f203921a6c3491c720d3404c811105bd0e76008822b00a1) (ReplayFast.packedGroup 6 0xdb21b5c2ef0892069c26983f702060daa315c88f1c12222a1b5c2ef09a6172c22c81730b1a0edc2e285b70c56248c11e823f16720dac01c8ea686d7156c177843d02e609c41a683b70b963b2414585c50b6e16fc2e4821d02fa07bc0c88e8906d619c44e289b313d62fcc4f446719b3222ba315cb4700110bbe3158173076e172c13f8a3d05de0b9413041279096165c38987110e3a19d430c8c810c76091c1228879024e06244a346699a6a3af2102c5c50b6e0814135462b8206166c31542ef82e60edc2e58741147a09fc2e285b7026a248c3344271876e172c2e285bf08ae3b9c5f8827f07160bba0b9c28b0b9616fc0b98457146e349a0b9c1a7051605cc33882710c6f0a4454542718b9616fc3fb813b04e218ce224847484e3069c13888b5034e19c43fb8271117e0a2c0b981430f9221641f78579117909c63fb82710516069c0b985ad07f218cc77c83ef046a23a44338b5b167a31fc05f8ae88c671fdc13886710516069c0b983b707f2172c3198143028a04fc31b8ee5020a0b7c21e835f0f820fbc39888648c6f074414581a702e609c411a86710d1e359c31b87c107de176443246378c321a743478649198e371474d8cbd048e0af465f81b10dbd18ce11a83f910ba0d7c21e81210e820414775868f0c66331c324873b048e3a6c6c080f3070618da3fbc28b034e05cc13886710b5a0edc1fc85cb057e1a7435086190c123b9408289ed05be10f423688d506be2172138c8370516069c0b982710af2213a138c27107de2132138c27107d62132138c28b02ae069c0718671051605cc15782910f7e09c435845798af20a642e587310b2210f438987410c323b82338c28b034e05cc1db85cb0ce20a2c42987f707d625ba3fbc1a70fee0a2c0b982af02ae223c145829901c609c435887c4934b2a4c2778a968fef0fbc3fb896f851622323fbc28b034e05cc2e583b70ce3214c2ba85910e261c44447861919020a6432c8a170ca505ce0b9886884a3166c60e41738b5a094441c85ad02e60fbc437867116b61fdc540467190a219c443c47f78fee08cc2bc8b3710f51fde50a8b5b144105ce07186f3192e05ca385c14310e505ce0ab82af183a30a477c817302862862128c2af07d60fb413a8251134a285451086898de62d6a128c83901c608cc3798c1b1852094414a868915011bce43780d10f8519c6119887d0eaa21cc43d8753052a2cf432a87311b1204ac664850f028a19c21afc29104721c2c4b741e5876e2b1c22b8ee717f22fc20d3c3e703ca1bcc2e583b70b8a16fc1af81a708ae2fc4177c4c31479069e145835f0fee16dc2e285cb03ca0d14177858d076e3b2458a8beb062a008c7448a1d04ce032c0d38d8697bb0814133496992d2282c1304b1597ee13523fbc3e90c570a2c13d435f851609cc14585bf162a0abc5fb835f0c5603c41f281571a8a1ac2315c7f709de212c31588e7102a328c43c435f83ca0d341f4835e8c57274457c435f8b920a2c2df8b1517ba35141e083b719ee0f941af81570c552f761f4839319712c5622b8c8b146f16141b78793826a19b2358cc29188e03cc61e462b855e05cc6148c47187a304c05c862a85df16341db823d19ce099a0f2cbf7076e172c3c980cd04360bbc5fb83e717ba2fdc2e583b70f26033410d82ed0d622c540f281f1161e0edc764845508b21cca0f2c5cb076e1e4c066821b0b7e0bb42e481e51c720edc066821b07c60cb42954793946e0f7c6d38792946f172c1a68be907ce22bc51b83e9076e28f45fd821b0c460cac71c4bfb8b962fdc1db8bfb05df0bbc1404bfb869a2fa41f388af146e0edc77b8a3c946f20fc43682351af22cdc2ba8a3697ef0fa45fb831900a52fde2e583b717d6086a57fcaff11a10d362e5834d076e2fdc10d83e917912fde1a68beb87d235121a6cbeb09a62fd45f584f10516172c2e285c9069a13343f78bfb17fa05f42528bf697fb08742a7859717261c4421e84571902222c5ed88e697f713c443c4bf9976209fa3f7c4f111c90d361a883b70b9632ec14082ed0699049e11a8293045e1a6c5ed81270fdd2fde4ea8d77046208d45b9885097eb13c44254bf385261cc25f8c3b708ae349c2c2836f1b262fbe09a892297db26dc4e58bdb14052fae27a8a2989e223623fbc7f71451285e0828a1697d30edc22b85850f262c3e6d383e2825315442a585570aba04a24e0c45d161d1a2659b89c085031a241404be7818e04525e9c2990ca52b5e27a8ad6945f15dc5174bcf82862bf2381c4271bb90d161a28702975713cc5d5464f8bea193a127c373049d1276231849c839b02d40e64bb381f2347208cc229023109f6136827c969314045a44b2f886e2cba3c9c4310f251b5e2c286d6880b16942024ba58a023a82110c28b04412e862808dde973b13bc72a45938ace164a5cac4f31cad2e461528e4e96e716a45ce4b4985163a9259fc4ef1b1d17ee21185fa891b08f42464b2f8bee2eca31bc637197d05ae0ca819702d63c2258fc0af0e012c661af86f4829305240394b15807e0bb41af831e9603082c0d74aff8fa6050c4454a5988520c2c52c4afd9d3215162a285d895df388c7024ae98e26186477e40b78bda02da572c57b1dc52b7628c8786836f067c0db45359c0a164429a8ba4838710dc0e14ad9890a028a56bc42b1bb12b3e2b58bce954f))) (q (ReplayFast.packedGroup 6 0x32c4f68105021e172c1f284490b8a07845bf887c83c3176471686690e2614fc118823310de21ac36183cb10a20c242c68b731a6e21d2093c7d70f7e19a43e1410f810e172c06583e507da27b4224828b04e20edc474810f0b1a28f45c9827b024d04be78d87d4824f19ac491808b00a9043e07182af04ea27443ea86b1186a04ba065c28b010e049c065858d021e07842cf822f04fe0f243e88851052a119470f427f83c20a2c09380870196163408788690af2214a117c1e10516049c04380cb0b1a043c439857910b90786145827111aa0a2c138888f05160fe4093808704e2032c2b7858d021e078431b887c83c3213c447887d10ce169411a8e1f165a251c39680bf1679043e13888e911a6172c426888d07f2078443d877f10c9032e043828b04e2049c065810f11d209c446a887d117e16942138db2821f032c2e58087051609c4093810f07d215841db88d5109e21f444787d71142169467488b111ce2dfc066821b17c60bfc60788dc821f09c447440cb84fe021c145810f019622320f0c87b109a0d7c43240cb845e172c04381270b8a16dc43d83b705be10f47858b391d920fe41f482d11bf60d144698293066a21343ea88e5046a0d7c7298d1110ca03344708315091a078474480ca85a3167c4698e01170d08be2e583b705be0a2c0938087087a0fe46aa859f1e5a21ec446822f052638ec308853111a6016c26f86d9170e11ac09f81450eea22f4591896b176a0b42087c28b024e043c172834d1c950b96087828b10d20b9408785cb076e09fc59c828b04e2049c1c380cd04360bb47258df3062a172c1db82df087a3b242e2857910a63a2475a862b0196122a1c3c10f051635e441d42e5821e0a2c442410f8b960edc13f82df087a0a2c138810f05ca1cdc5f642e5821e049c14bc7d11071043e2e583b704fe0b7c21e808705160fe41728387084e1f9c43787530eaa21e42ec8ceb0e6211bc287829716460fa45da81570f86043c0a1827b18810e1e2e583b704fe0b7c21e8bf310e50b960938e4a84ff049c082827f087a344c17283871c960a2c2e58459108a21cc4428bdb0d1a3af222cc571076e10a422c887f069a086c5f182ff110e2c5c4454459884e116441c8841179e0fa43df4459885215c41db87e71df621b410d8be305fe21d458b8878870f0b942e285b7076e09fc22c89230abe11dc689828b04e2049c2e583871be2235421388bf04362f8c17f8be511b90e1e145827110fa0b9409382f38b4a383a172c087051609c4474827f087a0414043828b024e0b92117c2930b3e1c8c3088d410a6608ba172c2e507d221ec446884d13fe380446942e58b3e355479684df0e461cd46a0887b111a0a4c66b822e84ff15041db85cb04fe0f8c1798387020a0a2c13881271d9217142db8b93097e12dc17282311d121ebc2cb87130cea25a412380cd0d16392c49f8669069a0c546d3493f9df63c8c18a886c8d170a2c138887d019a0a2c1388127076e172c76485a51c1e37c4345831511ba3c4c79f893e92d3186442783c9136e08bc4e547af851609c40828087024e25a442687af11d125a6043828b17aa3cb23d7c59f0ace1c8c6a0888d1d7a21ea335c5c50b6e2f72172c2f3070e0b9425f8bef04c1150614582710b9604140438b93099a1504426866b1406269c2bc89b68cd70a2c138884f024e0a2c1e44541851609c46c68087024e159c2a0866b11b51dfe3d7877e8cd719ac4a38c088cd729c4546866915d915061388d8d0a82234c4b48a75152219ac52249699cf2172c7258571166e03344b48efb04b629ca4b4c6690af2289a2a0c27107f2172c2a0894710f6219444688e90f5e0d7a4a3c9470aea1644389861912d221f4775888e92d319646fc8868928f2144433866910a5150639184ab1a82359c2cb894714421504772494790f619647758a988f270a4477e43c990721f4441d42718b9616fc22b8d270b0a09c2043c28b0b9616fc2bf83eb010e115c693827186de09c43c940878dbe049c145808710720a2c09386df010e0f9c43e887310de167c1e483ef0f85021e2d283e7010e21044b4869d07de251a043c3e707f20fbc2b385a5010e228c44088b5112633a43e44087846a159c2d28dbf02de1c8c27d8cd112de32046a0863b019e1fa40688d6f0aee1f1414986110bae1a6c74c81210a16021a4b7c2350aca05bc27d8cd10c7603446b784cf0f8a2e9c74c81891e79251e3df884f108a251c41d49698aca1b2c26f4947852633623fbc34d05263bea3a0c55b00111b7e1f786de8ce3248c662811086d708d40c48b9c869b2204213888485df13640e0417385ea12fa093c12706d605cc1f781a791ca13bc46d41738b960d34177845908aa11240b982710b1a069c1db8ec907ee1ccc14585cb068a3b242e285b70b92166c26880090ce23a2236fc5cb0b92162e1c98bc906d90d36093817304e216341a683b7115e0fbc268828b0b8a16dc2cd8009047a01540468e8f1d81049e093836b03cb163c26a412786d6172c177843d02e609c42c6834d07f20a2c2e285bf03ca162c2ad81270e620a3c25c826a824f269446e84ef1096049c11a8a7e83cb21fc36f8bf303ca13bc56546df90ea13bc531458b8b960d1414581a70b1e0bbc22483f708b211540b98271076e3b242e285b70b92040c2c587330ce325a403c81f1008a) (q (ReplayFast.packedGroup 6 0x18642ca84110c9a10f41b7828f050e137442540d981a6036441b41618b6e172c04380cb019a0364069816102c508162c68be70226026409b8a3d026a08141974163875e172c10d82ff1c1a212c42385611bc105861d7821b07660c6441b874f0381034e06c80cd010e0a2c2e585b701a605840b183af04360ecc18c875910a607061d78e89173e2d1c3ce81270226026409b832f1479058e14580d311020a2c04380d311060e940b080ed046a058c0be85970e261b0c67882ff03fa12144458d7d1111058e74080ec82c3034c076828b110e20140c48e80821b050c11d40fb8db21a740a1823719b1034e0768235010e07040b080cf01a603ec57e8bf3088619a4129813f028a016c08687631a4503ee45088cb074a03ec46e83a50b2e35dc389817d0d8633c417f81fd090a239c6be88e281f7183438140d382c2021c06580cd01f60fa45cb80ed046a169406c80d310b622542cb8d771c1e1c4c0be86e502c609d413fc8c30312203213ac087118e021c46287670b0a17142db8d7d09e20e8c45286d704ea0c3c18b832f1d120d9c2af8113024e1e7213ac0870b9617240fe8d7f06c5058e4638b99099a230a069c16101a6033c04380cb019a03ec1f48b9701da08d42d280d9074a165c6bb8e0f0e2605f430c86c30b2a1e1467882ff092e09d4180830502c609fc141848503f90a0e46c837f0e3e0a3c21e828309ba102a0b1c59702fa1c4c2b081d10ae635f4386847702c607f43b58415083909fe04385cb0b9221843b888d7115607f42ac848709123b1c1b6836700f2044c093802284eb22640fe889d090a35f444d4161838203ec1f480ed010e22cc1298161117d094e2208bf282c307042cb871b0c121c4c30c80ed046a35dc016817d0e22021c06580fb07d22e5c2d28e0f01b221642c6875f11261d7445980f103a208ec09f814504a60a3c77282830176058406b86270cae101c31f82ef067210fc1ca83270709094e2c68761010e032c5cb85bf06de3c445e3843d08ba382c399872f1146090e03b83d28477165c38d86090b7e2ee411bceed08d907ae3048ac2838303ec1f480cb116a032c07d83e9010e2e5c07682350b4a23041d285971c1e1c4c3618cf11aee0bfc0be8497119a07f446884851afa233a07dc0cd0b1e032c1fb85cb075e2f2410d40ed819621cc04380cb1e4a0a2c43480ed07d203642df87c3028621c4428858d01f611b411d86db0dc221dc6b3863b0bb2336443e828f0a322f1a07dc43d088221f41b7828f177103b641c886b10de021c43883a50ea61d54065887301a6033c06c86f301e2172c79285c90b2e1c4c36183c70e060bfc182830110ea1334436887710f235f411b8243082a102432d862f01da0db40e881eb03da1f9461b40d981f6036404380cb1e4a21c441c89e70b460e944ea8e1f05fe125c598817d10ea11dc0fe40fb85160364434808701963c9412685bf10e621bc1f487c318fe050c38d872d1b121824147887d08da161478880fa828f11fc4bf40fb887a19b206cc0cb010e0a2c06c8e070b4a15d407d888310760e944ea8e1f166216440be849308ee1c4c44386c315c607f207dc28b01b222042e5828b0196036404383af111603342ba8e070b4a381427784f11102221c51f887e81b308e42ba81d1052209d463f872d167a1c4c388871d01e602e408e8cc90c32165433f863b0c5e18d43188c791dfa094c15e8d390c52181c322805d017e05940538ce10382051c19d842108160e9407d89d501b109d6148823918fe1cb459e87130e3a03cc09080b91992186431d863118f23bf415e864500ba02fc0538ce1087e051a138c6210e3a31fa0f0c4d30f9e1ab43df41bf8a8a0afa0a0cf41117d049e2ad8d6881970fb4065410f8ba2042631b888f0532214a065c463010e07441f583e51aaa032c08785cf03c209c42b8859102821c4c38e87cb0f921f0c39f873d0f8e049c30c86c30c7608bc67880d3046a0a4c5b38afd0d36042418080a7037d09c6464812f117a08bc43d41418ae2164438986750d660504793868910dd05062b885910e26186433a82350526358c3348afd17e60a0c06882f7020e050422283fb02c21d742028dab09b61b4a0f0c843109a210441c883d0ae22bf45f98591027610f438986c319e20c1452b883e827b0afc34e869f0cea359c3ca410f81960f941f580870b9616fc0878843109e21344208585089e0dbc09e86cd0ae61c7c424413d827a0a3c13a410f87d6032c1f280870b9616fc0f088bf10de22f42c2844f06de0a3c138810f0b2209d638e863b057e04ec23a410f8ae6043a138cb2d0ae61c7c45c41e188c6078446487cb10e20de41748b2c83c3108c0f0868910f5078611781e1025d08be5a98b5c83c308d4211846316b635bc06980d1019e1614227836f0e7e1cf43e3828f027a1c4c38e86750d8618ec1228cf1057e0af418080a70c3206fe1428283020e0584289413d99c6043e38f87e881970f941f580870516220c440888d10761f142118dd2810f0a2c043827101960f94087813d111e2234434883b0f8a08d435a8e2c827b0fb4065410f81960fb41f289ed020a118c145827107f2043c0df8127027a1bcc0688669117d06fe08780cb07da27b40828463051609c41fc812703c204f642788390e9a1d2c1498bf315fa19541c1813d028206fa0f0c28b04e2) (ReplayFast.packedGroup 6 0xefe2048162826b04d408883bf0ce1102e2258ef50dfe0b5a177c16305de10cc204c45708150bbe4498163080e107444c84570e3e0bba1b3cda703cd0bbe1af89fd081212ac6b382ef13fa0d9c6f08aac85df338c54e82ef155110fe27b8976883b058c20ac44b085e102e38f8338881313d42778a9e880f10ac44843cb8dce0b5a1e4c50719690ef622b8b4e8767141c57542ef88560c2c177852f0a622e0c67f438795ae23d20b1c893070e225441e83ef02c50e865b084ff0bd2114c399852b14761cba1c3c38711250e56277889c840f073c781820706f90e1e44c8387084622521c3c89d09de0d7c707889e850b0cdc14243858ae638121b3caa515422aaa1afc5a111390cee2258b06867316145c9415b89fe056a194c4ff03f90c9e2188a54860311245c942f78b463b52177c4f514b10bae2f9852a85d313c470742e58ae615d448942db840e04a212bc64b04ad0b46155863c855f0b6c767859c850b07d4141ca8909c909d679488cc84a723dc48441d383a6301a005c02f03f5001e0058007065109461bb8516848f31ec10d42439c8e35b211dc5a90abe0efc1de8022832f00dc0cb422f807a065a102c429101d043e1c583488213043c084887c82eb172c04182e1029a05d20fec56d0d6d07be63f8c831b0107ae6e8890f030a06244ae41c18bd214aa0d3c42b1125058645e842b115d049e6108002822b0da4680836281b3036456284f91335036627b84f51301032e4d0899b09e62bd2043c18915b62f42042c32b0f0100be2e585b7010e032c01780d9022a05840938e1111a621ec2d28235010a22f40f581a70382050c1f487d4838303346b186750d3a19ec30488d31c2216fc72882bf11d20a3c2c28ac2834f069c1f487d50286227c1d7821b0ef221ec5f183b3063222bc0e0847110ca1b84148863b19b107ae469856709c618240f588db113e334406683e917c61f5452d88ae83d7159c255864711c2386423c83af0fd6086a042c127005e21ec2d280cb010e384408a81eb010a236c49c8816810b07ac093802f10f6169406580871c220454042817d02dd0216093802f010a22bc04388c90196234c47285fb113d021608a8567024e00bc065887b0b4a021c70881eb09561b1404241eb824e00bc04388c9074a045443d82350b4a036447085670b9617142db85bf03d605f40f7838d0ce6239423f84f108e622bc2bb88e90dae04320f5c127005e08ec46d82050c0a08bc042c1eb019a00bc09380d911c2021c464877910f6032c4698161022a172c2e48cf105fe07f440b836d00f202143ce80d310c908ee1028605010e049c01788c9074a032c4698703113d081634386a10e7219ec3498115024e00bc43d823502c2036447088171db20914432817d040a08be3f788ae840b049c01780cb11a6163408a8161010e23243bc887b0b7e081447486d7045e0a3c15482ab0d5e027439981bb00ee07c2117c6d71e220df439982430e5d07ae093802f10f604540f5867b1ac507ae0178087024e23243028b5c82c708ec3e3408585220e9411985a30ace15ec76c819f0d021a1430786490cea186438685fd0e761a7c6e282471d721e1463c8483090211fc76682bd019e2c0c32d8661082a16bc042804b0a2a12d2093c3ef045e07ac04380cb0b7e0f9c5cb857f02c20454128812710de1f240b186751ac61acc0c481e189a62e9a0b1c1430d3a03ec0b14127822a05840f5822f04a60782069c0d3024d094e0a18cc101a2186a128c8030f763ce4405423b96aa08d4435422f82c207ac04380cb07ce045414583ef045d08de26988c2845f22cc0ab80e30f96050c068825083d7021c065811511820f9c43988b5045e0fbc3e64161810e0a2c441828b005e058444683e711010586017828b111a0a2c08a886907de35ac11741378b4616944da4115826e032c0438e0d07ce20f4420856509a6211c352884a8227134c42340c9822a044c064801f01320cbc1f1413d8ac6378209bc02f109904362e585c90741041e09b811281b3021c06c802f09a2232206cc02f019604f4268802f0516041c086816110f61de43ea889f07d222f41d281eb0d3a1cd410280d911d108162df85c908820a4c34d8b690bb507ae3618703099a236a0b0c14302c20afc147837f09a221ec74c88e882c721bc74c88be82c31084350860914be11b421e871f09a223a209ec4d111a50436017810d09a22132086c02f09a221940178817099a236c5af88e4820f134444640ed8b0a0bac4e0832e805f03b40178b7f019621cc04380cb1e4a03b4017810716b621ba083c28b10d2021c06580ed005e16fc4388f25020e1c2c1f487c2820f04f41478107166e091c2b785710cf607ac43e41078a6608cc2c888510e361634304846d14be10f41b7887c81db021c42180cb108a20e4145883b1c1a094c427858501da04343df40ed9aea00bc04388430d862d741f4884081b316fc2e485190e3e0dfc36b852b08be0aa469240d582623c42017c1610196163c01783f681a70454064801f040900be0698161010e210c42080f10196034c06c858d010e383414580ed0b9617241d2883b0e9a20f4422874b04a6165c427871302c608ec36185950176041c0a28cf105fe00bc18280d5107e189c11b8e4d081508de21f863e82c7034c06580d90b1a021c70680ed0b4a16fc70785970e26))))) (q (q (q (ReplayFast.packedGroup 6 0xf943dd8d8310150afe2ba85910e2619d441d84fd057e0b0601780e6857f2dbc0d4cd6b0d6a1fd20b8c5750b221c7431d87190bfa1c4c0b883bf081206a43798799057e36242668957051e257423f83fd12fd06a60ab85750b221c7431d87130cea163c13c8dc5099a06a416081b1188a06b400980528813163c2b08f3d07ee1ffc33a85a11b8a2dbc0be80cd1966201c4078809161a1ff21dfc5750b221c4c33a88051076388441041719a96163c1fb84cd02ae13f42ba85910e3a18ec2c78279077e18f420486f3005e0b040b88c428813055c2ba85910e3a18ec38986750b1e09e46e281a9005e197a0d4c5750b221c642fe81a908fe07bc0cf897f1df2102432b465f858205c610881b103e605c4622463d8aea164438e863b1e7a00bc1608211072607ea1dfc83b0aea1644389867516de033465982e99bea1684174887e857b34b4687852a8417084429383bf057906be0d78d0f04161672073c4351792039a25bc501011a08ac09481f2817b15d42c887130cea02f425b8ba716de211a25bc8470aea1644389867516de03341d7863d062a014a20cc4b715a102f620c80bd0b1e15d42c887130dca321c0fa82ff0cbe0fdc27785a1131a1acc1c9815a8cbf0624173c2e7101500c62ba85910e261b9464381f50dee13bc388867f0c3219d42d08da91b8e0b9c01844198aea164438986e5110e321c41d81891009105e2d08e0e87ff23c448381851299039e07385551a8a086a1fec5090b3902fe05f8254870f0e1c46c43c3913a1f4c4688a5b11590eb66f7898c85cf13bc63f87110b4215d411983c31b5102f61d785750b221c6c31c87130cea1b942d084ef03ea263417f8445083e0f9410d86f3019a03d43df40318062297423d85a10aea08cc5b7818116621a6417380bd0832105c32f83ad07fa0ffc38787930fc918f62d085751b620f9431e473d9bde137a22ec45f08b91ce627c842b060a192a1e2c3c51af911164c6841f08891ade74b8972892b1adc452444593aa0bfc24a84448c3f09b430f44c38e72130a226c42f089910fe27f843e8e77159c76e43a188960e8208fc52d023d194e2a886528e7316144e0434588660d12155c5eb05551cde2db85b31bbd1cd62b38eda8e53168439447258ac23c2a385c4271c09187e2fa8f0e895f0a2c5d244998d0e187a223c5a1095d047e2d5844680d3084403440a7814e047a0afc12102bd11f62b38dca82df16940b74303860611f424c4703910e1f3c0a188cc8dff21740a187c08de7351c42244498b2e1c4c33a86e50b4211ec22481f4870f22b41c388ba8a8b140407340c38a820d2404c80c30a89194e2ae86531de91bc617f81f48787158423d8b17078611ca373cd8d1c1d1b8621088c28db72164211885a8d9b231c21288ac8b7716ec2df81f283df142c0f746cb819a0c9a364c8b9084e233a35bc421114d15fe2bf88b88d672104215883e8d6322ec21588ac8d07117c341460f8516140430781188d5b16942d0891a8d43202427888148d3f215c27888628d3b38fc4f7842b13c51a4e45f842b11611a36440842b10fd1a2e6e78858840b08144044689916e10ac454444d82961132343cdff15811a1642b842910b919b670e88d08cd7167c2d08a4e8cd3216421588568c5718ac40546478c8e3cfc4964635885e153c31a4661815e07da31bc2950c6e1cc232dc50703f9194e22586528caf2cec71a465397de3482326c60908e1192e29b8aee8c931b242278b2f1d9d14de29b83c68c8f109c4074645884e235231fc60f03e518f66fb8e048c6f31fc38e863b03de0e0c6c48e730242069231ac55908962fe419d46279652189a318c6cb10810aa6154851d1cc118ae21588088c4f06ac0ff81f28c47060c5b342cd8ae6267a161c2c30599113622684748c37208c27c88908c2320bc27c88aa8c1f36f40fb460d9d122e7a303c1ff04bd176e2ad8e828557161c155845306dd17462ec871d0c761c4c30c829316ce370c34d457f885622aa082c105163515e621785cc880f1694203456f9a0a308a2b2c3af07c5151668d83890a830ec421886228a6300bc0fc422f83e608bc0fb4517809a345a28ac2f71165144e2b884210882261a287cb4f07221e1a26ec423118512fe1c68afb0d3512de21484271565125e2cf8cf2880f168453b42a1854202720d3c407034e2a6a249c2331c4d122e33f8e3489073b3452f828f027639aa228c4ef1cb5110e14c8c811a82194c21e8efd020a346a20ec5f7170902160428e38826b04d41f3841d113d10fe116852a883b22641ca843f083a226409a8443107a3c5441144438c9e225220ec443087e0a8c20e444388a2110c44c835f10aa208c44b883d08422662228c43f026a15b4777841f06be263442a443f913e17a409a85a7113211442768483091610fa241c5a70bd213d42768483112111462498898874311441d04493907a3c4c403448b851a07f2241c02f03f912062c2872488df06f46ac446d912e10a4448446588ae0ce222ec45d01390d5e1ab835388ca0d541a98c1488cb31c41ac8c1686af306463a835718e50b662c2845d05b111667548f111909112617f84459b0a2cc2221c3e5026910761bf84d4855f1b5c15744098a120efe147859c85df1bc44bf4163871e0f8a09ac16305de15f42b485a7077e10cc1db84571a761c7c09a8b0f03cd) (q (ReplayFast.packedGroup 6 0xd1421980e900450f362d28a78879713f410e43ad95a20c1455f43ab860e0c2455840af815e0d92072c4a909a902a62ba870a800b02a400240a18142039461843a789fa122410e43a182a21cba0aac08d012e05521c3ce4b12650a0e1418c868677140c0fe42fd8ab60bf2174c42311910b8e2b186a4857f3a7c13342918f3a183212acdcd0b2108e61d08d5c837f10a421288c0836f106445141b1904a1094414417f90da1094438401f8556161c217844b06760f2c1c583490816007c08841719086108c4204163901a108c40541098dca1bdc0fa8e4509c9036e26e88b6817b161c732402d817a00b443140bd81b60fb405e40dd9e2a207206dc1710212058c016868b005a02f418980db02fa2174210883710b61b2c63e40db8f4e32cc05180db01ba1e720b8c02d036d04262d081091c1e00b4279881c821300b441b802d02c60eb40b8802f0b2e1c4442c8109099a218423f88510ae61cea084c3a510b610cc2668cdb10c2219c28581090ca905c601685a1057e383a0b1c02d0d0a00b42d0869f1c1d00c645d842711a100b6018802d109615d42c887130cea03064188e21102902fe78a8830805b15d401882390b221c4433f87130c32212c4ea817d04662cdc016816302e2141c45d88790b4a0a443c98d8b018202fa0b8c2330aea2cdc0d889d482c700c446c85750b221c4c33a884b01d703d440a40cf8b4a2632016c1bf006208e42ba85910e2619d442583ad0b5609542828b6f13aa00b40be82330e2219fc05e80f10ee622ec06080cf099a231c40a88df02e205fc0cf8e77076e0a3c07588e70b3a0b8c2c2845702c506fe01883ad0d6222b401881bf1175095601880bd0aea0fa41c342478a760f3211cc031111506fe2ba85910e261b0c018884b1c3e192c182835e830f32cc1898f210322091a060c3a513ce2cc417f8477043900c622480bd01e20fa401883ed030e209c41585750b221c4433f87130b421c2c060881e830f15d42c887130c3216842798c991df62632060c61905221e4c6c5811b018100c605e82e9089200c40c383a703a203c411c802f09fe0fb42ba85910e3a18ec3898619108a06fc43942398aea168438585910e2219fc389867502121cb409f80c110721d543a9887d02e218da060c6190aea08e43c984db04aa03041d28640874f00bc27f85750b42133466d841f086638142ba85910e3a18ec3898619074e104c26d817d074a275442143a7907221dc43882331b4106fe32f89d480cb019403081f8830f0fa407881870aea164438e863b0e2219fc64087130cea1d7c42088bf16de0a5473981bf1b022f6474d4187805e0fa407884cd19b610cc2ba85910e2219fc3af88411172202c459823313aa35f40bf8187033e0eac1d34031889202f424583ed0aea16841f480311bfe3812245c0bd07da02f4174844909fe00bc2ba85910e3a18ec38986190b420fa40188e0509de21d4209817d13aa211a018c631006209d2224c0bd08920fa41f6834d0b42208423ec4f31c1d112605e83ed089202f42ba85150916223c2c8847d0bad122e1f48575099a122c2c885d78e3217f46e481471009122e2f48585069a14242ce837b051e10f424585a10aea1644702871309ae16542eb86d51391175e388867f1b921ad471a448b8aea271c54389210b22067c24587108a2b112401782e90866336c2ba85910e223204447847d0212175a23ec50b1b91112605e83ed075a0d342d085751c0a13bc443444588fe142c4bf42e9817a0fb4174441989e2145200cc50100310e9e1d480ea85d315d417485a1017a03c41d68dc11c0a13c441f8c7f0e2219fc38986750b4215d411989d516de00b426688a3019e1d6c40488ab02fe11fc23e819f074e03aa1d6c3e901790ba61748575075a16846e08db11c090eb620c88a918fe1c4c33a85a10aea13bc58b8445075910662d084f10c72263420c841f1bde11246fb46398b4218e220cc5a11bd6263434e803108311ad60cf88048cbf05f420944db8aea158466584db126915462a88f0305b60df232bc4f112d9194e2e585c91ba918f65a887a48c7313c4215898c881310a446043fd9316388449943c382ba0efe67e81fa858320fc212884283df194c2af413d87623a5468d40e785fe04f205ec0bd10c602f42ba859101ce1c4c33a81ef109637140c1883083df02f440a40e7817a07bc01785750b221c6c30487130cea212c6e28b6f102a05f40c480cd14022364659850501ce0f0a0f7c0bd111503d60c48dc4817b02f43e081ef017a03d4400881d106e165c38c89650426060c0dc40f5817a03d40db8837017a0b042d68dd310b10b0605e85a11c1e107c34586db0be616a40178ace81eb03d428082c081eb0efc0f7858f017a165c2d0871b0c7203d4707869f0626163c6a28cae81eb1bfc3428313195e033407a43bf817a06da15fc4ef10bd06de41b885f036e20020f7c0bd10a506de23d84ef0312327a0d8c17d019a32ca0b8c5751b8a182c0d88e34817b02f40f782bf02e215d42c887ff0e32259440d8213036e36e20b8c1ef02e215d42c887130cea2dbc1fe8e2107ca29b215fc3bf03df05c415f84090ffe15d42c887190bfa36e423f897f03de142432e884e881315d42c887190bfa1c4c33a8b6f099a0ff41f287e908fe25fc0f78509081219743fc44099b06197445f43fd8cea) (ReplayFast.packedGroup 6 0x9f61d583ac84c31a7c340420b9e622efa0e7c58f029e1352031c06300ce0b5a0aac42b060a09f20a7c4cd0105034e01d81ce8107053c0aa80d307ca020c1f484230416390c24a8e0e841715842cb82f702ae163c3368aff1c1e09ec5b2414f82aa0fa42cb871b0c120f94041826110fe034c0a7858702aa165c2f488ad09e61c7431d84ed075e15ac412802f041605e40f9426189e22bfc46884711139034e0a7808301a605542c6856b0b1e0fa413d80e081a7053c0aa83e509fa087418c8311058e2e7c11e8e890c7a098406942c78b62183213ec56104fa1c4c2c8852d1c4509f6361840082ab05546288261805e1bd45d0415584c213f42b5808304fa05540dbc5610b2e06dc0d8427d851a102a130c1551b82383c2d285a110f106c61ce8e0e82ab25e430d85970e261c3c36184f30e7222b204dc09b19d903862ac85530e81025618c83110521020e2668095010608b402a40d38dce365c069409587d2020c11480e1012a053c27e8c510bb60872070c095029e0f2c2a780830592154c2b585590c0e379204ac301029e020c04a85270f0d034e130870e812b36346e08e0f05ca256438786570c46268a041c4cd0106053c04a8505051607cc0fd80d30bda0a8c3c38b4f0a1e0b7410481330e11034e1f280d30a0a0a2c0f985f504ba0b841d383d881a709b4282828b03f617d40aa84af00263a8c03e4095810602542fa832b07d2020a04ac14f010602542c382a30552169c2b5826d075e097c5e48de507950256163814f04da17d413e8083078a10740698d8d029e025432980cd0b2e1c4c33a82611c1e37bc6b18f2481a706c42b882cc812b0ebc2db856b01c20c4418c80d30522024404a869508c228f220ec5cb0b6e15ac06183b10502194c2518e84878b053c13684fd0bea0b1c0aa82dd029e020c14785f509fa09b42b58bc90796154c2e685dd0caa1424686415582aa32c422442c787ca020a0d8cd8d03621c3c702427d89fa36bc759426192b2195c27984f91d2224a2041c58f029e0f1420e83f718a217d427e856b04fa3a0c2ae855b12460874041843b04c201cc151860c84c33a0c2ab82c704c23a1c68640838bea0ef41b38a3d1dee115459c852b1d3a020a20ec58f078a053c13683f6878b13f42b5814f078a08742ad854f0aa61564004814f04da053c79a848b00a91026136841c878b13f40a78f3509161c045a48301829e3cd4180872705fe0f1434983ed081215cc2c887130d861b82204c7e915aa2d6c50643c58ae2176438986c30a290c062c6842f06010b8614581fb163e0b8205bc2a30b0e02da172c62b0a6e10220e5cb910395053e0168333099a0b940a78e370b221c4c33a86b71015053e0168333078a0b940a78669099a15fc42b830510a915fe2bf87130b221a862b988608aff19d436183c71002390440e43c5906e053e1e2814f005a0ccc4ac43c5829e0b94359875286671bd45a4414f8aea053c2c887130cea00b43508e210e521c3a0a7c2e5029e3704016833313f62052199c7290c02208c41583331049053e1198575099a0b940a786b10afe0f1459b414f8aea1334172802d0b221c4c38c86750bfa392c0a783ed0cba14245b78d8314021fa40a387ba829f15d42c887130e2219fc36188a11032238c4588305033e18043708e35106a053c1478e6a86670c1419945f9816a07ea199c5970e3217e419942e5805a0b94394c15d16910b96172881d05ca1ca4396882508521d3c4c6472985ca1c3e3a5882485cb1d64172860107ca1ca427c84f314650b963fe880107ca1d6426682e50b221c4c3b0867516de033438c85f9040a383c36a85a30b4a168438782ff0ece2454199c39706651d9e2d289168ec313e4404475987ca37bc4ac8753937a383a342c5910e2619d47108e290d0a14e4702474f8b4216944b947298b2e337c394474b89e220c2396c3e510551ca60c18e210d0a164a387c327126d1bfe4de8e048743392c427414b82960e8237bc50503f50cae5e480551a8a02cc32982e081870cac06144099c96383c2d2891e85ef359c17b87130b42102426f46f384820eda370c7d7109e2f3445f46d586be11b470746b79082209c71088588c03060c4ea4537901213e43fe44018a6e137a0e7c4010c0202340e7440b8be6102a306ccfd1d7e33ea28ac5150c1a25e4678897b09e2264235ac5f708151a9627a84f712bd1a7e27a84f711e51a7653084f912e1195e35b8e970cad1a0647c84f9124d19f6791886c8cbf0e4c1b2464b8866190e2d38cce83bf077c3218e328c8b06f45938b8d0e51190626f86811db118e66da8ac882f3169c0bc820684471404111852a8c6f06141a242ef88f63adc177411181320442306c97909f213cc6788ab88baf1b8446643b7876e364a2eac5630cf90cf62d285a114f9066e19e819b06f91676098836e8af30db401d807b06c6023c6bf453b8a2a15cc2bf45158ac238142c881b78d62347c6b381b689cb049c60f44dd80f602c42454477930611da069c0d31d09136e32288be884710c42324383904e108c41441a5870606920a1c88d0286234a245ce8d05d511de56384f91339112e27c88a88893148429542fd8aba0bf220cc59f0ba9100620081f28827104c20c8ad285d30ba445e4419860a0c245624413860e0c2455b436787be0d9a205c5a90af10d162b18d9c81d3))) (q (ReplayFast.packedGroup 6 0x14aa1ffc72b08ae392212fce6b05160d12106c20d097a097a04cc099120e27340c1897484c7098c02943f18a4a148a156c5711c0903762f9843709fe0374295408b811a022c15643d1815a0d920efc21303bd0f3628083930bf201521d5c23f1989020e6598082874316f4599416582ca1b4a110c5050026064403c8220870f1414244818f04390d16330863e868716a421983b28617161c2d3856b09460c2a199c3b10b5215b46f68e248657167c2d18ae086230c3c18b8e8886170c641e883111cf9092612484a085cf06246cf40b7851602da0edc2e71055049e42581891096062c47e40038006049c0ed8c2685e70bcc3ec81890fbd0bde27b82f686031c240fb42f783160d12179c18b0fb50b9e2138826813312441ff4097812e026429042e19b3e212a16bc45b1da1096e2a68d5a847300846af41a5832a033a0a5c4f70c6d04262b184f703163222054c0a9005903ae2488d04815303ac0d280a90ada10e40848507196a096c0d281090a0e02a421c856d196a03ac11c814b08f6168458b82ff0b221c4c33a81a50872158c6c2870d0466219a0a5c1a50212141c05484390ada32d4170410982123c540a585751039052e11c81091e2a02a40a5881e84b715d4433414b88f613bc1998590821308e441b881b1bae1ffa06ec509021102a611c80dd01522d7c17340a9815208e427785a10d1636cc42c40dd815208e427785a10c62263441b40a981ba0694054823901d6096c5af814b1031096e4288235173a062440040dd81ba15d40548239034a0b5c38c859081bb03ac0d2878905e626ba054c23904b602a427785a101ba15d41198b9510561c2c41340a98152096e0d28b6b04b60bce36b864884b703ac12d884e8473212c17988628297141c21b86fb0472052c6f442f39c2e2752170c0eb109d096e78a88348153206c41c88371082211427b85a5015103ae2ec80eb04b60a2c0d28507058e1c6216bc28b0a0e0b1e11482d681d7218c42585d90e2619d4075425b8bb21c4c37284911a0a321c05fc0bf109508161638b61086e13fc14e8d0d022a0d0c11241ef9052108441541bf8aea124c00f41a5837e069400f817d13aa215a0dfc83f034b069400f817d12a5069641b8575003e05f4425847b19f1007e0a7801f115205560aa81a507ca007c0a78df7082e23620d8c59f079905560d88155003e053c18041b1803e053c34481a5108e35cc1f68ba6834b007c0a78a2882ab007c0a788b702aa1b52069c02f0519030e0698dde803f007c06181a5036206fc7898205080235cc17f80cd064e390c70741b1818606c20dfc0c3107d06961f2801f8186007c6e081a4836f16842778e0e803f10740df81ef0b5a1a4c00f81b683df030c0d2c8ad09de06920dfc0c3037e16b417b86b2837f392c0d8c4ef11590696179886c818713d420e825b0186169c2c381a5036210940f782e1037e19b42cb8b7f0e26033437283aa85c3007c24e86cd0b222c5c23d832a8363069412d84f51ae6100406682ff064e06c20d2c0c3083a0694212842b1b82007c45941a584b613d478984010616202a061c25b019e06941c380c308920b8458b857107ca37c2170c3e50cd9030e43e817f0cfa030c43c41a589ea0b8478983871e2a10ac349886f0eba1d7c2b8829315fa048639886550c1604840d242e189ea1a34725888e84b710744de825b05c237bc00f82c085c313d4707425b909613d417083a11bde0b0442780c384b60fc406141ef8ada05fc33e83b10c6a07ba224c2ff07ca37c40df86cb1af10e1e27a8f13080235cc17f80cd070e0c9c21fc7271c1d0e1e27a840106160e1a170c4f50d66392c1708400883b033c01644018ac214d4297852d16950f165fa89e4875b16941a243ab8de20c9a1c2c5eb1da50b360df8494847310dc11c417782ee154209ec43102790b1e2fb844c853b17d421f42718f5219c2042c389010905d62de817484b710c412d42618452183a039c14d00e5073e2b68e30819f053c16680cf0b1e37a428c84d4819f0b340a783ab019e073c56e897d04c2081435682711e2a36dc47d4271870a242a130c97d15ba3c4c6f789bd053a0e144ab40cf839e0eac0a780cf04e2098410283ac84e309c478940cf829e073c6f782c704c224140678902858f073c6f7814f075609c4163829d830a0a72163c9490aea0b1a1d6cf1511de033c47642c79c0a0a742d28185129509c616382710d490eae166814f039e0eac56e88111bee25f41d684070ac2381427d85330ae618847148996875b1bfc2b98a048757053c0e78df70756098448c80cf12210eae0a78df7078a0eac2ba8a3112c63bfc50d84f902dd0eae0a78df7078a0eac6fb8e050d0a0eb21d5cdf707560f164aa89e5135226e427c80ce839f0b3473881ce875b16944b843ab8d3a164411a87130cea38a44164333962e0cae389871105fe1cd2180cdb111b10bde789862b1c950b8618589f485af37a42848450859b0ccc0a782d7059a0b8423b8f151e262402170c84f059b0b5c0a782e11c360bdc479897d05990bde70d87fd09ea386c16642e185ae0b8441f85d90e261b943ff8e6d10790b864a884f5059a23aa16bc14f11ba053c41682e10bb21c4c2cf856108960f9416b42e1829e0b82172c30b09410b86344844b1c950b5e6fb84de859b3c4c40d42c789ee1a9427a80f512a1) (q (ReplayFast.packedGroup 6 0x91c33d415189e6054217cc4ef05590bce145811706750b8640580d10ffd0b5e5d383070612228a165c17d019a32cc0a740b999ba02e2070c54f01c10afe5e4865e84ab109412a41778f4e05da13ac43305ad096e31e803084470ef43794107841e088a064c107019103862a380e084ab13c41ad424f87ba0d9a10bc003113107e62858cd48203040473541ed9a960f320f5c2f9116902de13780b683d313c427441df909616846d141c988de2e3475841bd807e2e820c3c59b185d05de21c818682e70c1c27a8189192203d20aac27b057d052e051814e81670d440aa4003800602cc2f9814a82bf16b429d403d91ca232419b88ae804f009c470400387da000a013c0270001000e0af803d016613f42f9839309a61d1402a80531a962f246a284751d2614ac0468013029e10d44fb81c90005059625482fd082d057e0af83ed0e89057e27e84cd089e122c38a415b8a16239201ec0b3086e3b5c01e415385f6329a08aca39125e27c4710898480f70e0c0b181710c021b6a01ec0b314ae10dc27e856b0be600f4266807b0816173412d85550aa6155c08b84710702045203dc0b314ae13342f98437005e045427e815301ae0e2403d801502960d3a0a9c0b30be6295c27e814b068100f601e84a902b500f60a9843703da00f20a9c43709fa15ac2f985cd022e00f20a8c1bd03bd053623f845081670fb405940d5851a0c8a059c6dd0166054402a40b38be613f429580b3099a05342f980d502a5053627e848b012e054a0a5c42f0c6504ce2b58588807b13fc25484cd1cd200f426e412b9dfe240c476818b1221046e0f58943133a060c504404385e6010a08ac4ff06d2045406bc0b11d7d02e62f484ff0a5502d60cf8000815b15cc12a84b2814b335411a8d7b0cca12fc149850b0a2219dc08d821702c90286735825d04ee0534157409f85261952037c2290a020a2c151850f169e161c1548e6b026605dc180406d88f2052a021c7e10fc6060c3ee402b8fda0b82001c12f0142000c4c04029805e1bda013c3571256067c51a400787222922000c00102ba302a000cc69014a00046128027000e31940148c63038a010c6228c6718760d54664862d00dd00a61b98028800f02940008c25004e001c1ef8c6b187600ac05c862f0c2a18a4354806f01ae318c1a883c100721a5a014c359066200a2015c001184a001c015404385da00046128039163207145e483e9063a302c6228351196e185c61d402b9de230ea000c001176500a605282cb00dd001e07880550003010c0038c6b01663114634846706ea00a404f805900560e6c35d86b90c2a01bc000815e805731a41ac806d18c5001e00383df18c9001e0038c63015a302c0158c6906b2093c35386150169001e634800706ee0dcc0fc8c6c800f0f7c61d812b18ca00a404f80b3188a0474003412b81e22f2205ac0ad1816027c037404787c20f740b94043815a302a014c1e918d2010c19684bb07be2af461d8c6b016a02b40598353181a011c6308c0b188a00a40af8612808731b413a8c6b069a318c61d8047025631a41bb809f016a02b40598c611816311402c8a4100850d3613a8c6b18d20ddc04f80b5015a02cc6308c0b188a0d6401484671cdd09d61ef81e998d2027c63280b5015a02cc0258373066231846058c4518c60164021861503d228aa036cc69011e0d441aa8e2f18cd010e01c802906a20d5463382ed00860c741eb8c24805300a465b8c4f184a03e46a54043808601b42548c4e83f30cb463241e9823a30ea021c31f00860d4465b8c2483b7060c63741b988ae1c7a0d1cbab16da199a043c2a9013900c620f8b971b8216a40dc803104ea02a479684ff14f607e43188647037200c413a80a91e5a1a2c07a86790bca34bc26886c8806307a46e0841f069a3cb477d8b970b5218c41d981db010e136c0dc868b0062068c3478cc71c42191a1a6c1e9083e2e5c2d485f506460a2c0ed86311df6021c24984da83d306e4269802d1e59021e0438275099a107c2328b96810f18c40dc80a91e5a134436485ad1df6021c32341b99b822e5c1a682750b52107c0dc8e5d1e5a07a4318434d80620d3426686c8869b2e5c2d48dc1083e06e472e8f2d19b6136c19185f50a161fdc32a41e99e56191a0dcc63103f20d340f486c90c8e060c1e182751a5e06e437643c383d21b24323834d030606e438e8ce3078506e6109861d03710d360f4834d051618c477d8647046a076c3648e290cf218842f2871d1a5e338c13a83c389a63cb20f4c1e9069a0a2c31883c315ba136a1e1cefb03b60f0c13a84cf1e5a124e5b381830c8d0f0e77d823503b62e5401841e983d207e601781da83d3074415c828c822f16d4282811703f212a40f441f98b6e155c2a9854d0aaa14141e18470822f154c51185b70a0a124c0fc8b0519fa045a249c5b50a0a12a40ae836c86970d2c2e642478c0a091a0bbc5f5141605dc13541df8526077a23bc567168111c62b5821d0b66157a230c4d30269000e00184e488b7116c78044559c26115222dc455140e384c4ad44559282281c4cd42578466067c12b8e2088a313cc273412584260492090c29309922bf478a8120824b060c5d581251d2111362b1856713b5112e2788ce488931114425442b90ca23840cf8816883b26c44e144178322063c01141418b3e0504590440183c6) (ReplayFast.packedGroup 6 0x17c3b784cd0f66354402c805b00ba1864529879a80bf017c02e84eb0ef505e60bc805700b20ae40168193800600820bcc0fb0e2618640bc40fb8b2e015a02cc05701f6077402c821f03e5016602b81f701f61d5c05480590bb2064c3db41f783ba015c0fb80fb0eae015c2ec821f0426064c3c8421f80ae03ec2ec81dd0eae1ecc0c9cadd0325084e0c4818b00ae03ec2ec87570f0601bc3be41dd81f6077402b4207899a1dba0fbc0a901f607ce3cb85750b22015a0eec4cd0327338c3b741798f161e143cd41779b7a042626680d681f71d54389861902f102de42587850f3d01666438a8914b9015e05b877700b201743a480fb0ebe1d3402b87470306077410f86670a72331c12580d10e7e0fd4018810902ed015e02b8757016e1d24109874681f70f9c3bb40b78eee0f9c3a6877701f61d943af80b7032505e63c2874c82ef134c3b640fb8eaa1ddc3a681f301f61d7c068819281f7081c0fb877b0e9a07cc06687850d1e331c30c84150ed21ddc2f3857d07e61cfc07d817902ee1db45e88746840f1ddc02f805d0ee6081c34885ff14ba13ac3b684cf0edd081e02b805b00ba1d54529875683ef015c3ab41998bfe1bf202bc0570eee0fbc3b281990e9a017c02d84110d9e1b14660873e83e7287c3c240b781a21eaa02bc057016e1dda0dec3ef0f7d06661f3875e816f1d542d480b709a6066420f835b09321d320ccc05f00ba0664512884a8333016c02e828882f310a43ad40b789a602dc1a18686816f17c44be828b0b36166459a825d007a041c09882db141634f202bc7770e9a015c3aa8785046a1a3c6638e290e8d015e0cc85ed00ae1d2414580b71e1a1d443af817903270fbc39f41798eaa360c669878482d315b41fb415591ca20cc799887a82a70a7c1504143803e22ba099c4330791037e1ac8844819300bc2a2403b87ce01141d785850b4e00bc01d802d0bda196c1f4856d04ee032201dc3e9008a09dc2d3802f007617b432d8585075e15b4064c179007b14041148345166900ee01d803d00a501062b680c8807b004401785010bd23c3422c403b87ca03e40ab804504f216141d78c8b00a600f4009802f008200ec5d0403d862a345401e8c48819310e432140c3948e07ea03cc0450151009e1398026809f1404114825e808b01141f48d4a808b0fa4027802f075e01142d985b504360e4c1df40458a0201e40228b9f097200bc027800907ce030c29881f3016208a406f80c9051e09a206fc02f0a52196a064c6ab07ca007c38086391bf60c9c57380f905e2138c5478a830c9a2a12061c079008a2e7c25c83af0ada123402280958b1a0bf203cc00907ce1352027c501009e004c017803b03f61cdc0a1404f805e013a004c045075e01e40998b9f07d202540178505001212241f3858d04f6189c17e8118812b011403c8b9f094e002424383af02660f9c13d8095064e030c5a684168187163406482ba812b00241f3827b00f200bc1ea85f5159d00260228079075e04cc2c6856d001101e61f485531aae014a022c095008a08fc11e8078812b0fa46a58094810f08f42c6802f010e081c115822e812b011411e802f075e025410d8501018502561f4823d005e171c1c98dde80f301e41f480df19590116022823d047e054c03080230aae025411c830d005e12dc03e4153805e011411e8b091741011611e802f008a06f203cc02f075e141c03c83150082377a0a1c56d0a520f542e6404f872617e4027401d847e00742c68155161503e60a187d481db03e44d540d586762112010c58700423b7c00380ad16d617a42d380d5005e2b3c185843a81ab2dac00380ed01aa187c5e440d58b4e15ac00384a31d0a02b45b580d481db02b45b580070dae0b442d3856b044a128c74280d5812a17a42d3843b01a9001e01080ad000e0ffc0a98b6b01da129401b8168800f133401080ad09fa17a42c385a70546034c19181930a56001c6dd85650875064e5b582a905a21b5c1b84153890e39ea076c0ad0042133427e821d09a603b415185e90b0e0e9c2ad85a701a60c8c76f815502530fa421d40ed8b0e13f410e855b0552133413581ab164a0e9a010c5e916d6133436b832f0042005427e80ed090e08740c9802f0b4e2b3c16887330a563c0c0ae8f08815b057426980ad102e2dac26682d1015a15ac36b81290622128c6c983a3102a200c4098e8b0ffd04a627e81f6815b2dac16884fd0dae07dc2698b6b05a202b419e86d70ad60bfc18984a909460c440188d9307460bec41988bd14d62392056cb6b05a21b5c2f485870ad602b439985271dce0dec0a9836509460c441ed8d92815b2dac26684fd0dae17a42c385a70ad614ac0948509062e0c4c25484a3062200c40148b730486066c1ce817b033a02b41b68183036a187464d436d88fa212a056c831015a20ba17dc733005107de337836502521ccc17d412989fa0aa42c385a70ad619bc1b683650b962efc17d812903ed05a62d3856b1d0a3a24011816904d10d9e0218ba714da061417042e3884e0b8a0b5c1fb006e05aa1adc28b1e5d0d261a48280815b11fc05643599ac621ca1aac5eb08a616741c243538e5e02741be82010a550d361b08642868313ec2ea86210a790cee1c68872863b258c05489668603321c42542f788f20bda043c6d705a2021a17ec3d904d5091e0c4824b0982)))) (q (q (ReplayFast.packedGroup 6 0x2d3c05480650bda1e340498433079202562a4854304ea0b7c1b78ecf1a86089a049cb4f015201944d48575080e105442289e508520f14702409180ca03ec38f8433067101962b585ed077a3b9c24082a700fe01942198465090a2fc203fc58516863b7c49184c3076d01962c2856b0b4e082c087405f90f213cc40f405d909613cc40d405188620ec467a870700ba044409e40499b8a0e34509403f8cea16941c6873c80530e3443c84f110d9001e00b8025005212a4001803f000e00b201fc0170006009426684d30052026c01f401789a6009401484cd00ca000c01284d300a200a4252818f032205f4266801700920cd402f88e1109a37ec6c6856700fe19e431085ff09f602440498acd09e22be2049c8e508960254542409194fa2a042258a6480ff159c1c68a7d1502299422584f10331017e19a817d0ad6380c38986750b2a035402f8245071a14fc118853316e602dc5c7887c80bf15846c68def109620e403f84de802f005c00d80910126096c05082b300be1584052823104d1017e47087a10f721ed43c780950f450126001802509a60144014817d099a074402280311aaa017c118823f02ca0c9405288e911c235540188d8d109a091433c86210bfa13ec061815b009102966c68e030e2619d426f8245109620e403fc4f1115627ac4e2807d8a16027a024c577096212d423f804910962a540528a7c80bf1334014818f094a064401285050ad6090c2d88cef0801014603e80290952000c003807f00060094014817d00fa045c25484a5031e0644266856b008a3a1401880e9087e014402f823104860184033836480bf165c38986190cea0914425805f139e142c26c8e7f137501fe269807f1099026e254800680ff134c43d84d3004a2234269802902fa1334470807d0952000c03f8af1012a001c57940958aee07e203fc4d3005205f41c6867319021334470807d022e12940c78191000615ac0568e8501d223a44728e15119101f6269802500521334032cd2900c901be119823510a100fe694803e80cb09cc016806e808f26b40cf890c807f09cc0374029807e1334282802902ba011c1d38cfd03f607c42df85cb038e14ac6d28368808f05740178ba0805317a401f85050ad600bc2c286d700ca00a41a6807707961564261807f06a500a6282802f00ca1b5c2f4802905f6149c341403f807e01f42668025000614142b5802f004201146288627012a0f2c2ac85530ab61734134843b020e026c6c38ec3008e065c0f340c3925613c44a2409580fa01146288003004200bc01f84cd0a0a030c5d0403f899a01f429485bb16520114628803f0796156c04a403f80fa141429485bf03f601146288f370b6215ac251803f0e0212dc12140c7808a2dcc21d40c381ae1c0203ec07d19fa0574014407d899a0e1c0d684d3004a09cc0a7806f8856000202fcceb108a11044e4809f136901462cb87130cea213c1c6887c804b000c282856b169a0a2c2fa805f004a01f4028806f02a6030c1a5406f8a0a08a4686806f099a3a32061c0450875014628282291a1a017c028822700ee2bdc5a484a906c901f628282291a1a0a2c047807d00a30884028407d8c7e3c0c009807d0185025e04b825c804b37a42698025020609da012c06f004a082412e8b3502620ada04bc10104ed00f61048daf0a410096001805f0bea0a2c282856b0232134c04b8025007a17340948276812f14141148d0d000601bc26685f5012e0bcc063820f056d017e2fa85050ad60a2c2d485cd00be01bc11481331e12042413041338bea15ac14585a90266041c02f864f02a904ce001864f018f09746528e6a80df17d4037848100de15ac099864f169a0a942c28155023206440c784a50476088c76f80c7049d01be5a682af0076000c2b58eef04520a2c282843b044e01dc06184d307b201ba0aac3d9149a3142012c2290bea14142d385a91aa600940bb8d2a828708a42fa828b0a0a15ac08c801f1692045c2e68361070e3c0c68640e58b461b0201bc6d70ad200bc325803680ff117c1f14033908a2bc44ca81a310e5009e2698003004201fc01680e50b0a169c1d7856b099a3bcc36b8eb307d200cc5e4802681cb1334189843909fa1b5c2118eab06c501fe1f4807f0626134c25184cd01ca052c18c808103961de41858277055e08b40aa407f899a108c5f58003040e146c755802119860ebc2c285a70ad60fa41f3821300fe09dc1ab8143094a05b438381ce84270ebc10d83e707d2000c0108b6b055e08b413b83a0840f2dac27e85e90dae1a0c11281c083ef169c71241cf8482073a0f9ca51098a195c70741dd8a063aea090cded0521015e02b8120814f015c05341d780ae3c12006c057001906ae02b86248343015c5914197868e28f2050cec5035501be03780a082f3060c390408d87d60f9c046413982721c7a046c8951182231c17188b2806f179c01b85010bce15f40468352806f1ccc280809d0a5601dc1e9810d006e1b420b5c15d02d5052627982350c8903ee0ca801e816f16443898675071a21c2034cb8b00d2075c62940738186065a02fc4330341017667a87070691016e02d81490e5e1afa02dc22d00e5016628080771759015e02c805700b61c5c52e405b80b61c4c07d405b8c3202da02cc77302f2015c02c86f91ace17642c887b30ae6081a02cc05702f2) (q (ReplayFast.packedGroup 6 0x232404480a91185022603888c91086009442d89d51052060c406407187d60fbc1f380310f96210c027885b116608cc1e78309046d01b60468236809b0614757404b8152217a01cc24d005900160268039020601b401c80050ad617142b4856d0b82352c1c981fb025e012c080406d8072040c2e185c11a96162c00f404b8ada03dc07140398096170c2b585690ada17040278169178200e45de832d09762eec55e83df06c603fc5e1827d08ce2d8a01ccbc1009e00e41988bba8073170c2b5856d0b8200e418d832105da05741b4404b8b8616e40258bbd1a160f7c00a8c9d08e9012e002804f17522f0405584630b8615ac2b685c100960dcc1988bbb0636071401c832106a235745b182ed073e0da435c8071014e2eda026c0050b7217042954005809a00140368088809b01340788744809b022402685c30ad615a467e822902ba116c73481a4809b00140ce8089042215a4026826d03c62dd2026c7d50f7606cc2cb40058112041c256856b009a0654293809905920b540e68f1d16b22df45958b7717022dc41bb80048133041c2938089045a2dac157856b009a06542a385430ad22dd45e28bc108b6046c2ec87130cea02640e684ca813302242b5804d032a15a45ba845b019e08b4157811b07be2f0c2e98bb7059e2d8c52b846701350226044804d0a2e15a4139856b0ada06545ba845b013204ac01082b502360a545db40898a2e152c044820103fe09a2044c04d1d5a02241b841078ad615a426a410188b62c72036c5430a961fec2a1854b04cd013e08084d11136041c080835f022201b40e8810f0aee045c15c828b113a11fc2858131009e0d0c4ec8129113211342778447175e1c8c20c84970806201c239812d04520bbc0b3404f8202134c44e81170262275c278810f0a1601b42bb811111321134223849703760a3c0274131913a0444403812905ce226208bc10f0aee044408084d3113211340988133109613bc08b41338202201c269889905ce2272098c10f0a16227208bc41d092d043e080810f022e27742b38aaf02220d7c27784c70bca36b4403406d900e04a444c8131129e04441af806c82630404269811106be226417b88228253134c080411788c20402088c83d10d604042698899046a201c2d68dad03122f2a087c4d31131041e41e85c90b8e16cc0808107021e171c2d981010b923974448410f821e201c276835f1271043e1a8810107ce069a084c3e707d600c2083ce2b1131040644f8101020e085c2b0835f0b2e1c4c1ca84de820f20f444f8109020e2262084c003020320f444f81091132043c01881110202011442a4101821222640878031113e165c3898675107a11b44118be3019a0404125411193aa0b2c647410f913e043c2b0835f0b2e1c4c26f889d09e6208a087c109000e2262084c89f0ac20d7c2cb8d6702120e542554109913e20f4083cf2b100d04060c1880681f7038c62b82d7184500a645d8491026a00a40188309109620546b8824680532394010c029004200c407d85a1015e385c42540fb805200842cb87130cea00c42b084df09de212c074c81517a221e2010c0210173064c037402180de165c3888713004200a40188561116e236446b85a108fe15cc26f8db10fe6211c46183a50e7621d2010c0b90052008403740b9805200c401185610b2e1c4c38e863b01d2221c46c85a109be36c41bf8519017103a62cb8713005200c42b081df01d200a401888bb05ce202a074c5970e261b0c37281351cb22e640dc88c681a7158426f80af8b5616842c9884a814300c47074093870605c478a80da805301bc01482ab0b0a080c154809189fe10dc20a8ed70e122eb203dc171026e137a02cc0a9108d00a620a805902e2007c0be80290b2e1c4c4ac807a80b3007c0be84150122365c02c4091803e05f4014800312fa164a03dc56109be164c09b405993be0e340bf40298046000c01480d3003100a6280806f0552161410182ab082a1ccc04e82eb00b2146400185970e2610542b0839d02be137c00f817d0b2e1c4c372802906020f12014c01f02fa165c3898675005101be011802c80d32e2c03481d31821018e17087ba8047008c01280928047024c0c9809301422dac03185850ad61b5c0488cc300f60e7426680650046142429985910e3217f4707806f014b212c27980e911d5008e0318585012615ac36b80910142008c1b2870516d60e742b085ed0b4e133415780650a4e02bc03a82dd0bbe02942c887130cea03ec08083cb0abe05f41d182450e1a212c23f8848820315ac2ac84871a9903ee2b5855d0ab607dc1e54023812602845b580630b0a15ac36b8091198601ec1ce85ed0336140c2d382ff061e0c5c26682bd00ca029425184a90a12164438987190cea1b0c2fe8023046203ec0618e0e81f701ec07d8e0e804715ac2af817b0776008a07dc0d7106220a46788961028e0452074c84b1092051c4a440d789e638a442540c38ffa13cc40a40ad87160242041c50315b2052c21c8083062615e2052c5750d41028604980030126018c266839d059a053c0be8e0f03e615cc308409b84a60352049c1e5012614646f481a4812707945b585190b0617b416c80648123169c105834e80cb17b41be829d1d9d018e22b809100c62d3c05480650126025600f817d1bf9018e2f684330792018c04a40938122) (ReplayFast.packedGroup 6 0x176438986190cea00344238b671ac605f408c81bb0d5e0a3c12e826d008a2e9a010c00d10ea392c0068f290bae1f443278886803f02e403785870042008c2d3803b086a0aac03b801f0192065203bc203082a17a427f80a516c20434146807706a500ee05c80790b2e1c4c33a80210076026a03cc021007601bc2cb8d670b0e00842b0807900ae03940138021004625f421c80da80f3008401184310666036c00f4041801a20443ff80410b2e1c4c33a8803071a05f403c40418082118c01080310106392c40a84f3002e1ff2041c02110310106020800d102101e6041814e8083000c407400d8152037403c85970e261b94020817d190e003455a811f0b2e1c4c006856109ea254c08040798082165c38986e502fa03dc643800d1159010600f800d815202fc022800d01d2165c38986e5009e2e64437400d81d2165c38980eb0b5a02fc0208bd70dca07d417f804f173206040c6830300f216a41fc86190cea0d446b180cd064e0084018808911021d740068d6301763af445f400d8062118c20d800c81d706dc074c0410b2e1c4c33a80e880f301e42cb87130cea0104075838d03121b0c02780571cb2008449985970e260104075867502060e340c4839d05f22052081c0410b2e1c4c33a80eb071a062403c816281d702fc05480450b2e1c4c361804f00ae39641ce802114ce29a42778f270559037602280be80f301e405f407b8b2e1c7431d869b16d2027a020c5970e3202fc283884b01d60b1c075807b0082008203dc07b108a165c38986e50602212c277849101b901ee07580a9109613bc05f8507014e01ea075c02f017d037641d829701b901ee2cb87130ac2011403d40bf817e165c38986e501d6321a080c6b309bd03de27a82e481e33c7c42640dd9276213a06dc28d0149035e26685850bd2064c061c5a91dbe3b9c061838e819f13fc2fa80588113141c21b8088815b0c1c12a4005800a02b2063c005018d01fe002807e818700142c040c1800a0b4a05bc005041902ce00283f0815700141d540a7800a102a052c0050c85028600282c2813300140e14095800a09c2049c005043102260028b9a80d7001417a4059800a1732028c0050abd012e0098015091d00b60258003005a008401880070b2e1c642fe8051090a01ac4258a111c1e13cc02c406b8b2e1c642fe87130cea00c40108d8d1c1e01ac060886280d713cc03587fc80db10cc02b4051809613340258007005a008400184fd1496164438c85fd00a208740be806d109621243ff884f088a20da036c02114961644389867500da3714400406d8042292c2c887190bfa01b40108a4b0b221c4c33a80311c4219ac70784f310c50146025802d05fe001c0108d8d1496164438c85fd0e261b0c33a80030062383c0618051078e14fc06b806d906201ae41a882f088a207202cc0071096342405240518e3217f438986750042045442c8051089227d2028c7190bfa1c4c33a8021033e0ff47108a2f106100b60258059005a014421c8be31a0e0772028c04b00060164013814f00a20b34393817d099a292c0f9402d805a17d40258059004e133427e822d1d7d0166003804b815200e6025803910bd012e02c804b00d602a401180930e2619d45d38d9a80d70f94054885f009e02a402c806d0112015c04a802301261c6c30487110cfe320438985951ace15842ba82330d32026407288dd08821ba403540998cea371430c8aed132621cc78386590dd207641fd847680d710842208ecd17be144c52f86bd053611ac1cc81d7034201ac5da810b081e103426b83a9067d025601180a901261c4c33a8d63191e02a450d40938bb22c42044c0a90046237404487110bb1022643a885f08862372025c3e90096024c03680890d0e008c05481b110ea23741588509040a0282049c0a910be008c054805907d2036c195806d0d0e387a044c1a500db016403680a9012901b603680a9119a008c05488dd0bb21c6c30487111902141c145885f0112120c02b4089800a16a421987f080db02a401188dd00b202a442f88d9046617643898711190206fc00286190ae20a2c2b085070d6a21d402b82b117a60a6478384e10809015e02b806d119101c6184804e80af029c049807101320084465808908c60de43b188c300ae21c2038c089015602640b880711392008446580890b2e10fc388871d09ea320431d89e1086e26d474c8a6f17b502ae00189f8814f000c044409987ca02260368088812701c4441408980e2220c4608871108602240be8e811191022611a80891aee2322044c8c90166007c13f8491010613340188021009e232c28f829315fa1f442e886550ec6231409f81450a1610b40d540839e3232ca038c0711182000c04c80830112232401188cb014e10fc1f280928133210c04180891192008c46580031322386c56f40838112232401188cb0106026404488c90b2e1c4c012822913f202ac06e884a8157022446480230582278427a843e813301c446040838ae202dc0be814304fd01c642184630112232401188cb00e2026421f8031008a07bc0418e1b0bad029e2d6859f05f2263a041c0891192008c4658571016e05f4041801e813316b404488c90046232c2cf88c705f213cc4618025105102261f783e701c6210c038826f09a61f2c044808d82ba352c5a4856e81130344459407180e2))) (q (q (ReplayFast.packedGroup 6 0x17a4061401b83160e3433c86730bfe350411a81c88003003c2f480011a1e2c0437740018036005c139800f0222000200dc039001e042c010847f0036009c08a810f01962de4024401b8ace003c085847f012217a40188585003601440a4803a80371614054800f021611fc00d84ff030600b40378125029a068c041850904223432016c00f021617a42bd8e210cf219cc2fe867f199a0a3c5bd897e8037003c08585e9003602fc01f8073019200b405a8273002e030471086730cfe2b9414780210b0a2dec0a6402d801e06ba00dc00f0bd2006c27e82bd005a006c003804f0bd2009c2c2819b001e042c01183050066011c0818c5f09523132019c01b000e013c048800f004e008c182802d0062042c010847f00c201f403b88731cf201e4019857b079e17840bc821504ae143409140618036001c0138023009e00842fd805701ae006a016c01b000e013c0488027004200b4033818300f2018403d40678036001c013804f004202444228061011100b600d8007009e009c010809100fa00b4030c5fb01ae015a00dc00f0216045435584f50036041c00b80670172062404f80a101461694320401b822a13d4007810b15b6045427a800f021611e4048801b108a028421483ac8037045403080f50035018608a84f5001e042c23c849b0bca024403e80510852198a024c049071a0142024cb5f00370e34037400f812217a428c871f06fe018400784cd00360a8c027809909a2036408a8195020e3b9c010805701be392423d8c870dc61bac37685e30c0618840248307066e07a40568c5506ba040c0ea810502e60c72024c049017d026600b801b8bd2146400784cd0036140429540678122036a00dc01b09a20654007810718a6146462e811500c204e425680910b9e05746038c5b00420ddc0828251190e16bc376861d036a301403380ff02b1019e621811d1871006e2688f42801f14642f48ee70dae003c26684d10d560454030809101be0dfc02b85a3009e084414781390e66089406c810719560c1c055400f809e0184048800f0036019c5a2805709a21334069802101aa045418f8397162501861bf80990402018427f81390e3e02442f485a709a202c4115802f03fa00c42668115003202741c4836501ce0082058c37f0132018428c85e901620b147568ee7021902c626880910b4e17a427f81fd0062133408a81071b3e008204cc4ff0a320702030c4ff0a3217a4295806106fe1c7c10080b108b9024604883eb016e0fac20a805700420cdc1f580210006045432e80990a120a0a04cc02102fa013c24884150cba0f9402b8509013202440758285017e062c06040918cba14742c286d7086e0d540484099809e197428483e500421244280802f013203ac59f81bb194102ee1cb804e8157324c05d4097892235542d1803109561b1408a8e59004500961da80aa802f0a2c0128501002e1ca202cc045051608a401285f50a02025c08b805902ba34aa08bc28b02d503c600181148013002407841158012236a088c0090855011e00480468067002401940f9801203e2087c00908a9042e00488e0820f002422d410580122492081c009141d0406004833c81ef002417440cb8012032a075c009082503a6004816081b3002406c40e5801204ba070c0091c79037e0048aba81bb002470840db801237ea06ac0090f59034e00487b08193002451a40c18012260205fc00913d102ee0048a848173002440b40b7801222ba057c00911a502a60048832814700244e940a1801226fa04fc0091359022600489f281070024516407d801224f203dc009131101e6004899480ef0024521407380122992037c0091441017e004888c80bb002443d405180122472020c00911d100fe004892a8077002447f403980122132016c0091261008e00488bc80430024472401f8012064c065401782ba078c039400d84820142004c00d099a00b401d800d001200ec00b800d003e00840a7401f80762d442d4802d001a1c1c67a8120802f015c2cb8711190200e400f8041002e00fc2cb87130cea359c2b0802309e6039406a81831089005e00b8025001900ee0168017001a165c3898675007200c4020803b00be3a440c180af004a165c389803100b9017e01d800d002e00942cb871119021c642fe8713007200c400f88310b42017411a84cd106a20bc2b8847f1bb6142c6be84b1087a0e8c1928a3c80bb158402f84de8077005c00680250b2e1c4c01c8031003e1584508805d09bd005e00f800d007601bc00b805c80df007c006803b0082005c2cb87130cea017c7488831099a208441a807d105d00fe418883510563854417403b8b2e1c4c01c800d0ac200ec0a7817d007e19f42cb80d30e2500ee00f85970e26158401d8d8d09bd00ee00680390b2e1c4c33a8d670ac200c45f180cd01be039401080568073000c00640239062212c74888788043003401083b1005a140c21885a90b1e0fa42c6833301462b642ad80e104f60304050826b016e3432010c009005900360068021003e23740068875108e34145b34021803e008400688dc8043008400688d88043003401c802f0042008c114840903d9008e2808021001a21d42f9800d00f6221a010c00d119a003401c800d004221d46d885d90e2232043898619001a008c443809f05262f6c26c8d61050e10f408280568047) (ReplayFast.packedGroup 5 0x45f583af07d2086c2de80550e8a3afa00cc27902ae03e4625400f801e134c1f4800f0032133427e80010e8a3a8c02a4019803200d400e800e8033003c00c801d97c60f941f48045002603e4000801d015202dc057804109f21c946ca401d816e02ec0574019801e163402283af1b2203140768019090a1c1c23840199b220fa400e400f87ce006421c804501b2045401c80a9016e062c01285a3083e003c015401987ce01141d780a9002600e400080e1003100be1f683e507d60392016cc3f01e6312a015c563068100a608a81890071009e198804e804b10c402b401f8b52015a00dc0e30281006624f8114802700641f28012803302e400980f1004200640c280a901d203dc0098507005e029a00cc01901d203dc009847b09fe029c02e802f0152054402f82050a12114401c4019802603dc20a80408027006406e80db006200841d88be1019a004c2d684cd00ba1504085833519ca1be46638d630071006608a805d017200e41b58020802700040204011809a378c32840058c42026a000c0050001003e183804e800b003c0c9800504ca1352002c0190b4e001405980130519001602780190026064c2c3800f012217a42d3878706f60a34052897d0022006c00f88d90052049c01283f3000a0e74015401f8b4e024400785870026064c2f4837b178e00643c3828d014a013c008801b12fa10f4147801f1a0a16840ca83ef02ae1c0c5ab82f1151a16843818b86803f169c048800f0b0e004c0c985e906f600643c3828d014a013c008801b1a0a367a00dc031059a00941f980048023042c01081150202036c00840198032003c2c382d10026064c00d86d7065e0ee404a8b430b4e01ac00a82a901de1a5404883df017a09641e880268037006402785cb0bd2169c00d805700660ca401680130326024400f40338bd2006c048843b0026003c0c9858700ae168c027841f07ce042c010811500232a8c008401f822a007c04b402d87de0afa013c43b010203f41f38357016d00660078abd0032006e22b8dba8033003c36b8193069e005426a83ef00a5004e0008007001e13540038501012217a42d38045005e0b447978019010e00dc21d80c71dce2ec403f4011818201cc00d80be800b10c41d8808505010006002802700020f6c395808b00a9003601781ec800300042be8027001e134c2d3805300260044006402787de0002006c04b0019001600083e70dae00042be8b6b005a166c27f802709a6169c03280050a4e00cc02d81751d9e0da41b1807501260c82019c0010afa009c00282bf005b000400b84d3032a0c6c027859b07de038c07d83670119009e000857d001e)) (q (ReplayFast.packedGroup 4 0xc2cd8021000a004c0128001005e00c400f87e90036003c014801905ee005c413402989a6000a012c0030212000c00980050002006c00f800f004203443f484d300320bdc3de8d4b0e51008e03881e08043001400980e3003e00565e4805500a630ac617808f002a009c1978c2c803f1344001401d87d6000a00cc003000a0fbc5d3401387de000a007c00307d6211400780bb107e004c00c801d003e01b4067401d80021ffc42780051082000c1f5884500e233c436386c30bca1b645c48a5f103604ec55340198dbe000a009c1130005003e00181bd0b36002600183ef000a038c5d18003005a061a003c59b0007001401c80b90012005c00181830151000e0018031000e05bc02e40038172000c01480230072001c0018115005e004c03882488013017c00480390152000400c8040801300040074007800e04542778020800f001c004401980ba076c05c400f800e03840098115004213bc01c89390171002601084f3015100161f48d4b07d20f941f3800f04ee0f9c0048017003a006408380050e86310a002c01d07ce005c08381150042367c6438469000a1bb2004c3e7001e09e41f2815701f2310c1f3801d0012045200cc3e907ce003c13b83e70032316c02c802480330f9c00783e5003100961f38107003b0fa45e484cd09fa) (ReplayFast.packedGroup 3 0x1c000801d003e004c0018263011e0152001c0131a9600640148013000600140218c5918ae009c004400580260032001c003002600340098009000a351400a81eb017600a400280310026006c00b883f174e29b4008800e8007000c009800509fe0e4c3a28d45057e002c2958015007a01a4536401980262f2200bc0e3002e018c00c8c1c801f003c0d44019801e3cf2001c5ef0005002600183ef001e000c00483eb02ad002600183eb0006312c0028d45185e00243e48019004631ca00cc003000a134c00780090f761efc35187030312316a00bc157001f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23602 : (runProg 6 (evenMask 217) (s23602,get4 s23602 0) p23602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h64 h68 h75 h78 h84 h90 h93 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s23602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1163 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2304,Z6898,Z2304,Z2304⟩,Z3322⟩,⟨⟨(R Z298 u78 78),(R (R Z4981 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1461,(R Z5586 u93 93),Z1461,Z1461⟩,(R u57 Z2521 57),Z3574⟩,⟨⟨(R u108 Z591 108),(R Z5072 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1714,Z6032,Z1714,Z1714⟩,(R u126 (R u120 Z2813 120) 126),Z3817⟩,⟨⟨Z873,Z5266,Z873,Z873⟩,⟨(R u7 Z1996 7),Z6398,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3048 121),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4924 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1210,(R Z5429 u93 93),Z1210,Z1210⟩,⟨(R u62 Z2351 62),Z7084,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3386⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5001 u14 14) u78 78) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1585,(R Z5661 u100 100),Z1585,Z1585⟩,(R Z2586 u52 52),Z3618⟩,⟨⟨(R u7 Z714 7),(R Z5117 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1762 u100 100),(R Z6131 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2877 u117 117),Z3868⟩,⟨⟨(R Z938 u23 23),(R Z5308 u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z2055 u56 56),Z6472,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5490 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2404,(R Z7297 u28 28),Z2404,Z2404⟩,Z3445⟩,⟨⟨(R u1 Z405 1),(R (R Z5029 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5736,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u116 Z2649 116),Z3703⟩,⟨⟨Z775,(R Z5181 u84 84),Z775,Z775⟩,⟨Z1898,Z6244,Z1898,Z1898⟩,(R u57 Z2948 57),(R Z4033 u117 117)⟩,⟨⟨(R Z1046 u23 23),(R (R Z5339 u90 90) u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2136,(R (R Z6550 u28 28) u104 104),Z2136,Z2136⟩,(R u126 Z3204 126),(R (R Z4736 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4961 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1388 u75 75),(R Z5536 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2451,(R Z7578 u28 28),Z2451,Z2451⟩,Z3525⟩,⟨⟨(R Z488 u78 78),(R (R Z5049 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1658,Z5827,Z1658,Z1658⟩,Z2732,Z3764⟩,⟨⟨(R u1 Z817 1),Z5212,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1968,Z6308,Z1968,Z1968⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R Z1101 u30 30),(R Z5365 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6680 u104 104),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3258,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),(R Z5407 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2313,Z6953,Z2313,Z2313⟩,Z3327⟩,⟨⟨(R u71 Z318 71),(R (R Z4986 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1472 u30 30),Z5625,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 Z2542 121),Z3579⟩,⟨⟨Z618,(R (R Z5081 u84 84) u90 90),Z618,Z618⟩,⟨Z1726,Z6048,Z1726,Z1726⟩,Z2825,Z3830⟩,⟨⟨Z879,Z5275,Z879,Z879⟩,⟨(R u71 Z2018 71),(R Z6412 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4929 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 Z1223 120),Z5437,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2362 62),(R Z7128 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3413⟩,⟨⟨(R u7 Z343 7),(R (R Z5006 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1597,(R Z5688 u100 100),Z1597,Z1597⟩,(R u116 Z2602 116),Z3645⟩,⟨⟨(R u7 Z722 7),(R (R Z5144 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u43 43),(R Z6176 u75 75),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u120 (R u116 Z2922 116) 120),Z3876⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5321 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u57 Z2100 57),(R Z6494 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 (R u121 Z3156 121) 126),Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1312 u28 28),Z5498,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2428 107),(R Z7447 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R (R Z5034 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1637,(R Z5748 u117 117),Z1637,Z1637⟩,Z2659,Z3713⟩,⟨⟨Z790,(R Z5193 u90 90),Z790,Z790⟩,⟨(R Z1920 u117 117),Z6260,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2952 121),(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R Z1072 u117 117),(R Z5344 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2159 u44 44),Z6572,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u126 Z3208 126),(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4966 u14 14) u78 78) u93 93),Z247,Z247⟩,⟨(R Z1392 u75 75),(R Z5550 u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2469,(R (R Z7592 u28 28) u104 104),Z2469,Z2469⟩,Z3531⟩,⟨⟨Z514,(R (R Z5056 u14 14) u78 78),Z514,Z514⟩,⟨(R u1 Z1672 1),(R Z5834 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2744,Z3780⟩,⟨⟨(R u65 Z840 65),(R Z5222 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1974 u104 104),Z6328,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4095 u14 14) u78 78)⟩,⟨⟨Z1108,(R Z5371 u90 90),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6885,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R u126 (R u120 Z3292 120) 126),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,(R (R Z5414 u90 90) u117 117),Z1182,Z1182⟩,⟨Z2320,(R Z6982 u28 28),Z2320,Z2320⟩,Z3341⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1554,Z5637,Z1554,Z1554⟩,Z2560,Z3594⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5096 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1746,(R Z6062 u28 28),Z1746,Z1746⟩,Z2842,Z3858⟩,⟨⟨Z909,(R Z5288 u117 117),Z909,Z909⟩,⟨(R u71 Z2023 71),(R Z6432 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z5458,Z1235,Z1235⟩,⟨(R u126 Z2380 126),Z7146,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨(R u71 Z363 71),(R (R Z5011 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1602 u93 93),Z5710,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R Z2634 u52 52),Z3670⟩,⟨⟨(R u71 Z739 71),(R Z5155 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,(R Z6200 u75 75),Z1819,Z1819⟩,(R u57 Z2940 57),Z3880⟩,⟨⟨Z971,(R (R (R Z5328 u90 90) u93 93) u100 100),Z971,Z971⟩,⟨(R u121 Z2115 121),(R Z6516 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3195 126),Z4668⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R Z4952 u14 14) u78 78) u93 93),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨Z1360,Z5508,Z1360,Z1360⟩,⟨Z2435,(R Z7502 u28 28),Z2435,Z2435⟩,Z3509⟩,⟨⟨Z456,(R (R (R Z5038 u14 14) u78 78) u117 117),Z456,Z456⟩,⟨Z1642,Z5768,Z1642,Z1642⟩,(R u120 (R u116 Z2697 116) 120),Z3749⟩,⟨⟨Z804,(R Z5197 u90 90),Z804,Z804⟩,⟨Z1924,(R Z6276 u104 104),Z1924,Z1924⟩,(R u121 Z2957 121),(R (R Z4063 u14 14) u78 78)⟩,⟨⟨Z1076,(R (R Z5348 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u108 Z2164 108),Z6592,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3229,(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4971 u14 14) u78 78) u93 93),Z270,Z270⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5566 u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7742 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3550⟩,⟨⟨Z546,(R Z5060 u84 84),Z546,Z546⟩,⟨(R u65 Z1695 65),(R Z5848 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 Z2780 62),Z3786⟩,⟨⟨(R u65 Z849 65),(R Z5229 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),Z6350,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3019 57),(R (R Z4104 u14 14) u78 78)⟩,⟨⟨Z1123,(R Z5377 u90 90),Z1123,Z1123⟩,⟨(R u108 Z2281 108),Z6889,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u126 Z3303 126),(R (R Z4822 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1203 u23 23),(R Z5424 u93 93),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2345,(R (R Z6996 u28 28) u104 104),Z2345,Z2345⟩,Z3380⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4996 u14 14) u78 78) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1566,Z5652,Z1566,Z1566⟩,(R Z2581 u52 52),Z3613⟩,⟨⟨Z705,(R (R Z5109 u84 84) u93 93),Z705,Z705⟩,⟨Z1758,Z6100,Z1758,Z1758⟩,(R u120 Z2856 120),Z3862⟩,⟨⟨(R Z915 u90 90),(R Z5299 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2048,(R Z6456 u28 28),Z2048,Z2048⟩,(R u116 (R u108 Z3105 108) 116),(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R (R Z4938 u14 14) u78 78) u90 90) u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1248 57),Z5468,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2391 126),(R (R Z7205 u28 28) u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3437⟩,⟨⟨(R u1 Z389 1),(R (R Z5016 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,(R Z5728 u117 117),Z1606,Z1606⟩,(R u116 Z2643 116),Z3689⟩,⟨⟨(R u71 Z751 71),(R Z5171 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1882,(R Z6224 u75 75),Z1882,Z1882⟩,(R u57 Z2944 57),Z3885⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z5334 u90 90) u93 93),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6536 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3200 126),Z4732⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4956 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1368,(R (R Z5517 u93 93) u117 117),Z1368,Z1368⟩,⟨(R u107 Z2440 107),(R Z7524 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3519⟩,⟨⟨(R Z463 u14 14),(R (R (R Z5043 u14 14) u78 78) u117 117),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨Z1654,Z5818,Z1654,Z1654⟩,Z2723,Z3759⟩,⟨⟨Z809,(R (R Z5204 u90 90) u117 117),Z809,Z809⟩,⟨Z1937,Z6294,Z1937,Z1937⟩,(R u121 Z2961 121),(R (R Z4072 u14 14) u78 78)⟩,⟨⟨Z1083,(R (R Z5355 u90 90) u100 100),Z1083,Z1083⟩,⟨Z2187,Z6652,Z2187,Z2187⟩,(R Z3234 u64 64),(R Z4751 u84 84)⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z4975 u14 14) u78 78) u93 93) u117 117),Z292,Z292⟩,⟨(R Z1445 u84 84),(R Z5576 u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u57 Z2509 57),Z3568⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R Z5067 u84 84),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨(R u65 Z1703 65),(R Z5871 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2792 62),Z3805⟩,⟨⟨(R u65 Z856 65),Z5258,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),Z6368,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3031 57),(R (R Z4116 u14 14) u78 78)⟩,⟨⟨Z1127,(R Z5391 u90 90),Z1127,Z1127⟩,⟨Z2295,Z6893,Z2295,Z2295⟩,Z3317,Z4867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z4907 u14 14) u78 78) u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1165 71),(R Z5402 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2306,Z6900,Z2306,Z2306⟩,Z3323⟩,⟨⟨(R u7 Z306 7),(R (R Z4983 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1469 u30 30),(R Z5596 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 Z2522 57),Z3575⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R (R Z5073 u84 84) u90 90),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1715,(R Z6036 u75 75),Z1715,Z1715⟩,(R u126 Z2815 126),Z3820⟩,⟨⟨Z875,Z5267,Z875,Z875⟩,⟨(R u7 Z1997 7),Z6400,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3055 121),(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4925 u14 14) u78 78) u100 100),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u120 Z1212 120),(R Z5430 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2354 62),(R Z7085 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3388⟩,⟨⟨(R u7 Z337 7),(R (R Z5002 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1586,(R Z5666 u100 100),Z1586,Z1586⟩,(R u116 Z2589 116),Z3619⟩,⟨⟨(R u7 Z716 7),(R Z5121 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u100 100),Z6136,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u120 (R u116 Z2905 116) 120),Z3873⟩,⟨⟨(R Z940 u23 23),(R Z5309 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2083,(R Z6476 u104 104),Z2083,Z2083⟩,(R u62 (R u57 Z3130 57) 62),Z4464⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1296,Z5492,Z1296,Z1296⟩,⟨Z2409,(R Z7401 u28 28),Z2409,Z2409⟩,Z3446⟩,⟨⟨(R u65 Z418 65),(R (R Z5030 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1633,(R Z5739 u117 117),Z1633,Z1633⟩,Z2651,Z3708⟩,⟨⟨Z777,(R Z5182 u84 84),Z777,Z777⟩,⟨Z1899,Z6248,Z1899,Z1899⟩,(R u121 Z2949 121),(R Z4035 u117 117)⟩,⟨⟨(R Z1047 u23 23),(R (R Z5340 u90 90) u100 100),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2141,(R Z6558 u28 28),Z2141,Z2141⟩,(R u126 Z3205 126),(R (R (R Z4737 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1389,(R (R Z5538 u93 93) u117 117),Z1389,Z1389⟩,⟨Z2454,(R Z7589 u28 28),Z2454,Z2454⟩,Z3527⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5050 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1659,(R Z5828 u117 117),Z1659,Z1659⟩,Z2735,Z3775⟩,⟨⟨(R u1 Z821 1),Z5216,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1971 u104 104),(R Z6310 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4089 u14 14) u78 78)⟩,⟨⟨Z1103,(R Z5366 u90 90),Z1103,Z1103⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6688 u104 104),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3259,(R Z4793 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),(R (R Z5408 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2316,(R Z6961 u28 28),Z2316,Z2316⟩,Z3333⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1541 126),Z5631,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2547 121),Z3589⟩,⟨⟨(R Z620 u14 14),(R (R Z5083 u84 84) u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1729,Z6052,Z1729,Z1729⟩,Z2836,Z3833⟩,⟨⟨Z882,Z5276,Z882,Z882⟩,⟨(R u71 Z2019 71),Z6416,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3059 121),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4930 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 Z1224 120),(R Z5439 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2365 62),(R Z7129 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3415⟩,⟨⟨(R u7 Z344 7),(R (R Z5007 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1598,(R Z5696 u100 100),Z1598,Z1598⟩,Z2611,Z3647⟩,⟨⟨(R u7 Z723 7),(R Z5146 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z6178 u75 75),Z1788,Z1788⟩,(R u120 (R Z2928 u104 104) 120),Z3877⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5323 u90 90) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2102 57),(R Z6496 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 Z3181 62),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5502,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2430,(R (R Z7448 u28 28) u104 104),Z2430,Z2430⟩,Z3503⟩,⟨⟨(R Z436 u75 75),(R (R Z5035 u14 14) u78 78),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1638,(R Z5749 u117 117),Z1638,Z1638⟩,Z2665,Z3715⟩,⟨⟨Z794,(R (R Z5194 u90 90) u93 93),Z794,Z794⟩,⟨(R Z1921 u117 117),Z6264,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2953 121),(R (R (R Z4057 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5345 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2160 u44 44),Z6576,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u126 Z3209 126),(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨Z259,(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),Z259,Z259⟩,⟨(R Z1393 u75 75),(R Z5559 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7594 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3534⟩,⟨⟨(R Z515 u43 43),(R (R Z5057 u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1689 65),(R Z5839 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2745,Z3782⟩,⟨⟨(R u65 Z843 65),(R (R Z5223 u93 93) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1975,(R Z6332 u104 104),Z1975,Z1975⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4097 u14 14) u78 78)⟩,⟨⟨Z1110,(R Z5372 u90 90),Z1110,Z1110⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6886,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,(R u126 Z3293 126),(R Z4809 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,(R Z5420 u93 93),Z1193,Z1193⟩,⟨Z2332,(R Z6992 u28 28),Z2332,Z2332⟩,Z3372⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1557,Z5642,Z1557,Z1557⟩,Z2567,Z3595⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5097 u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1755,Z6068,Z1755,Z1755⟩,(R (R Z2848 u23 23) u56 56),Z3859⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5292,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2031,Z6440,Z2031,Z2031⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4935 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1239 57),(R Z5460 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2382 126),(R Z7147 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5013 u14 14) u78 78),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1603 u93 93),Z5711,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R Z2635 u52 52),Z3675⟩,⟨⟨(R u71 Z740 71),(R Z5156 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z6208 u75 75),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,(R u57 Z2941 57),Z3881⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5329 u90 90) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2117 121),Z6524,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3197 126),Z4691⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R Z4953 u14 14) u78 78),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨(R Z1363 u28 28),(R Z5513 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2437,(R Z7512 u28 28),Z2437,Z2437⟩,Z3512⟩,⟨⟨Z460,(R (R Z5040 u14 14) u78 78),Z460,Z460⟩,⟨Z1643,Z5777,Z1643,Z1643⟩,(R u120 (R u116 Z2703 116) 120),Z3754⟩,⟨⟨(R Z805 u78 78),(R Z5201 u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1925,Z6284,Z1925,Z1925⟩,(R u121 Z2958 121),(R (R (R Z4065 u14 14) u78 78) u93 93)⟩,⟨⟨Z1077,(R Z5350 u90 90),Z1077,Z1077⟩,⟨(R u108 Z2173 108),Z6600,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3231,(R (R (R Z4747 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R Z273 u14 14),(R (R (R Z4972 u14 14) u78 78) u93 93),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5568 u93 93) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2487 108),(R (R Z7743 u28 28) u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3563⟩,⟨⟨Z547,(R Z5062 u84 84),Z547,Z547⟩,⟨(R u65 Z1698 65),Z5852,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2781 62),Z3789⟩,⟨⟨(R u65 Z851 65),(R (R Z5231 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),Z6356,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3020 57),(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨Z1124,(R Z5380 u90 90),Z1124,Z1124⟩,⟨(R u108 Z2284 108),Z6890,(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u126 (R u120 Z3304 120) 126),(R Z4825 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5425 u93 93),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2346,(R (R Z7043 u28 28) u75 75),Z2346,Z2346⟩,Z3382⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4997 u14 14) u78 78) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1572,(R Z5653 u100 100),Z1572,Z1572⟩,(R Z2582 u52 52),Z3614⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1759 u100 100),Z6108,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u120 Z2859 120),Z3863⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5301,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2052,Z6460,Z2052,Z2052⟩,(R u116 (R u108 Z3117 108) 116),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1254 57),Z5481,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2396 u78 78),(R (R Z7217 u28 28) u75 75),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3439⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1614,Z5730,Z1614,Z1614⟩,(R u116 Z2645 116),Z3690⟩,⟨⟨Z758,(R Z5172 u84 84),Z758,Z758⟩,⟨Z1885,(R Z6232 u75 75),Z1885,Z1885⟩,(R u57 Z2945 57),Z3886⟩,⟨⟨Z1023,(R (R Z5335 u90 90) u93 93),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6538 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3201 126),(R (R (R Z4733 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4958 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1369,(R Z5519 u93 93),Z1369,Z1369⟩,⟨Z2441,(R (R Z7526 u28 28) u104 104),Z2441,Z2441⟩,Z3521⟩,⟨⟨Z470,(R (R Z5045 u14 14) u78 78),Z470,Z470⟩,⟨Z1655,Z5821,Z1655,Z1655⟩,Z2726,Z3760⟩,⟨⟨(R Z810 u78 78),(R Z5206 u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1945,Z6296,Z1945,Z1945⟩,(R u121 Z2962 121),(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z1088,(R (R Z5357 u90 90) u100 100),Z1088,Z1088⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6656 u104 104),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R Z3235 u64 64),(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R (R Z4977 u14 14) u78 78) u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5577 u93 93) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u57 Z2512 57),Z3569⟩,⟨⟨(R u108 Z588 108),(R Z5068 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1704 65),Z5906,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2795 u56 56),Z3806⟩,⟨⟨Z859,Z5260,Z859,Z859⟩,⟨(R u7 Z1992 7),Z6380,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3033 57),(R (R Z4119 u14 14) u78 78)⟩,⟨⟨Z1128,(R (R Z5393 u90 90) u117 117),Z1128,Z1128⟩,⟨Z2299,Z6894,Z2299,Z2299⟩,Z3318,(R Z4890 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1167 71),(R Z5403 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2308,Z6947,Z2308,Z2308⟩,Z3325⟩,⟨⟨(R u7 Z313 7),(R (R Z4984 u14 14) u78 78),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1470 u30 30),Z5606,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2535 121),Z3577⟩,⟨⟨Z599,(R (R (R Z5074 u84 84) u90 90) u93 93),Z599,Z599⟩,⟨Z1723,Z6040,Z1723,Z1723⟩,(R u126 Z2816 126),Z3823⟩,⟨⟨Z877,Z5272,Z877,Z877⟩,⟨Z1998,Z6404,Z1998,Z1998⟩,(R u121 (R u107 Z3056 107) 121),Z4211⟩⟩,⟨⟨⟨Z35,(R (R Z4926 u14 14) u78 78),Z35,Z35⟩,⟨(R u120 Z1217 120),Z5435,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2356 62),(R Z7097 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3390⟩,⟨⟨(R u7 Z338 7),(R (R Z5004 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1588,(R Z5670 u100 100),Z1588,Z1588⟩,(R u116 Z2590 116),Z3620⟩,⟨⟨(R u7 Z719 7),(R (R Z5136 u84 84) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,Z6168,Z1765,Z1765⟩,(R u120 (R u116 Z2909 116) 120),Z3874⟩,⟨⟨(R Z943 u23 23),(R (R Z5313 u90 90) u93 93),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u57 Z2089 57),Z6484,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3131 57) 62),Z4524⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5493,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2415,(R Z7413 u28 28),Z2415,Z2415⟩,Z3471⟩,⟨⟨(R u65 Z421 65),(R (R Z5031 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1634,Z5741,Z1634,Z1634⟩,Z2655,Z3710⟩,⟨⟨Z778,(R (R Z5188 u84 84) u117 117),Z778,Z778⟩,⟨Z1902,Z6252,Z1902,Z1902⟩,(R u121 Z2950 121),(R Z4036 u117 117)⟩,⟨⟨(R Z1049 u23 23),(R Z5341 u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2143,(R Z6566 u28 28),Z2143,Z2143⟩,(R u126 Z3206 126),(R (R Z4738 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4964 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1390 u75 75),(R Z5540 u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2458,(R Z7590 u28 28),Z2458,Z2458⟩,Z3528⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5052 u14 14) u78 78) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1663 1),Z5831,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2740,Z3776⟩,⟨⟨(R u1 Z823 1),(R Z5218 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1972 u104 104),(R Z6311 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4091 u14 14) u78 78)⟩,⟨⟨Z1104,(R Z5367 u90 90),Z1104,Z1104⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6708,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3260,(R (R Z4795 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1174 71),(R Z5411 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2318,Z6965,Z2318,Z2318⟩,Z3337⟩,⟨⟨(R u71 Z321 71),(R (R Z4989 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5632,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,(R u121 Z2548 121),Z3591⟩,⟨⟨(R Z621 u14 14),(R (R Z5086 u84 84) u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1743,Z6056,Z1743,Z1743⟩,Z2837,Z3835⟩,⟨⟨Z884,Z5285,Z884,Z884⟩,⟨(R u71 Z2021 71),Z6424,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4931 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u120 Z1228 120),Z5441,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2370 u14 14),(R Z7130 u28 28),(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3422⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1600 u93 93),(R (R Z5703 u100 100) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2613,Z3651⟩,⟨⟨(R u7 Z725 7),(R Z5150 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),(R Z6188 u75 75),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2938 57),Z3878⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5325 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2105 u43 43),Z6500,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u62 Z3191 62),Z4548⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R (R Z4950 u14 14) u78 78) u90 90),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1341,(R Z5504 u117 117),Z1341,Z1341⟩,⟨Z2431,Z7489,Z2431,Z2431⟩,Z3505⟩,⟨⟨Z440,(R (R Z5036 u14 14) u78 78),Z440,Z440⟩,⟨Z1639,Z5752,Z1639,Z1639⟩,(R u120 (R u116 Z2693 116) 120),Z3735⟩,⟨⟨Z801,(R Z5195 u90 90),Z801,Z801⟩,⟨(R Z1922 u117 117),Z6268,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2954 121),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5346 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2161,Z6580,Z2161,Z2161⟩,(R u126 Z3210 126),(R (R Z4744 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R (R Z4968 u14 14) u78 78) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1426,(R (R Z5562 u93 93) u117 117),Z1426,Z1426⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7596 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3545⟩,⟨⟨(R Z517 u43 43),(R Z5058 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1692 65),Z5842,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2772,Z3783⟩,⟨⟨(R u65 Z845 65),(R Z5224 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1976 u104 104),Z6340,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4099 u14 14) u78 78)⟩,⟨⟨Z1119,(R Z5374 u90 90),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6887,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R u126 Z3294 126),Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1194,(R Z5421 u93 93),Z1194,Z1194⟩,⟨Z2342,(R Z6993 u28 28),Z2342,Z2342⟩,Z3373⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1560,(R Z5648 u117 117),Z1560,Z1560⟩,Z2570,Z3596⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5104 u84 84) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1756,Z6080,Z1756,Z1756⟩,(R (R Z2849 u23 23) u56 56),Z3860⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5296,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2035,Z6448,Z2035,Z2035⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4936 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1242 57),Z5462,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2386 126),(R Z7158 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3428⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5014 u14 14) u78 78),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1604,(R Z5713 u117 117),Z1604,Z1604⟩,(R Z2638 u52 52),Z3677⟩,⟨⟨(R u71 Z745 71),(R Z5165 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R Z6212 u75 75),Z1871,Z1871⟩,(R u57 Z2942 57),Z3882⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z5332 u90 90) u93 93),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z6532,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3198 126),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R Z4954 u14 14) u78 78) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨(R Z1364 u28 28),(R Z5514 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2438 107),Z7516,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3515⟩,⟨⟨(R Z461 u14 14),(R (R Z5041 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1649,Z5782,Z1649,Z1649⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3756⟩,⟨⟨(R Z806 u78 78),(R Z5202 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1928,Z6292,Z1928,Z1928⟩,(R u121 Z2959 121),(R (R (R Z4067 u14 14) u78 78) u93 93)⟩,⟨⟨Z1079,(R Z5351 u90 90),Z1079,Z1079⟩,⟨(R u108 Z2175 108),Z6632,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3232 u64 64),(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨Z286,(R (R (R Z4973 u14 14) u78 78) u93 93),Z286,Z286⟩,⟨(R Z1443 u90 90),(R Z5571 u93 93),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2504 u104 104),(R (R Z7754 u28 28) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3564⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z5065 u84 84),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u65 Z1700 65),(R Z5858 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 Z2789 62),Z3801⟩,⟨⟨(R u65 Z853 65),Z5241,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),(R Z6362 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3022 57),(R (R Z4113 u14 14) u78 78)⟩,⟨⟨Z1125,(R Z5381 u90 90),Z1125,Z1125⟩,⟨(R u108 Z2287 108),(R Z6891 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u126 (R u120 Z3305 120) 126),Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4922 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5426 u93 93),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2347,(R Z7072 u28 28),Z2347,Z2347⟩,Z3384⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R (R Z4998 u14 14) u78 78) u100 100) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1574 u23 23),(R Z5658 u100 100),(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R Z2584 u52 52),Z3615⟩,⟨⟨(R u7 Z710 7),(R (R Z5113 u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u100 100),Z6114,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u120 Z2860 120),Z3864⟩,⟨⟨Z917,Z5302,Z917,Z917⟩,⟨(R Z2053 u56 56),Z6464,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3124,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1276 121),(R Z5484 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R (R Z7248 u28 28) u75 75),Z2401,Z2401⟩,Z3441⟩,⟨⟨(R u1 Z396 1),(R (R Z5019 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5731,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 Z2646 116),Z3691⟩,⟨⟨Z764,(R Z5176 u84 84),Z764,Z764⟩,⟨Z1888,Z6236,Z1888,Z1888⟩,(R u57 Z2946 57),(R (R Z3973 u14 14) u78 78)⟩,⟨⟨Z1032,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R Z6542 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3202 126),(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4959 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1372,(R Z5520 u93 93),Z1372,Z1372⟩,⟨(R u107 Z2444 107),(R Z7530 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3522⟩,⟨⟨Z481,(R (R Z5046 u14 14) u78 78),Z481,Z481⟩,⟨Z1656,Z5822,Z1656,Z1656⟩,Z2729,Z3762⟩,⟨⟨Z811,(R Z5207 u90 90),Z811,Z811⟩,⟨Z1949,Z6300,Z1949,Z1949⟩,(R u121 Z2963 121),(R (R Z4081 u14 14) u78 78)⟩,⟨⟨(R Z1097 u30 30),(R (R Z5362 u90 90) u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6664,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3254,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R (R Z4978 u14 14) u78 78) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1458,(R (R Z5582 u93 93) u117 117),Z1458,Z1458⟩,(R u57 Z2515 57),Z3570⟩,⟨⟨(R u68 Z589 68),(R (R Z5069 u84 84) u117 117),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1706,Z5918,Z1706,Z1706⟩,(R u126 (R u120 Z2809 120) 126),Z3809⟩,⟨⟨Z864,Z5262,Z864,Z864⟩,⟨(R u7 Z1993 7),(R Z6382 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3045 121),(R Z4123 u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z5396 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2300,Z6895,Z2300,Z2300⟩,Z3319,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1169 71),(R Z5406 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,(R Z6949 u28 28),Z2310,Z2310⟩,Z3326⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4985 u14 14) u78 78),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1471 u30 30),Z5612,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 Z2541 121),Z3578⟩,⟨⟨Z615,(R (R Z5075 u84 84) u90 90),Z615,Z615⟩,⟨Z1724,Z6044,Z1724,Z1724⟩,(R u126 Z2818 126),Z3825⟩,⟨⟨Z878,(R Z5273 u117 117),Z878,Z878⟩,⟨(R u71 Z2016 71),Z6408,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3057 121),Z4231⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4927 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1222,Z5436,Z1222,Z1222⟩,⟨(R u62 Z2360 62),Z7107,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3412⟩,⟨⟨(R u7 Z342 7),(R (R Z5005 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1589,(R Z5686 u100 100),Z1589,Z1589⟩,Z2596,Z3644⟩,⟨⟨(R u7 Z720 7),(R Z5142 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1766,(R Z6172 u75 75),Z1766,Z1766⟩,(R u120 (R u116 Z2911 116) 120),Z3875⟩,⟨⟨Z961,(R Z5320 u90 90),Z961,Z961⟩,⟨(R u57 Z2091 57),Z6492,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 (R u121 Z3151 121) 126),Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5495 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2423 u43 43),(R Z7444 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3472⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1635,Z5742,Z1635,Z1635⟩,Z2658,Z3712⟩,⟨⟨(R Z780 u14 14),(R (R Z5189 u84 84) u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1919,(R Z6256 u28 28),Z1919,Z1919⟩,(R u121 Z2951 121),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨Z1050,(R Z5342 u90 90),Z1050,Z1050⟩,⟨(R Z2157 u44 44),(R Z6568 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u126 Z3207 126),(R (R (R Z4739 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4965 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1391 u75 75),(R (R Z5547 u93 93) u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2463,(R Z7591 u28 28),Z2463,Z2463⟩,Z3530⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z5053 u14 14) u78 78) u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u1 Z1668 1),(R Z5833 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2741,Z3778⟩,⟨⟨(R u1 Z828 1),Z5220,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1973 u104 104),Z6316,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4092 u14 14) u78 78)⟩,⟨⟨Z1105,(R (R Z5369 u90 90) u117 117),Z1105,Z1105⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6884 u75 75),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,(R u126 Z3291 126),(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1175 71),(R (R Z5413 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2319,(R Z6972 u28 28),Z2319,Z2319⟩,Z3339⟩,⟨⟨(R u71 Z322 71),(R (R Z4990 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,(R Z2556 u117 117),Z3593⟩,⟨⟨(R Z623 u14 14),(R (R Z5087 u84 84) u90 90),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1744,Z6060,Z1744,Z1744⟩,Z2839,Z3854⟩,⟨⟨Z897,Z5286,Z897,Z897⟩,⟨(R u71 Z2022 71),Z6428,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3071,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4932 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1229 u84 84),Z5456,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2377 126),(R (R Z7132 u28 28) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨(R u71 Z362 71),(R (R Z5010 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1601 u93 93),(R (R Z5704 u100 100) u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2632,Z3656⟩,⟨⟨(R u71 Z733 71),(R Z5152 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z6194 u28 28) u75 75),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u57 Z2939 57),Z3879⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5326 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6512,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4624⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R (R Z4951 u14 14) u78 78) u90 90),(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨Z1358,(R Z5505 u117 117),Z1358,Z1358⟩,⟨(R u107 Z2433 107),(R Z7491 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3506⟩,⟨⟨Z450,(R (R Z5037 u14 14) u78 78),Z450,Z450⟩,⟨Z1640,Z5767,Z1640,Z1640⟩,(R u116 Z2694 116),Z3737⟩,⟨⟨Z803,(R (R Z5196 u90 90) u100 100),Z803,Z803⟩,⟨(R Z1923 u117 117),Z6272,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2955 121),(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5347 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2162 u44 44),(R Z6584 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3211,(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R (R Z4969 u14 14) u78 78) u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1427,(R Z5565 u93 93),Z1427,Z1427⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7633 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3547⟩,⟨⟨(R Z519 u43 43),(R (R Z5059 u84 84) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1694 65),(R Z5843 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 Z2777 62),Z3784⟩,⟨⟨(R u65 Z847 65),(R Z5227 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1977,Z6348,Z1977,Z1977⟩,Z3018,(R (R Z4103 u14 14) u78 78)⟩,⟨⟨Z1121,(R Z5375 u90 90),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6888,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,(R u126 (R u120 Z3301 120) 126),(R Z4813 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1199,(R Z5423 u93 93),Z1199,Z1199⟩,⟨Z2344,(R Z6995 u28 28),Z2344,Z2344⟩,Z3375⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1563,(R Z5649 u117 117),Z1563,Z1563⟩,Z2579,Z3610⟩,⟨⟨(R Z651 u93 93),(R (R Z5108 u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1757,Z6092,Z1757,Z1757⟩,(R (R Z2850 u23 23) u56 56),Z3861⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5298,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2041,Z6452,Z2041,Z2041⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z4347⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1244 57),Z5463,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2388 126),(R Z7203 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3430⟩,⟨⟨(R u71 Z368 71),(R (R Z5015 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1605 u93 93),Z5715,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u116 Z2642 116),Z3680⟩,⟨⟨(R u71 Z746 71),(R (R Z5168 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R (R Z6216 u75 75) u104 104),Z1879,Z1879⟩,(R u57 Z2943 57),Z3883⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R (R Z5333 u90 90) u93 93),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6534 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3199 126),(R Z4719 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z4955 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1365 u28 28),(R Z5515 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2439 107),(R Z7523 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3517⟩,⟨⟨(R Z462 u14 14),(R (R Z5042 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1653,Z5817,Z1653,Z1653⟩,Z2722,Z3757⟩,⟨⟨(R Z807 u78 78),(R Z5203 u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1931,Z6293,Z1931,Z1931⟩,(R u121 Z2960 121),(R (R Z4071 u14 14) u78 78)⟩,⟨⟨Z1082,(R (R Z5352 u90 90) u100 100),Z1082,Z1082⟩,⟨(R u108 Z2177 108),(R Z6636 u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z3233 u64 64),(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨Z289,(R (R (R Z4974 u14 14) u78 78) u93 93),Z289,Z289⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5573 u93 93) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2507,(R Z7803 u104 104),Z2507,Z2507⟩,Z3566⟩,⟨⟨(R u68 Z586 68),(R Z5066 u84 84),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1701 65),(R Z5859 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2790 62),Z3803⟩,⟨⟨(R u65 Z854 65),(R Z5247 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1987 7),Z6366,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3029 57),(R (R Z4115 u14 14) u78 78)⟩,⟨⟨Z1126,(R Z5390 u90 90),Z1126,Z1126⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6892,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,(R u126 Z3306 126),Z4837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4923 u14 14) u78 78) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R Z5427 u93 93) u117 117),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2348,Z7083,Z2348,Z2348⟩,Z3385⟩,⟨⟨Z334,(R (R (R Z5000 u14 14) u78 78) u100 100),Z334,Z334⟩,⟨Z1584,(R (R Z5659 u100 100) u117 117),Z1584,Z1584⟩,Z2585,Z3616⟩,⟨⟨(R u7 Z713 7),(R (R Z5114 u84 84) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1761 u100 100),(R Z6130 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2868,Z3866⟩,⟨⟨Z926,Z5306,Z926,Z926⟩,⟨(R Z2054 u56 56),Z6468,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1277 121),Z5487,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2403,(R (R (R Z7252 u28 28) u75 75) u104 104),Z2403,Z2403⟩,Z3443⟩,⟨⟨(R u1 Z398 1),(R (R Z5020 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5732,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 Z2647 116),Z3696⟩,⟨⟨Z768,(R Z5177 u84 84),Z768,Z768⟩,⟨Z1894,Z6240,Z1894,Z1894⟩,(R u57 Z2947 57),(R (R Z3975 u14 14) u78 78)⟩,⟨⟨(R Z1044 u23 23),(R (R Z5338 u90 90) u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2128 121),(R Z6548 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3203 126),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4960 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1376,(R Z5534 u93 93),Z1376,Z1376⟩,⟨(R u107 Z2446 107),Z7570,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3524⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1657,(R Z5824 u117 117),Z1657,Z1657⟩,Z2731,Z3763⟩,⟨⟨(R u1 Z814 1),Z5211,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z6304,Z1957,Z1957⟩,(R u121 Z2964 121),(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R Z1098 u30 30),(R Z5363 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6672,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3257,(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R (R Z4980 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1459,(R (R Z5583 u93 93) u117 117),Z1459,Z1459⟩,(R u57 Z2518 57),Z3572⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R Z5071 u84 84),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,(R u126 (R u120 Z2812 120) 126),Z3813⟩,⟨⟨Z866,(R Z5264 u117 117),Z866,Z866⟩,⟨(R u7 Z1995 7),Z6392,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z4143 u84 84) u100 100)⟩,⟨⟨(R u71 Z1161 71),(R Z5397 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2302,(R Z6896 u104 104),Z2302,Z2302⟩,Z3321,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23602 ok23602)
