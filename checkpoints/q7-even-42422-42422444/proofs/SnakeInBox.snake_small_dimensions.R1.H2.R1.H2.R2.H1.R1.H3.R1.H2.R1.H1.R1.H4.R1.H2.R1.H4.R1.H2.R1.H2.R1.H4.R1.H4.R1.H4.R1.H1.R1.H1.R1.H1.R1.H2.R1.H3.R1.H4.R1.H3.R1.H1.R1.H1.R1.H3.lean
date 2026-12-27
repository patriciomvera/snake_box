import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s40696 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 7010528444612839030810) (lf 90117)) (node (lf 819750800901554310) (lf 918817891967893528) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 1116992771199942710) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 1130507971483648042) (lf 1941733) (lf 1941733))) (node (node (lf 684626317392527492) (lf 9328607272) (lf 828755800930730020) (lf 684626317392527492)) (node (lf 16040468655) (lf 8486511163792654336024) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 981890278997311552) (lf 16040730831) (lf 16040730831)) (node (lf 2023655) (lf 6493929528659879837704) (lf 2023655) (lf 2023655))) (node (node (lf 14026940553) (lf 1026920779927552054) (lf 104465953390654) (lf 14026940553)) (node (lf 136902151184537) (lf 1144026463994478632) (lf 136902151184537) (lf 136902151184537)) (node (lf 1126020867820175514) (lf 9150593986731289870426) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3318163) (lf 936823495189987336) (lf 3318163) (lf 3318163))) (node (node (lf 1812111373) (lf 981896878281670732) (lf 1812111373) (lf 1812111373)) (node (lf 5033730115) (lf 1008900881645305900) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1130517865612050452) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 6272640663966070390804) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3391859) (lf 91270471270436) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 9150359763266782461976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 1035937872303685690) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718415) (lf 138001461477438) (lf 17114718415) (lf 17114718415))) (node (node (lf 3020038157) (lf 126452897726504) (lf 7305793448880598712356) (lf 3020038157)) (node (lf 11215908654132681310224) (lf 900814488306286632) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12396644407632502292496) (lf 8265060189303468556360) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056411) (lf 108860778528776) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 119852807700491) (lf 999906875724726340) (lf 1220629)) (node (lf 1564735) (lf 136347495776296) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1035951066711900256) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 693631314334793740) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1035947770123173978) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 981884780365168694) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427854647335) (lf 1130493676758532122) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391803) (lf 84672461881366) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 12349472816) (lf 4630618117)) (node (lf 59926403915789) (lf 1026904284635545624) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1144034160575987770) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248690353) (lf 1130534361507938372) (lf 17248690353) (lf 17248690353))) (node (node (lf 385035) (lf 918828887084204043) (lf 7453277330577507614758) (lf 385035)) (node (lf 12282388643) (lf 100062672109608) (lf 12282388643) (lf 12282388643)) (node (lf 14832672917) (lf 8486529204579442917448) (lf 14832672917) (lf 14832672917)) (node (lf 69826975227999) (lf 7231871349203642138632) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282175639) (lf 139647305891898) (lf 12282175639) (lf 12282175639)) (node (lf 106115691372719) (lf 94565114003500) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070879) (lf 1130485978969063432) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 7305649320498383061004) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 1117015860944044043) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 8043681236124437119030) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 1507451) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 7453250300183650320406) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 900803497686532120) (lf 13154058308) (lf 188423)) (node (lf 8707709974640019669132) (lf 8412616101106624823320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 8265042170506912530496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 76974940848136) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 100059450884107) (lf 7453277332776530870314) (lf 1695879)) (node (lf 105015777091735) (lf 105560230330408) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769369) (lf 8486511192379956658252) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105599) (lf 909828288926007304) (lf 2105599) (lf 2105599))) (node (node (lf 84122707067016) (lf 1144019867797536832) (lf 84122707067016) (lf 84122707067016)) (node (lf 21475369008) (lf 9371846803936382615596) (lf 21475369008) (lf 21475369008)) (node (lf 123709958095056) (lf 1130488178260787212) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309863) (lf 7674755338759085572108) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565637) (lf 1117019160485757030) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 8486484158687564480566) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564976683) (lf 1130517866685792292) (lf 59930564976683) (lf 59930564976683)) (node (lf 3293529) (lf 108861986488346) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 7674611231267590848538) (lf 155659)) (node (lf 8486322024707295297670) (lf 1035911484024356888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 918839882200645690) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1130517867088445482) (lf 15906676909) (lf 15906676909))) (node (node (lf 900803498022609030) (lf 109960223064104) (lf 7010555471708161441828) (lf 900803498022609030)) (node (lf 12819226791) (lf 8486529178191163850776) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 8486511185782886891584) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161176) (lf 675614716802023432) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812111379) (lf 100064887128118) (lf 107764488273988) (lf 1812111379)) (node (lf 136351858475160) (lf 119853881704488) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869901) (lf 9150612001129799385178) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567))) (node (node (lf 156136825372692) (lf 1026932874555457612) (lf 156136825372692) (lf 156136825372692)) (node (lf 6644392003) (lf 1026915280154820652) (lf 6644392003) (lf 6644392003)) (node (lf 1603336999258325028) (lf 1130493676490096662) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326257) (lf 7674593213570546450452) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 3424633) (lf 111061680865316) (lf 1335435)) (node (lf 95669055742090) (lf 7527091320773662916632) (lf 95669055742090) (lf 95669055742090)) (node (lf 981896882577490058) (lf 981896874993221690) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1144045712428351662) (lf 16845832280) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112711552868493) (lf 9329000488) (lf 7453376408669798318116) (lf 112711552868493)) (node (lf 12953460911) (lf 1026915279751708712) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573321) (lf 9371864833728054919240) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105595) (lf 130851011411976) (lf 2105595) (lf 2105595))) (node (node (lf 10268876947) (lf 125351036928011) (lf 10268876947) (lf 10268876947)) (node (lf 69823350956091) (lf 7527091331768779194412) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577569822) (lf 1144037459111002208) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293455) (lf 93467883945996) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 119856096428122) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 100062672142390) (lf 15369543875) (lf 15369543875)) (node (lf 13208400242012120989734) (lf 138001058578458) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3522875) (lf 7453178242589612261398) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 12752191550) (lf 10000343173)) (node (lf 11068532859376786243596) (lf 1143997876692008984) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724082885) (lf 1117015860944044090) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 1130534361642156102) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 1008900883859898412) (lf 909828290939273254) (lf 647215)) (node (lf 20669939732) (lf 112155286781992) (lf 20669939732) (lf 20669939732)) (node (lf 14765555860) (lf 9150620998433449492552) (lf 14765555860) (lf 14765555860)) (node (lf 14093884496544902529118) (lf 6494019600652427411464) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253401) (lf 981890281211904064) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 7527136367765052981292) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587295) (lf 1130494775062216712) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 828753600296828940) (lf 3391773) (lf 3391773))) (node (node (lf 15235113123) (lf 1144037459983581280) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 900819988146356278) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504023753) (lf 16845946950) (lf 15504023753) (lf 15504023753)) (node (lf 3293511) (lf 7674638250666331865110) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 1008889888743620632) (lf 114362765934666) (lf 1237127)) (node (lf 3288719399) (lf 9371846792941266337816) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 9150485886046581620800) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 828739306377019400) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 900819990092513334) (lf 909828291610361904) (lf 7600842271574581133446)) (node (lf 100617327796375) (lf 1008916274136809512) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 8486529206778466173004) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018081) (lf 7453340364479616499720) (lf 17249018081) (lf 17249018081))) (node (node (lf 101165338624136) (lf 981894679258415176) (lf 101165338624136) (lf 101165338624136)) (node (lf 141300197744825) (lf 8486421102795223040044) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589652176) (lf 1130494775330652172) (lf 140752589652176) (lf 140752589652176)) (node (lf 3522857) (lf 90169885884436) (lf 3522857) (lf 3522857))) (node (node (lf 125355399856260) (lf 1144040757645852683) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 8412724203990356328502) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609034) (lf 1130500274633703462) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490139) (lf 6125057707475405668378) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 7453277323980437848090) (lf 548883)) (node (lf 26940786647049) (lf 774702702684110872) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979639883) (lf 1035933474257109050) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 138001058758704) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 352267) (lf 112155286634507) (lf 7674638258362913259556) (lf 352267)) (node (lf 1450033) (lf 1035911484293300248) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1026926275271098432) (lf 1712209) (lf 1712209)) (node (lf 16712130745) (lf 6493947543058389352456) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570256915) (lf 105562176487482) (lf 111063023157322) (lf 5570256915)) (node (lf 34638576050203) (lf 123152416636968) (lf 34638576050203) (lf 34638576050203)) (node (lf 761933) (lf 9371981937213971415130) (lf 761933) (lf 761933)) (node (lf 3227913) (lf 84671790792716) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 112157300195339) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 9150620983040286703660) (lf 13624729795) (lf 13624729795)) (node (lf 15369789605) (lf 138001058545686) (lf 15369789605) (lf 15369789605)) (node (lf 3473717) (lf 7453340371076686266388) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3539321) (lf 12349390886) (lf 1597603)) (node (lf 26941055131685) (lf 8486322012608304431128) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140427) (lf 112157300195386) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958065) (lf 1130514569895690302) (lf 1958065) (lf 1958065))) (node (node (lf 7527046280383705464964) (lf 819749693805658123) (lf 8781559996377811468324) (lf 7527046280383705464964)) (node (lf 12953460881) (lf 1144008871808172072) (lf 12953460881) (lf 12953460881)) (node (lf 15101206733) (lf 981894677043822664) (lf 15101206733) (lf 15101206733)) (node (lf 2105581) (lf 7010501413119470108680) (lf 2105581) (lf 2105581))) (node (node (lf 84022336846697872777953286) (lf 7114014727) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956063) (lf 819749697295401004) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195679) (lf 1117018059967381604) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 111060070252556) (lf 3227927) (lf 3227927))) (node (node (lf 2885984291) (lf 1144034160575987723) (lf 2885984291) (lf 2885984291)) (node (lf 13490495621) (lf 7527136373262611120182) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 1130514567479771162) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 10067050518) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 126452897726475) (lf 13960151120) (lf 11074117765)) (node (lf 97318390243469) (lf 8265006119719660945432) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 1144039658134208570) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 1130534361910591562) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 94567060553772) (lf 7231979452087373643814) (lf 1302673)) (node (lf 34638307581975) (lf 126450682773544) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577519767) (lf 9372062992111659581512) (lf 16577519767) (lf 16577519767)) (node (lf 141304358756543) (lf 7010555456314998652936) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 48929945329673) (lf 1026926274868150283) (lf 48929945329673) (lf 48929945329673)) (node (lf 1144019871287656622) (lf 9150449846254446313516) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 53332690018385) (lf 1130507969201946632) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 828759097855049740) (lf 3522845) (lf 3522845))) (node (node (lf 3020234789) (lf 125353654567012) (lf 3020234789) (lf 3020234789)) (node (lf 13893181639) (lf 8265060179407863906358) (lf 13893181639) (lf 13893181639)) (node (lf 2040037) (lf 16846143582) (lf 2040037) (lf 2040037)) (node (lf 3244363) (lf 7674755344256643710998) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133852274697) (lf 1116976279800709144) (lf 13959364688) (lf 40133852274697)) (node (lf 4228243499) (lf 918817893981454360) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 8412634137495366893632) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 81372987424776) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 918834384642424843) (lf 7674728336952530599984) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 1117002666804314152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 9150621000632472748108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248821441) (lf 7674728314962298044424) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107127827) (lf 1026930675532202056) (lf 6107127827) (lf 6107127827)) (node (lf 869299194305118384) (lf 8265123224305089069100) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778806339) (lf 1130512367516958732) (lf 6778806339) (lf 6778806339)) (node (lf 3260715) (lf 12349243412) (lf 3260715) (lf 3260715))) (node (node (lf 30239724216359) (lf 139647305891946) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039078920) (lf 9371954895824997842998) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 109412288176132714901618730) (lf 1130512369261789222) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408225) (lf 7453223280784909303834) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 101165405241370) (lf 1138821)) (node (lf 1333091880732491784) (lf 8043555118842196099096) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 99740291233317385855918090) (lf 918844280247222330) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584176538449985582) (lf 1130517867491098672) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1400971) (lf 123154362794024) (lf 909828290805055524) (lf 1400971)) (node (lf 35737416572945) (lf 9372062965723380514840) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 1116998268758081600) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007723) (lf 93467615510536) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 112155286781959) (lf 891820484265033796) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 1117018059967332392) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843421) (lf 8486529217773582450784) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 6493947545257412608012) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 1117004867103031372) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 9372062976718496792620) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 1130517865746268182) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408183) (lf 7674737328758622568468) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 11140792358) (lf 1409359877)) (node (lf 59926403964941) (lf 900803493190123544) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 1026940568519524410) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906513073) (lf 1130534361105285182) (lf 15906513073) (lf 15906513073))) (node (node (lf 253969) (lf 864785690750451723) (lf 7453250308979743342630) (lf 253969)) (node (lf 483379) (lf 981884780365135912) (lf 483379) (lf 483379)) (node (lf 123709085524113) (lf 8486511190180933402696) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941693) (lf 7674584199774221926408) (lf 1941693) (lf 1941693))) (node (node (lf 100615582834835) (lf 136348502523962) (lf 100615582834835) (lf 100615582834835)) (node (lf 96111964126363120197550110) (lf 918828887084318764) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862863) (lf 9372063008604333998182) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408153) (lf 6272631652368769122316) (lf 3408153) (lf 3408153))) (node (node (lf 11208532131) (lf 1035951066443415563) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 864791191127326774) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526599) (lf 16845668388) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506497) (lf 7453232285785140805654) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 83572212318232) (lf 12751405118) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 9371810764144247308312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 136347495776314) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056439) (lf 138003608223832) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 1116987274916986924) (lf 909818390100131878) (lf 1433739)) (node (lf 105015777091763) (lf 900825483422728232) (lf 105015777091763) (lf 105015777091763)) (node (lf 16510402710) (lf 981896876067078220) (lf 16510402710) (lf 16510402710)) (node (lf 9445881521099733975230) (lf 792708307113869320) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84122774184073) (lf 105560230330379) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019320927797406) (lf 8412616112101741101100) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401323098192) (lf 1130517864806744072) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 936849886958714892) (lf 3162407) (lf 3162407))) (node (node (lf 6778363941) (lf 1144039658134208523) (lf 6778363941) (lf 6778363941)) (node (lf 8486430125394151096454) (lf 9150503894947532996662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878750920) (lf 138001058660388) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490125) (lf 91269800181786) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328481320) (lf 7010510435711887654948) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 981868288764755992) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 9371864829330008408128) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 7453151213295266594824) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 1008906378532012043) (lf 936845485422542896) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1026932871938015272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 9372062994310682837068) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 7674755336560062316552) (lf 3227907) (lf 3227907))) (node (node (lf 86871821664394) (lf 1117002667811340360) (lf 86871821664394) (lf 86871821664394)) (node (lf 1153027620231119024) (lf 9150566939844758159404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 1130534357749841932) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 114359142055956) (lf 3440941) (lf 3440941))) (node (node (lf 88859811120685952419553286) (lf 774702701744554008) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 9371972910223507357750) (lf 14027399367) (lf 14027399367)) (node (lf 7315742765) (lf 1130525563401519142) (lf 7315742765) (lf 7315742765)) (node (lf 3375461) (lf 7231871359099246788634) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 7231889373497756303386) (lf 155653)) (node (lf 1035923583015338118) (lf 981868287690604568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 1144014369366818870) (lf 13490495625) (lf 13490495625)) (node (lf 1941709) (lf 1130511270018580522) (lf 1941709) (lf 1941709))) (node (node (lf 7379382255801213173892) (lf 105562176487464) (lf 7010528450110397169700) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 1008889886529028120) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 9150566950839874437184) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 7231799291609604079624) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 1035927978913873974) (lf 891820490707484740) (lf 14027202705)) (node (lf 105565532897432) (lf 1008926169741606952) (lf 105565532897432) (lf 105565532897432)) (node (lf 1126021967331803290) (lf 9371954915616207143002) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3350935) (lf 8781587002582412951560) (lf 3350935) (lf 3350935))) (node (node (lf 6241345557) (lf 1008918473160097803) (lf 6241345557) (lf 6241345557)) (node (lf 5033746499) (lf 9150593961442522431532) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 1130534358286712852) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211569) (lf 6494001592850987663380) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3252619) (lf 93469494558756) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 819738698957897752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043708269824413548682) (lf 109958276907066) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718383) (lf 138001998348358) (lf 17114718383) (lf 17114718383))) (node (node (lf 5167751181) (lf 126450682626059) (lf 7453367401470543560740) (lf 5167751181)) (node (lf 11215908654132547092496) (lf 918828887084204072) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12396644407632502259728) (lf 8412634141893413404744) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007725) (lf 111059801817096) (lf 1007725) (lf 1007725))) (node (node (lf 172051) (lf 119856096297018) (lf 1071964470836396100) (lf 172051)) (node (lf 35738356244535) (lf 139646433312808) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 9150621011627589025888) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 8781343810401557757964) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 1035947767908483083) (lf 14966579355) (lf 14966579355)) (node (lf 13490495683) (lf 1008906378532044854) (lf 13490495683) (lf 13490495683)) (node (lf 13208400242012121219142) (lf 1130494776270176282) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440955) (lf 6051225692985136201750) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 108863462883376) (lf 2483200005)) (node (lf 11068262641749675245580) (lf 1035911484024504344) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939109294114947084) (lf 1026943867054456890) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153052362329948336) (lf 1130514570432561222) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 647179) (lf 918828891312324652) (lf 792724799788285990) (lf 647179)) (node (lf 12282388627) (lf 1116992771199516712) (lf 12282388627) (lf 12282388627)) (node (lf 1802436) (lf 1026930673317609544) (lf 1802436) (lf 1802436)) (node (lf 69826975227967) (lf 7305658325498614562824) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12282159251) (lf 900825487650652224) (lf 12282159251) (lf 12282159251)) (node (lf 106115691372703) (lf 1116987273641410604) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612367) (lf 1130488177992351752) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244315) (lf 7453223273088327909388) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 1117015862219309152) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 8265042165009354391606) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870067985174806694) (lf 2056376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 7674611229068567592982) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 918817895927611416) (lf 111063962566726) (lf 319495)) (node (lf 8707709976289488437388) (lf 8486403077401597247512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 8412616123096857378880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 6051162634893771505672) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 100064886734902) (lf 909828291207708714) (lf 1433759)) (node (lf 135802505339063) (lf 1116998268757737512) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426767385) (lf 1008918473831350348) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067233) (lf 936849886690279432) (lf 17249067233) (lf 17249067233))) (node (node (lf 101165338640532) (lf 918844284206678088) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115691421881) (lf 8043699245025388494892) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589668572) (lf 16845471756) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 8781559983183671934988) (lf 3326247) (lf 3326247))) (node (node (lf 94569074278532) (lf 1117019159478976523) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 981884781439172662) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076801099) (lf 1130525563267301412) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359067) (lf 111061009776666) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 765696604954247194) (lf 286731)) (node (lf 26940786663461) (lf 83569997578264) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 981890277923356730) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906480301) (lf 138000118513706) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 109955994943499) (lf 7231916400593078714404) (lf 1138699)) (node (lf 16040452263) (lf 1026904285038542872) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1008911876761583680) (lf 16040714439) (lf 16040714439)) (node (lf 25233924214) (lf 84671522357256) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570207763) (lf 1116992772206690358) (lf 936857586492899398) (lf 5570207763)) (node (lf 1116998273120780440) (lf 1117012562409111592) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 761947) (lf 9371972930014716657754) (lf 761947) (lf 761947)) (node (lf 3383707) (lf 5682272791614206427148) (lf 3383707) (lf 3383707))) (node (node (lf 156136825372684) (lf 1035940073541779532) (lf 156136825372684) (lf 156136825372684)) (node (lf 13356277955) (lf 9150611975841031946284) (lf 13356277955) (lf 13356277955)) (node (lf 13134568224772871192612) (lf 1130494776001740822) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375413) (lf 8781397857995132813332) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3449251) (lf 11006574628) (lf 1597579)) (node (lf 94569476931722) (lf 8043600154838469885976) (lf 94569476931722) (lf 94569476931722)) (node (lf 981897982089117834) (lf 1008918473160097850) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958125) (lf 138003608961118) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835717) (lf 136348502523944) (lf 7674737337554715590692) (lf 112711552835717)) (node (lf 106114751766673) (lf 1035922479140667432) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206735) (lf 8265123239698251857992) (lf 15101206735) (lf 15101206735)) (node (lf 2056429) (lf 6272631650169745866760) (lf 2056429) (lf 2056429))) (node (node (lf 10268876933) (lf 125353654517818) (lf 10268876933) (lf 10268876933)) (node (lf 35738356211759) (lf 8043600165833586163756) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321435) (lf 9372063005305799114848) (lf 15101321435) (lf 15101321435)) (node (lf 3326223) (lf 12349177868) (lf 3326223) (lf 3326223))) (node (node (lf 999903581552459926) (lf 1117012562409111563) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13758963909) (lf 1116992771199549494) (lf 13758963909) (lf 13758963909)) (node (lf 16040911075) (lf 1130507970409906202) (lf 16040911075) (lf 16040911075)) (node (lf 3211583) (lf 12349259798) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 13154844740) (lf 11074084997)) (node (lf 97318390292645) (lf 7379562404179991855128) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1144037459110920250) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 1130517869235929162) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708683) (lf 936849888703545382) (lf 81605370723245044590002182)) (node (lf 169328146415636) (lf 119852807700520) (lf 169328146415636) (lf 169328146415636)) (node (lf 14765555860) (lf 9371981927318366765128) (lf 14765555860) (lf 14765555860)) (node (lf 14093884496544902529086) (lf 828755799051681800) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 13745439023113) (lf 1008911876090232843) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 8043645201829859950636) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 1130496974085505032) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440925) (lf 828755799320117260) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 1035953267681312868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 9150485880549023481910) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040039) (lf 16845979722) (lf 2040039) (lf 2040039)) (node (lf 3342663) (lf 909828289865531414) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 1026904286984699928) (lf 13556711498) (lf 1368199)) (node (lf 4228259887) (lf 8043699234030272217112) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 9371846814931498893376) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 7231754255613330292744) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 900819990360948790) (lf 101166881636400) (lf 1187857)) (node (lf 105015642742935) (lf 1026930672914726952) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1026932872340865100) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 7674701293364533772296) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 918828889097732140) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 1130496974353940492) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 91269397528596) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 136347495776267) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 8486511180285328752694) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 138001058676774) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539291) (lf 6272631660065350516762) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 855785094605422618) (lf 548899)) (node (lf 1333091880732508196) (lf 7084324427007554584600) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 58829979607107) (lf 105560230330426) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 1130507971886301232) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 614411) (lf 112159514787880) (lf 792723700276658212) (lf 614411)) (node (lf 35737416622121) (lf 9150620972045170425880) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 9150611986836148224064) (lf 44535523156041) (lf 44535523156041)) (node (lf 140754200477880) (lf 7674539163777948139528) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10134659219) (lf 105557411708939) (lf 1071971072872398928) (lf 10134659219)) (node (lf 32439015923739) (lf 1117015860944044072) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 1117012562409242714) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 6051225687487578062860) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 112159515033676) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 9371981911925203976236) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 1130507970141470742) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506485) (lf 7453367392674450538516) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 104464745218086) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 819738702179123224) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162635) (lf 1117004865827602490) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040730801) (lf 1130517868430622782) (lf 16040730801) (lf 16040730801))) (node (node (lf 918828891648401546) (lf 819749699509993516) (lf 936838888352776228) (lf 918828891648401546)) (node (lf 864788446912544912) (lf 100059450884136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 9150566955237920948296) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105565) (lf 7231862342004387381256) (lf 2105565) (lf 2105565))) (node (node (lf 10256524826167014998022) (lf 7114014731) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576148527) (lf 9150404810258172526636) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321423) (lf 1144039658134257764) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 114358605185036) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 1144034161448697946) (lf 2886000675) (lf 2886000675)) (node (lf 15369609413) (lf 8043645207327418089526) (lf 15369609413) (lf 15369609413)) (node (lf 16040911015) (lf 1130517866014703642) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 6272631657866327261206) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 83565568262155) (lf 1507416) (lf 13221601413)) (node (lf 103915728511117) (lf 8412580072309605793816) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 126450951569466) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 138002668650576) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 94565113888779) (lf 7674728331454972461094) (lf 1433745)) (node (lf 11437512784544503578662) (lf 7114014760) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16510599366) (lf 8265123241897275113548) (lf 16510599366) (lf 16510599366)) (node (lf 140203773386943) (lf 7231916385199915925512) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1261056275853262868) (lf 1026926277485690944) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1144019871287656606) (lf 7527172396562072010796) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12986944728738600517712) (lf 1130511267736879112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 882806691430170636) (lf 3195173) (lf 3195173))) (node (node (lf 55528357437477) (lf 1117018060974129252) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503794375) (lf 8412634131997808754742) (lf 15503794375) (lf 15503794375)) (node (lf 1876169) (lf 16846274670) (lf 1876169) (lf 1876169)) (node (lf 3293515) (lf 8781559988681230073878) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40134926016521) (lf 94560953106439) (lf 15972810840) (lf 40134926016521)) (node (lf 7449468971) (lf 9150503878454858579992) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 8486421113790339317824) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 6051198663690790535176) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 918834388870463542) (lf 882802289893998640) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 1144024264971190312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 9371981929517390020684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 882780299661443080) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 1035937874518523976) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545776) (lf 8412697176895033917484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181492323) (lf 1130514566540247052) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 104463537258516) (lf 3309867) (lf 3309867))) (node (node (lf 56628540153895) (lf 1144050653854679160) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455614661) (lf 8486529194683838267446) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1130514568285077542) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 6272640667264605274138) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1071957876719599642) (lf 1204357)) (node (lf 1400875) (lf 8412490000317058220056) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 981894675969933370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538181550126) (lf 138000521166896) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1663115) (lf 123151745089547) (lf 936849888569327652) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 819749693805658152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750363153) (lf 1144019866924957760) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007707) (lf 96766150443016) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 112155286781963) (lf 8191246189211708604484) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 1144039658134208552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305037) (lf 1026943867457142880) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 828747003226963980) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 1008926169741606923) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715075) (lf 864791188308705334) (lf 55530236715075) (lf 55530236715075)) (node (lf 1062975421309026468) (lf 1130525562327777302) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424567) (lf 7674755343157132083220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 12349423658) (lf 2483101701)) (node (lf 26941055082509) (lf 918817891968040984) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 1035947767908483130) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105553) (lf 1130512371275055172) (lf 2105553) (lf 2105553))) (node (node (lf 385041) (lf 864785695783780396) (lf 828759099599880230) (lf 385041)) (node (lf 417827) (lf 1008906378532012072) (lf 417827) (lf 417827)) (node (lf 15101206673) (lf 1008916274808094792) (lf 15101206673) (lf 15101206673)) (node (lf 1810621) (lf 738665111585325064) (lf 1810621) (lf 1810621))) (node (node (lf 10268893331) (lf 136347495383051) (lf 10268893331) (lf 10268893331)) (node (lf 96114251527134608856825886) (lf 981879282807029804) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202833862815) (lf 1144050653250650218) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424537) (lf 6493992581253686394892) (lf 3424537) (lf 3424537))) (node (node (lf 11476967587) (lf 1035951068926492768) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 9150449851752004452406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127008828350631) (lf 16845684774) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522881) (lf 7674593214670058078230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 864774695634010123) (lf 122058542137406) (lf 7231862348606289805445)) (node (lf 8707709976289488486564) (lf 7527172385566955733016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 139646433312826) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 138004682096728) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 1144008871808172039) (lf 936839987864404006) (lf 1695883)) (node (lf 101717107957927) (lf 918839882200645672) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830006422) (lf 9150566957436944203852) (lf 135254830006422) (lf 135254830006422)) (node (lf 9445881521099197104318) (lf 855785093397463048) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101715094462613) (lf 105562445267008) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 8486403088396713525292) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 1130525561388253192) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211559) (lf 7453340366678639755276) (lf 3211559) (lf 3211559))) (node (node (lf 6778298373) (lf 126450951569419) (lf 6778298373) (lf 6778298373)) (node (lf 1646665) (lf 9371864823832450269238) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 1130507971080994852) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178833) (lf 93468823470106) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605864921497911300) (lf 100059182333963) (lf 7305658340891777351716) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 9150566928849641881624) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 8265123235300205346880) (lf 14027448523) (lf 14027448523)) (node (lf 17114783975) (lf 5682272789415183171592) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 1008906381418037302) (lf 891817192172601406) (lf 11879456909)) (node (lf 106115288719513) (lf 1035940071326973992) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967399051466) (lf 8412724223781565628506) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3252619) (lf 909801897425715208) (lf 3252619) (lf 3252619))) (node (node (lf 119857371897994) (lf 1117002668079775816) (lf 119857371897994) (lf 119857371897994)) (node (lf 1153027620096901296) (lf 9371927868729675431980) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007363) (lf 1130488178797658132) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 9932832788) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952352403462) (lf 819738698689347608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 1035927976967716918) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693645) (lf 1130534359494672422) (lf 7315693645) (lf 7315693645)) (node (lf 3391845) (lf 7453232287984164061210) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 7305676349792728727578) (lf 286725)) (node (lf 1035927981061849222) (lf 1008889885857480728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399305) (lf 9372062982216054931510) (lf 14027399305) (lf 14027399305)) (node (lf 1941677) (lf 1130512369530224682) (lf 1941677) (lf 1941677))) (node (node (lf 900799099506311300) (lf 105557411561483) (lf 7453250307880231714852) (lf 900799099506311300)) (node (lf 12819226795) (lf 9150593950447406153752) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 9371927879724791709760) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 7453160220494521352200) (lf 2023607) (lf 2023607))) (node (node (lf 936845489248239752) (lf 100062672109575) (lf 909834889216999492) (lf 936845489248239752)) (node (lf 136352328261814) (lf 1026940568519524392) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 8486529214475047567450) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 81373255860236) (lf 3449251) (lf 3449251))) (node (node (lf 6241345549) (lf 1008918476045942860) (lf 6241345549) (lf 6241345549)) (node (lf 5570617411) (lf 9371954890327439704108) (lf 5570617411) (lf 5570617411)) (node (lf 1603340847750594628) (lf 1130488178931875862) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3244337) (lf 7231871355800711905300) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3375481) (lf 96768029491236) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 7084369463003828371480) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 1117002666804314170) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140203773452495) (lf 138002266783818) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017446539126980612) (lf 9060565032) (lf 7674728330355460833316) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 981879282806915112) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 918844282260521032) (lf 123709085573325) (lf 123709085573325)) (node (lf 893021) (lf 114358336749576) (lf 893021) (lf 893021))) (node (node (lf 204821) (lf 123154362794042) (lf 936857580050448454) (lf 204821)) (node (lf 35738356244527) (lf 1144050653250650152) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451359) (lf 9371981940512506298464) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 90169349013516) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 1035947770391609434) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 1026920777309962294) (lf 13758931139) (lf 13758931139)) (node (lf 13208400242012121219110) (lf 1130496975293464602) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473723) (lf 6272586621870053474326) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 111062486171696) (lf 4630683653)) (node (lf 11068532859376786292772) (lf 83569997725720) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939107644646129676) (lf 1035951066443415610) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007735) (lf 1130517868967493702) (lf 1007735) (lf 1007735))) (node (node (lf 385055) (lf 981879286095626284) (lf 855785095410728998) (lf 385055)) (node (lf 100067571941522) (lf 1144014369366392872) (lf 100067571941522) (lf 100067571941522)) (node (lf 1802388) (lf 9150611991234194735176) (lf 1802388) (lf 1802388)) (node (lf 69826975096895) (lf 7674593206973476683784) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12282224791) (lf 900825483422728203) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117047) (lf 1144008871808286764) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612319) (lf 16845438984) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277083) (lf 7674584201973245181964) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 1144037459715145824) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 8412616117599299239990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 16845881406) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 7231916392896497319958) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 981868290979348504) (lf 114362497499206) (lf 581639)) (node (lf 1433647) (lf 900803495471939608) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 8486403099391829803072) (lf 1695823) (lf 1695823)) (node (lf 137455464104114) (lf 6272523563778688778248) (lf 137455464104114) (lf 137455464104114))) (node (node (lf 1695903) (lf 864791188308672523) (lf 101166478983210) (lf 1695903)) (node (lf 101717107859607) (lf 918844280247222312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956297240) (lf 9150593979034708475980) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 17249067201) (lf 101164197281800) (lf 17249067201) (lf 17249067201))) (node (node (lf 828746454143238280) (lf 918844284475113544) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691421873) (lf 8265060173910305767468) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564942032) (lf 738667312957390860) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408169) (lf 6124994653782087483412) (lf 3408169) (lf 3408169))) (node (node (lf 125355869642914) (lf 1117019160754192486) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 9150566945342316298294) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 114359544709146) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 8191120065332397817882) (lf 548875)) (node (lf 22542605918217) (lf 1116976278524985368) (lf 22542605918217) (lf 22542605918217)) (node (lf 50032947060803) (lf 1008911876090232890) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 1130525563669954602) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 109960491499560) (lf 7305703376888051138596) (lf 106507)) (node (lf 16040583343) (lf 9150611964845915668504) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 9150593972437638709312) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161176) (lf 6051225685288554807304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 1116992772475125814) (lf 108863999901766) (lf 1812127763)) (node (lf 136352328261784) (lf 1144034160575987752) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321741) (lf 1035947768177016922) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 6051207673089068548108) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873453092876) (lf 1035940071326973963) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 13624713411) (lf 9371972904725949218860) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750348836) (lf 1130496975025029142) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3391797) (lf 7231889370199221420052) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3473785) (lf 93469628776486) (lf 1335443)) (node (lf 95668988559498) (lf 8264961083723387158552) (lf 95668988559498) (lf 95668988559498)) (node (lf 1679437) (lf 1026932871938015290) (lf 1679437) (lf 1679437)) (node (lf 2105583) (lf 1130511271360757822) (lf 2105583) (lf 2105583))) (node (node (lf 774698310208405636) (lf 136348770959400) (lf 891802892078989348) (lf 774698310208405636)) (node (lf 12953460909) (lf 94565113888808) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 8412697192288196706376) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056413) (lf 6493992579054663139336) (lf 2056413) (lf 2056413))) (node (node (lf 83572884127876) (lf 126450682773515) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956087) (lf 8264961094718503436332) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 9150621013826612281444) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 104463000387596) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 1117012563684425818) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 1144014369366425654) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007367) (lf 1130511268944838682) (lf 15504007367) (lf 15504007367)) (node (lf 3244351) (lf 104463671476246) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13289062470) (lf 13221568645)) (node (lf 97318390292621) (lf 7527136356769936703512) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 125351439925306) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007715) (lf 138002265997386) (lf 1007715) (lf 1007715))) (node (node (lf 1187979) (lf 1035922481355735084) (lf 101166210547750) (lf 1187979)) (node (lf 20669825044) (lf 123151745237032) (lf 20669825044) (lf 20669825044)) (node (lf 16577716423) (lf 1117002666804592712) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544902398014) (lf 7674611221371986198536) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48929945346069) (lf 1008911878976176192) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551833759) (lf 8412580083304722071596) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 1130500272620437512) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 7305676342096147333132) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 1035953265466703883) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 9371846809433940754486) (lf 113812943986883) (lf 113812943986883)) (node (lf 1892553) (lf 16846028880) (lf 1892553) (lf 1892553)) (node (lf 3457353) (lf 882787996242837526) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1630343) (lf 1035911486239457304) (lf 122059347443786) (lf 1630343)) (node (lf 7449485359) (lf 8265060162915189489688) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 8043699256020504772672) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 7453115184498247565320) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 918834384642424839) (lf 1071957878195994672) (lf 1140957193)) (node (lf 135802505322647) (lf 1035937872303685672) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 9150611993433217990732) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105569) (lf 7305793433487435923464) (lf 2105569) (lf 2105569))) (node (node (lf 3959676955) (lf 1008916277022687304) (lf 3959676955) (lf 3959676955)) (node (lf 106115557171377) (lf 9150503889449974857772) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 1130507969470382092) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 93468420816916) (lf 3195179) (lf 3195179))) (node (node (lf 125355869642884) (lf 136348770959466) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 1008906379203444790) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261412394) (lf 1130507971215212582) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3277151) (lf 6493992588950267789338) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 909828290133966874) (lf 77978150488493595035746308)) (node (lf 1333088032240467976) (lf 7379472332187444281368) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99739700883462732043010058) (lf 1116998268757737530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 1130512369932877872) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155211) (lf 119852807553035) (lf 855785095276511268) (lf 1155211)) (node (lf 35737416605737) (lf 1116976278525526040) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412365) (lf 9371972915721065496640) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056315) (lf 90169080578056) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 105562444922938) (lf 130854232637528) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 1144037459110920232) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810651) (lf 1144034160576118874) (lf 1810651) (lf 1810651)) (node (lf 3293449) (lf 6125012663782550487052) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1117004866834595916) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1116987273641803820) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 1130512368188047382) (lf 15906676933) (lf 15906676933)) (node (lf 3522869) (lf 7674728321559367811092) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3219847) (lf 111061815083046) (lf 1089541)) (node (lf 24741897609229) (lf 9371765728147973521432) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1144026463994478650) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941713) (lf 138001460691006) (lf 1941713) (lf 1941713))) (node (node (lf 918828891447050372) (lf 94561892663307) (lf 828755801064947750) (lf 918828891447050372)) (node (lf 1466419) (lf 900819985864507432) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 9371927884122838220872) (lf 14027432081) (lf 14027432081)) (node (lf 2105533) (lf 7305649318299359805448) (lf 2105533) (lf 2105533))) (node (node (lf 10256632915856673923078) (lf 9329000506) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576148511) (lf 9371765739143089799212) (lf 34638576148511) (lf 34638576148511)) (node (lf 17114603743) (lf 9372063007504822370404) (lf 17114603743) (lf 17114603743)) (node (lf 3293463) (lf 9395961868) (lf 3293463) (lf 3293463))) (node (node (lf 3422904355) (lf 1026943869403299936) (lf 3422904355) (lf 3422904355)) (node (lf 13758931077) (lf 8265006136212335362102) (lf 13758931077) (lf 13758931077)) (node (lf 16577781959) (lf 1130525562596212762) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 828752501456273430) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 774702701744422923) (lf 14899675230) (lf 11074183301)) (node (lf 103915460010125) (lf 864774698452910104) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 1117019159478976570) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 1130525566220091472) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 94567328989228) (lf 882796792335859750) (lf 1695889)) (node (lf 11437512784544503578646) (lf 136347495383080) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14899789974) (lf 8412697194487219961932) (lf 14899789974) (lf 14899789974)) (node (lf 9445881521099734106334) (lf 7453277314084833198088) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1261056275853262856) (lf 1035933476472012864) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1144019871287591070) (lf 8043681230626878980140) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401457348696) (lf 1130512367248523272) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227941) (lf 891813890684928012) (lf 3227941) (lf 3227941))) (node (node (lf 2751766533) (lf 1117018059967332363) (lf 2751766533) (lf 2751766533)) (node (lf 15503777987) (lf 8486421108292781178934) (lf 15503777987) (lf 15503777987)) (node (lf 16711983305) (lf 1130494776941264932) (lf 16711983305) (lf 16711983305)) (node (lf 3391821) (lf 936831191771381782) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40134926082057) (lf 94567060045864) (lf 6272640672762163413028) (lf 40134926082057)) (node (lf 4228243495) (lf 8265123213309972791320) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 918839884214009920) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 6272559592575707807752) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957257) (lf 981884783653765174) (lf 891809489148756016) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 981896874993221672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584816600607743361050) (lf 1117004865827848268) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 7674737322161552801800) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 1035937872303685643) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231151800) (lf 8486484153190006341676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504023779) (lf 1130517865075179532) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 108861583835156) (lf 3326251) (lf 3326251))) (node (node (lf 88858040197222780681601030) (lf 1144050653250650123) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 1026920777712959542) (lf 13490512069) (lf 13490512069)) (node (lf 7315742821) (lf 1130517866820010022) (lf 7315742821) (lf 7315742821)) (node (lf 3490145) (lf 6494001596149522546714) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7453340374375221149722) (lf 1335429)) (node (lf 58827831877675) (lf 8486276976612030644248) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 1008916274136809530) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718439) (lf 1130525564072607792) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 125351036780555) (lf 101166076330020) (lf 1155085)) (node (lf 11215841098488869093392) (lf 94561892663336) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 9372062987713613070400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007675) (lf 12349145096) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 112159514787898) (lf 7674755369545411149892) (lf 12013756563)) (node (lf 12953559213) (lf 126450951569448) (lf 12953559213) (lf 12953559213)) (node (lf 1810637) (lf 9150612004428334268512) (lf 1810637) (lf 1810637)) (node (lf 3293453) (lf 7010456379322219577356) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 1008926172627337306) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 900819985864540214) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 8191264177221939052564) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 111062083518506) (lf 4630585349)) (node (lf 59926672416805) (lf 981868287690752024) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 119853881704506) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105521) (lf 1130517868833275972) (lf 2105521) (lf 2105521))) (node (node (lf 647185) (lf 900814492534374444) (lf 7231916401692590342182) (lf 647185)) (node (lf 417811) (lf 1026920777309929512) (lf 417811) (lf 417811)) (node (lf 8265082710607389065360) (lf 9150593976835685220424) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058959399813308) (lf 6494001586253917896712) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 100615985504407) (lf 136348770959418) (lf 100615985504407) (lf 100615985504407)) (node (lf 96114251527134608588390430) (lf 1008900880973905964) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967070927) (lf 1130480481410842632) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 828752500785184780) (lf 3490073) (lf 3490073))) (node (node (lf 12013838499) (lf 123152416636939) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9371810780636921724982) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 16845717546) (lf 135805726941383) (lf 135805726941383)) (node (lf 3547567) (lf 828755799991205910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 900803497418096664) (lf 108864805060676) (lf 1105927)) (node (lf 8707655931444491223180) (lf 8043681219631762702360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1144050653250650170) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 1130534363252768862) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 1144008872681259052) (lf 828759099868315690) (lf 1302663)) (node (lf 101717107957911) (lf 981890277923356712) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 9371927886321861476428) (lf 66526963769417) (lf 66526963769417)) (node (lf 9408965512754617893054) (lf 882806691161735176) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101715094462601) (lf 1116998269764829248) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 900814490588217388) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 1130534357481406472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227943) (lf 7453367388276404027404) (lf 3227943) (lf 3227943))) (node (node (lf 88255274378863047984037892) (lf 126453166194790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 8265123229802647207990) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084331) (lf 1130512369127571492) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211601) (lf 12349292570) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869320014209030) (lf 9060171816) (lf 7453232293481722200100) (lf 79791760605869320014209030)) (node (lf 11879702695) (lf 9371927857734559154200) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 8412697187890150195264) (lf 14027448519) (lf 14027448519)) (node (lf 2089207) (lf 82472499068936) (lf 2089207) (lf 2089207))) (node (node (lf 14026940557) (lf 1026920779659116598) (lf 909831590682116158) (lf 14026940557)) (node (lf 136902151184567) (lf 112157300195368) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126021967399051418) (lf 8486511200076538052698) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3260675) (lf 8191264170624869285896) (lf 3260675) (lf 3260675))) (node (node (lf 119857170497674) (lf 1144024265575612488) (lf 119857170497674) (lf 119857170497674)) (node (lf 1597507) (lf 8412724198492798189612) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 16845537300) (lf 15504007331) (lf 15504007331)) (node (lf 3506477) (lf 130851816718356) (lf 3506477) (lf 3506477))) (node (node (lf 127005875298467) (lf 83566776352792) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512009) (lf 9150620988537844842550) (lf 13490512009) (lf 13490512009)) (node (lf 7315693613) (lf 1130500274902138922) (lf 7315693613) (lf 7315693613)) (node (lf 3424613) (lf 6494019610548032061466) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 7453250302382673575962) (lf 548869)) (node (lf 1035927981531652230) (lf 1026904284635398168) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 936859236700815496) (lf 900825483422728250) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676941) (lf 1130514568553513002) (lf 15906676941) (lf 15906676941))) (node (node (lf 900803497552822404) (lf 109955994943495) (lf 828759099465662500) (lf 900803497552822404)) (node (lf 16040452267) (lf 9371954879332323426328) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 8412724209487914467392) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 7674521149379438624776) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 100062672109579) (lf 936856486981271620) (lf 1204243)) (node (lf 1116998273120780440) (lf 1035947767908483112) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321755) (lf 1026940568922259546) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 6124985642184786214924) (lf 3514795) (lf 3514795))) (node (node (lf 156132396138508) (lf 1026932871938015243) (lf 156132396138508) (lf 156132396138508)) (node (lf 5570650179) (lf 8486529189186280128556) (lf 5570650179) (lf 5570650179)) (node (lf 1603340847750594596) (lf 16845553686) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3309873) (lf 7453232284685629177876) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3408249) (lf 12349374500) (lf 1204363)) (node (lf 783720904639398026) (lf 7379517368183718068248) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 1144024264971190330) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140203773452463) (lf 138002669437008) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95117487743109) (lf 7113867275) (lf 882795692824231972) (lf 95117487743109)) (node (lf 11879702701) (lf 1008900880973791272) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 9150503904843137646664) (lf 14027448525) (lf 14027448525)) (node (lf 208915397443676) (lf 9127526408) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 172037) (lf 123154631229498) (lf 999907975236354118) (lf 172037)) (node (lf 35738356244511) (lf 7379517379178834346028) (lf 35738356244511) (lf 35738356244511)) (node (lf 105785658228184424664121374) (lf 1117015860944126048) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 91268860657676) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 119853881704459) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1035927976698921014) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400238163494748198) (lf 1130500273828397082) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506491) (lf 828747003898052630) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 11811881008) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 1116976278525132824) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114897932) (lf 123152416636986) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974947) (lf 1130525565549002822) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 1008900880973791243) (lf 882806693175001126) (lf 647199)) (node (lf 20669939748) (lf 109955995090984) (lf 20669939748) (lf 20669939748)) (node (lf 1605780) (lf 9371972920119112007752) (lf 1605780) (lf 1605780)) (node (lf 69826438225983) (lf 747672310840082440) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6715326495144419672198) (lf 981890277923356683) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200686117039) (lf 7379562415175108132908) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587343) (lf 1130493675550572552) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 8781388846397831544844) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 1144037459110920203) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 8486403093894271664182) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16711999717) (lf 16845930564) (lf 16711999717) (lf 16711999717)) (node (lf 3260743) (lf 7453277321781414592534) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 1008889885857349643) (lf 13288276038) (lf 1122439)) (node (lf 3288719403) (lf 9150485864056349065240) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 900825485704495168) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 6493884492663606050824) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 864791193341919286) (lf 891813893100847152) (lf 1695919)) (node (lf 105015642841239) (lf 981894675969933352) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 9371954907919625748556) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 1071957875511640072) (lf 2105593) (lf 2105593))) (node (node (lf 101165338640520) (lf 981894678989979720) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115691389105) (lf 8412634126500250615852) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668560) (lf 1130493675819008012) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457321) (lf 84672327663636) (lf 3457321) (lf 3457321))) (node (node (lf 1026915284114751620) (lf 1144040758250029158) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 9371927874227233570870) (lf 48933166964745) (lf 48933166964745)) (node (lf 58830516477995) (lf 1130496976098770982) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473755) (lf 10335485978) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 7231916395095520575514) (lf 286739)) (node (lf 26940786663433) (lf 1143997876691861528) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 1026926274868150330) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 1130534359763107882) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 221195) (lf 112159246352424) (lf 7453277329477995986980) (lf 221195)) (node (lf 8781505959783715651750) (lf 9371972893730832941080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 9371954901322555981888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 25233924184) (lf 6125012661583527231496) (lf 25233924184) (lf 25233924184))) (node (node (lf 3422773267) (lf 1144014370239397942) (lf 936859785516154954) (lf 3422773267)) (node (lf 34638576115739) (lf 1026943867054456872) (lf 34638576115739) (lf 34638576115739)) (node (lf 794717) (lf 9150621008329054142554) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 7453160222693544607756) (lf 3211529) (lf 3211529))) (node (node (lf 156136825323532) (lf 1035940073810214988) (lf 156136825323532) (lf 156136825323532)) (node (lf 15235326147) (lf 1035922479409578028) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 1130500273559961622) (lf 15369789637) (lf 15369789637)) (node (lf 3424565) (lf 7231916391796985692180) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3506553) (lf 96768163708966) (lf 1597587)) (node (lf 1417261) (lf 8412535036313332006936) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1035940071326974010) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958097) (lf 1130512370872401982) (lf 1958097) (lf 1958097))) (node (node (lf 918813498284261508) (lf 139646432772107) (lf 7674755351953225105444) (lf 918813498284261508)) (node (lf 11879686289) (lf 1116987273641295912) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 8486484168583169130568) (lf 14027432137) (lf 14027432137)) (node (lf 2056381) (lf 828752500516749320) (lf 2056381) (lf 2056381))) (node (node (lf 1237015) (lf 126453166161978) (lf 1237015) (lf 1237015)) (node (lf 69823350956079) (lf 8412535047308448284716) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862875) (lf 9371981942711529554020) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211543) (lf 108861046964236) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 1144034161180262490) (lf 2617548835) (lf 2617548835)) (node (lf 15369576645) (lf 7379562420672666271798) (lf 15369576645) (lf 15369576645)) (node (lf 15504007335) (lf 1130512368456482842) (lf 15504007335) (lf 15504007335)) (node (lf 3277119) (lf 111060741341206) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 9328607239) (lf 13557497930) (lf 10000375941)) (node (lf 95119232770189) (lf 8043645190834743672856) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1117018059967332410) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007667) (lf 1130525565817438282) (lf 1007667) (lf 1007667))) (node (node (lf 1187975) (lf 1035922481624170540) (lf 1071957877524906022) (lf 1187975)) (node (lf 1499191) (lf 125351036928040) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 1144024264971468872) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544365527102) (lf 828759097586614280) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 48929945346057) (lf 1026926277217255488) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144030826654) (lf 864785693569187884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690051161) (lf 138001058430984) (lf 53332690051161) (lf 53332690051161)) (node (lf 3490077) (lf 7453250294686092181516) (lf 3490077) (lf 3490077))) (node (node (lf 2751766563) (lf 125351439925259) (lf 2751766563) (lf 2751766563)) (node (lf 13490512067) (lf 8043699250522946633782) (lf 13490512067) (lf 13490512067)) (node (lf 16711999689) (lf 2056280) (lf 16711999689) (lf 16711999689)) (node (lf 3195211) (lf 7453376400973216923670) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 1116976279532273688) (lf 130855440597066) (lf 1122313)) (node (lf 3154468903) (lf 8412634115505134338072) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 8265060184905422045248) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 7674476113383164837896) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 918834388602028086) (lf 7231979457584931782704) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 109958276907048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 9371972922318135263308) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105537) (lf 7453367386077380771848) (lf 2105537) (lf 2105537))) (node (node (lf 6107160603) (lf 1026930675263766600) (lf 6107160603) (lf 6107160603)) (node (lf 141300197695665) (lf 9371864818334892130348) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 1130511268005314572) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 96766955749396) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 139646433312779) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 9150593966940080570422) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288167125515646877738) (lf 1130511269750145062) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3318163) (lf 828752501724708890) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 936849887898239002) (lf 1106053)) (node (lf 1333091880732508168) (lf 7527046284777389129752) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 99740291179273090748661770) (lf 1144019866924613690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 1130514568956166192) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269899) (lf 119856096297000) (lf 891813892295540772) (lf 1269899)) (node (lf 35737416605713) (lf 1143997876692402200) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 9150620994035402981440) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040507) (lf 91268592222216) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 109960491499578) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 125351439925288) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853197) (lf 9372063002007264231514) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 6272586616372495335436) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 1117004865827602443) (lf 6375596059) (lf 6375596059)) (node (lf 1017924579749298371) (lf 1144008871808679980) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 15369543845) (lf 1130514567211335702) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 8781532965983954173972) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3375485) (lf 114360350015526) (lf 872488965)) (node (lf 59926403964965) (lf 864774695634288664) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 1008926169741606970) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941681) (lf 1130525565012131902) (lf 1941681) (lf 1941681))) (node (node (lf 139275) (lf 94567328596012) (lf 7231889380094826070054) (lf 139275)) (node (lf 450611) (lf 918834384642424872) (lf 450611) (lf 450611)) (node (lf 15101206729) (lf 8412724213885960978504) (lf 15101206729) (lf 15101206729)) (node (lf 1941725) (lf 7453223270889304653832) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 136347495383047) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705591) (lf 900814488306401324) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321375) (lf 1117019159479009382) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 6125057699778824273932) (lf 3326231) (lf 3326231))) (node (node (lf 6644129827) (lf 1035951068658057312) (lf 6644129827) (lf 6644129827)) (node (lf 125907840311429) (lf 8412580088802280210486) (lf 125907840311429) (lf 125907840311429)) (node (lf 15503777959) (lf 1130534358689366042) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 7231871356900223533078) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 819738704393715736) (lf 111063425695806) (lf 13221666949)) (node (lf 130303739076749) (lf 9150449835259330035736) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1144040757645852730) (lf 121509793800333) (lf 121509793800333)) (node (lf 13651140118577370775602) (lf 1130534362313244752) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1302667) (lf 1116987273641295883) (lf 891803991590617126) (lf 1302667)) (node (lf 11437512780695877238806) (lf 139646432919592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16510599318) (lf 8486484170782192386124) (lf 16510599318) (lf 16510599318)) (node (lf 9445881521099734106302) (lf 7674638242969750470664) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1261056275853246472) (lf 1035933476740448320) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9371810785588483047582) (lf 8265042159511796252716) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457348688) (lf 1130514566271811592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309861) (lf 909828289194442764) (lf 3309861) (lf 3309861))) (node (node (lf 6778331173) (lf 1117018061242564708) (lf 6778331173) (lf 6778331173)) (node (lf 15503843527) (lf 918834386655871030) (lf 15503843527) (lf 15503843527)) (node (lf 2040009) (lf 1130500274499485732) (lf 2040009) (lf 2040009)) (node (lf 3457357) (lf 90170288537626) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79790579942186610048679940) (lf 94560953106443) (lf 828753601907441700) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 8412697165899917639704) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 9150503900445091135552) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 828743704423596040) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 909823887658270768) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 1008918473160097832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350171) (lf 1144026463994724428) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 891787498916200456) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 109960491778120) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231151792) (lf 981879283881033772) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369789635) (lf 1130525561656688652) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 111060607123476) (lf 3375405) (lf 3375405))) (node (node (lf 88859811084653856798556166) (lf 1144050654123114616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 9150611981338590085174) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 137999850078246) (lf 7315742797) (lf 7315742797)) (node (lf 3514795) (lf 828753601236353050) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 7453376403172240179226) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 774702705905336344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 1026930672914726970) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 1130534360165761072) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740152582149) (lf 125353654517800) (lf 1071957877390688292) (lf 24740152582149)) (node (lf 11215908654132681342992) (lf 864785690750451752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 8043699260418551283784) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089211) (lf 107761266884616) (lf 2089211) (lf 2089211))) (node (node (lf 801725406134829203) (lf 119855827861562) (lf 936856480538820676) (lf 801725406134829203)) (node (lf 12886450348) (lf 1117019159478976552) (lf 12886450348) (lf 12886450348)) (node (lf 1826911) (lf 9371972933313251541088) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 7453178237092054122508) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 1026940571136852058) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 918834384642457654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 16845586458) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359035) (lf 8781559987581718446100) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 11409227818) (lf 2483134469)) (node (lf 59926672416781) (lf 1008889885857628184) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 1117012562409111610) (lf 59928820162573) (lf 59928820162573)) (node (lf 1712305) (lf 1130525565414785092) (lf 1712305) (lf 1712305))) (node (node (lf 253963) (lf 900814488306286603) (lf 7305703377987562766374) (lf 253963)) (node (lf 3959873587) (lf 1035927976698888232) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 9371954905720602493000) (lf 6107586627) (lf 6107586627)) (node (lf 2089087) (lf 828753600028393480) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 139646432919563) (lf 10671562903) (lf 10671562903)) (node (lf 96114251522628260181950494) (lf 1026915279751823404) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587355) (lf 1130484879457419272) (lf 17114587355) (lf 17114587355)) (node (lf 3162395) (lf 7010501415318493364236) (lf 3162395) (lf 3162395))) (node (node (lf 15235063971) (lf 1117015861950873696) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 7527172402059630149686) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143297191) (lf 16845766704) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195205) (lf 7231889371298733047830) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 900803493189845003) (lf 111063828348996) (lf 73735)) (node (lf 8707709976289488486540) (lf 8265042148516679974936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 7527172407557188288576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056419) (lf 5682227753418909384712) (lf 2056419) (lf 2056419))) (node (node (lf 1433735) (lf 100059450884103) (lf 7231916403891613597738) (lf 1433735)) (node (lf 105015777091751) (lf 1026926274868150312) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287234073) (lf 8412724216084984234060) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067257) (lf 891813890416492552) (lf 17249067257) (lf 17249067257))) (node (node (lf 101715094446217) (lf 1116998270033264704) (lf 101715094446217) (lf 101715094446217)) (node (lf 21475369022) (lf 9150485875051465343020) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564942032) (lf 1130485979237498892) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 7453376395475658784780) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 1117019159478976519) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 8412697182392592056374) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930565173323) (lf 1130514568150859812) (lf 59930565173323) (lf 59930565173323)) (node (lf 3342673) (lf 104463939911706) (lf 3342673) (lf 3342673)))) (node (node (node (lf 110511187435657) (lf 3892641803) (lf 747687704002871332) (lf 110511187435657)) (node (lf 12819243183) (lf 8412724187497681911832) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 8486484164185122619456) (lf 14966989007) (lf 14966989007)) (node (lf 17114783927) (lf 6124994647185017716744) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456905) (lf 1026920777309929483) (lf 936853188446388286) (lf 11879456905)) (node (lf 136901614297241) (lf 1117004865827602472) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029609626) (lf 1008926170412744794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 8781559980984648679432) (lf 3293443) (lf 3293443))) (node (node (lf 981871590588432522) (lf 1144024265844047944) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 8486511174787770613804) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 1130511268542185492) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522861) (lf 7674584206371291693076) (lf 3522861) (lf 3522861))) (node (node (lf 127005875364007) (lf 900803493189976088) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 9371981917422762115126) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 138001058709546) (lf 7315497005) (lf 7315497005)) (node (lf 3457381) (lf 828755800259641370) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p40696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7e35786a90d3e198432c82f506f60d4294ec38307954a6e03181f5243e06b46fe828504594a66350847308ee4a5e70b919f1c2905fe04b817ea52b467c723527b820e043491e8da4a4d7374c935927b1b854a4e03b8003026145ae025916aa52303dc236829ea51f1c64946c8350f054a060248080a4f749640f6828900d61a8434f82df06b2080406b80e50352068401881b9085636fc6de8dcb24f608c41198d66a4d70a24035926b03724a046e1528b90461cc2944c8230e4949f606587250f0f1bec3988136853f032c394829f0e021e1a93bc193032e366a93ac007078949ce04780911b4949c602881e2a4d70a2404a926b00d6374c35786ab0d3e198412d927d24e60d541ac835b05be0bac93880e9244a49d493f811f24ee37fc6c88e111b5209cc0c9808f08ca025432f8061243a03dc0798e271a9e011c23d847d016246142298396a4ef384493b8dd8a4ff025490c5277846237fa396c8330e5949d634f828906b20b7c93b804724e949ce93e86af0d560a2404a926b04b601ac0688db924fe080416f9273250f011c056527fa4fe36fa922c06124894a160a48080a4ff374c144809524d649f493f81a1034a06a40c880e50d5e1aac12d806b04624a0494280950d4203dc93d8dcd2466372a942c27301224a143c086f50e423644715806108f2032a942c27305394a0e144806b25030b7c100527f851201ac10082df1bfd49f635786ab05120254935825b003a49dc06880aca4f71a842f28b771b3e49e62758dd0a4ef1abc3558289012a49ac12d869f06b20b7c93880aca4eb3764939ce110422353a938c6af0d521a7c0689204a4df1a7c10e8ad70c1e2b42936c69f155a2ac43078aaaa4d7070411643f387e60eea934c69f06ce0b7c1a85267a32e0a6a932c26900c61a7c065921d0e4a0d6c37d83510eba0b3c0fa5263832604c2930c29b232e07d292fc8330eb149760338080a4b720d43a052598d5e1aac92bc25f04c6495604c828524a1494e1319251837608b2927c8330f814936065872524971bec3e283c2a49320d439152078d5e1aa434f9206a427198432c806900d60bd4909524781a20aca922c10d2487032c39292418df61cc4099523f80a2025407c80aca47b06848ff523b80a202b291cc15f010148de40c875ea46b04c403b872d10661c320f6c09903d948ce2258426a2ef026c8bb52318e021d82917d19f09b548b60238080a4572124914c83b1019489e3b080cb0e021ca20bfc6a102fd07b6142822883cb079400e81eca44b1a84911c09702f5488604b817ea43f06cc0fa417f823205fa90ec29b2437032c3c088330e41486602780aca42f1a8423a8471242b39248cf8e50a4271a7c06e80df06b148461ac81a9034a456a907c69f241b03440698358a41706e4100520980ce021a903c0d301fe48161bd8354a407007c01881e28803013420052018d961c2e422870b106f20dc35351ff8d4247f604b817ea27319a489c51fb8cb20f6424484d6a3f319a434543538cb213621a8c35301c60d428fbc6e10c3a1b5a8fac68505f6050416082f2a3e70eac3cec51d09851c26384879ca39f0c5c3cf870b104a1a2a0e2d1cf0f3d070e0e181c50cc947c62878554a3df050417a51ed82e606228f5c66923a547a641391e790761e328f2c4910c854756353855723aa20e28f1c1210591478633c86eb05fa1a4a8efc6690d1947768be8032a3b719c436647b38e161ecc1af51d986be0b548ebc7b30f2f211c3cb51d590761fc28e9c6970d991e3e336868a8e0b1e3c1af87050f6d474642291cf908e1e2a8e6c2c922ff1a9c8bf878ea39713148e4c121238f0adc16451c58c061af28e1c2b703e60b4a8e0c4b50c851cf634f86750dad1c1e383873ca37f01540f351bd8fd21fdc3d347e3908e1f8a8ddc7050f360b528dcd1b10cc946de3a591b590561e3a8d9c2b1055203a2315c62b0d7946c6016802f0afd46be1418226a35b147430383b308b146ae2a991a9905220ac3f951a78ce20cb416951a580ce03fc04051a3822e04b28d0c31d167145761c8915ca33f026c241839108554676089812ca33704b401681e8a3330a748cbc759232b20cc3c0519381a203542a5867d09b1464634f86e5231f0c7435e518d80da1a041ec518b90321cca8c4c06d0906461e1ec85b58b5a16d4332518581b6038401951838b1a460635387fd22ff20ac41e517d837a06fc332517b8d021354036848307b145e604d8d5b22ef12142155175891a03a28b9c51b08bd45c632d84d68943119c250516f8a42155a8b6c51b08c545ae0339169880a02128b3c6750d25459634f8c5aa2c7019c07f8084a2c3019c2018084a2bf20cc3ed515d8136120c211515b8cb2135a2aec55d0ab61af28accd5709d6356a8a9c09b071a454a8abc47d00da0fcc1c583d88803019c08084010109455603381010802020a8a9c44908f6108a8a8c6a706ba20e441d87b4a29f19b4270868ca29b142434d840f0bee452e27786a70fc645264238836a28f0a1c11451458d3617dc20785eca2871a2c2c39141904e1fee41d87faa27f1a9c3bd881d107d44f628d86bca2771a6c284840f09e912e628384f0895312a425c80e8a2731a2c3659137904a44d64238844a267137434751318cda1a32897c64b058d44b634e82bf06460c52895c1c105060822894c1f30425) (ReplayFast.packedGroup 6 0x4c8426253098d42025c984532f82fe456a996c773002a1fbc37f532b84fa0802994c68b264f1a9c413883b10711d9e40e8766a64b16dc26d53238cb2134a990c6a11b3e4c7e04b8dd8a63b361c0a78d44a6370ae498682c8a6334b2416453178d5e1aa40af8374a503034406e9280a62b056c1ba53118d5e1ab4354931106ed4c4e0bf8d86a62318cc2b2530f87661322986c7950f7a20c48fc530b84fa482a984cdd9260f1ab426253058d3e0d9c1a85241a4821dba8cac5690a951f9641d87e495c3048426247b3a5161dba3cfc7b30f3d20a641588288d1b1ca4065417b95a61a7c59186af0d5a1aa40bd832106520cdc5708ac106ea0bf417d8b21141619a415c919505921e543de88310d1a13842718b1115de4bbe25b8568a32b0494505417b91521a846e28d9f034205ea8b2c2b90591326e1ad8c9b25de45923b5c76b232a0a6a981cc1319371a7c9818323066e326a981c69f18060ca45dc52ef865a2ea2936c2b9058d499671884731c7148160d0835882ff067c0bf51cf812e1a846ecc11502f921ce15f8337062d2116423884523d5021e19086a10d2a1a7c04392051ba609b46ec8ab1153a2a94556887710e649b49778613155e19a42e6926526060ae48e7530382ea4b3490d53019b4a17946d85265a4261ab49038085009201342644dd98522481493580871bd6082c1078dd91a9e4994903c0d1240d499614886a90d5645ac3215205810e0a44357869f0d520a349329204a5d745646a15265851a021c14886590d3e03940d281a90c52499494f52d784ce09a46f3527b80c2383493d819b026d021e148808725be0a3491f86590d3e36ec03582df06b2081c0d492658b7e136a91fc69f034a0b841ac521981f249d28ffc0d101ae4862043c6ad23fe021c0af84c4a47b1a7c96b45258d3e0c0417f8350810f47fc292828d25d6019c34f8081010e03542e68628a3ff47fc29281ed259a48fc00d923d24e6499296bc35905f60d52958c069034a4c0a91fc1ed247e48f49398525259a47fc932cdbd2332083c6a2429f8d3e18a4232829ea3330a3413480630d3e06cc93284650c5216748cc92a2a47f149414692cd23fe09a40f7806303da1a8434f802d004e00bc91f80e50c5210ac2ce81a124e6078c9768dbd0d422a94556921b08224ac291fc02f004e00b4292828d259a47fc13481ef00c607b4350869f06aa0d6c0f192ed154a2ab443b921d08ca1044314842b0b3a4ac470351ff8a4a0a34350869f03220d64170922325891496148923f0a4a4c040c891ff005e025c35092d71ba607b435486ab1b7a17946e5842b08f6190a980c06703224c0400d92c502ba4c0e1708146a603019c98052d7a47e1a845bb8aad1682082c0ba92d6a6034b140ae82e1241e020296bcb4106421a5469fc2b925ad149691f80bf032209a403181ed0d421a7c9808b77155a2d045cb820f25da05d42928d4b1a8606cc8ff8221005a006c0178107022a1dbc0f391791a7e208c2cb8d570df2354c1c0804500294c0691f81911ba609a40f7806303da1a8432f86591b7a179498192c523fe00b400d81e325da4c02962d2c51b0d4c0e6e981ed247e36f42f2819103de197c32c817f260a065c6e88d45099e083c981530583de1a8432f86591a8636c4107919f2607170c9365301a4da1674973c5c3233e4ac2963c0630e4e1d7c065861503f548fe963820b041e0a4445186a11a8a4bac6dc815f1afa48fc0f18d63005200b40be92e6a58f374c0f786a10cbe19649368aad0b864b1c8cf92ff8bca372a97dc22125f3032c924876ca52320cc3b551e58d561aa48f2526f81f2020258ec0670202101404446fb8d42381c8cf8e048deb018c13680cb0e4a1bec3ae87210dea1e0497c48a3a5be018c6e9826d24d61a8432f865925224b346a2820f25f6372c8cf85c31b9211dc2cf88a3163a4bf46de926f24354bee031826d012611cc06587210e4a1bd437d87810eba4bec6de92fd81320a14114822d045e06b493252fb80c609b497cc69f243e0b3c1a8835b05414bde031921f03f2167c70252f5a512487a979c8230eb94bc6086927ca5df172c93652ed8416083c6a3529180ce018c136869f25d6020406880d301f204041aa92591ac637341ad81ed011a4a441198dbca5d7006c0238049247a4ba66b18d7d25cf06046cf52e582ba0202971c8230e214b863508d57233e3552961c063041e4b0a96fd26b1b754b760308132a5b717946f952d98d4211cc23b8df3233e37c293ec06124f94b5e16381c5062d4b56423879ea5a70e3423152d181ca0d62967c6a10136467c2138d7108963912966c0f31a894b2e16392c9a3d21a2a963c1ed1b794b160c98d9ea51b1db4946829ca58700e403b52c18f1a0b1a95fcdf30b3e390a95ed28f01491c6641a8718a437486c14e52bb8d42368c6d8859f233e36ba8a4c6570d4e452440f470b8e161b3295cc70b23d54ade72284cf1ca94ad641a876ca5134a243ae52b380c64a8a958cdf31aae4a8c0799198a55f1c844198716a50f03bc11d829ca4eb0254943523388f648ca395c47308ee390a381c7cb01961c0c39547018eb21d8437a87010e1a1f2493a52ad8e4a032a955c0cb0e421c9437a86fb0e1a1f1493ad27500f54aa641187c4a54f018c0328df0a54b06b411652a3836607da950c59f253948ce04a86a12465)) (q (ReplayFast.packedGroup 6 0x371c9d0c59f26d948de35092371b894e7e2f28c3ca71f456c0d286110262038c35080f301da03d46cf8dc51ba2374c6df8d631b9a4d6c9198dbd246f372c18885e509d630f28adc61122b5489e91381f68c2318440d38d868ec30cb456b46118cc219640978dbb271e48dc19082f903220b4413a86110f5a043402f8760a58f1a84239847726fd07e68cb81f88f5b04c46cf46118262367c106820f05a209d40c880e501c6017c34f808f1b7e18449bc81b306222eb419c87ad0f5e208c40c875d258e07ec6c58dd2a46f48dc6e2539d8bca38029cac27700be03cc9b85305846235b491d8ddaa32f465c1505237a73637449c78dbb0262367c9829237272a09a41378dbf1b7a0ab40f653958262367c047819101ca038c06b805f0d3e370c1b38dbf01e64e546e986290b3a0a843c288230eba07dc9519292a73308b46de53959b7e11e497e86f51b794c160988d9f021a023c0c8820f041a370c6df937927324c129c7d395271e4e6e0d48dc4a7330b3c308826f26ea11e493e539787b20f6c03d5373907620864108656a46f04346dd80e300be1ab4350869f0d560d4416792371b9613ac9b9826904de09dc6df8dbd1ba64d6c6b186331b9a117c21a8af4a6e7017c08681910ec34dcc39ac7610fde1cd409b52378322039407180d70d4210ac018822d026e36f4399826f246e487a9cac35b1b7604c49ca8d9ea6834d043b04ac58d3e2b141948ab2a72b023c1688275025e064406880e300be01bc6e793490e6620643af877126e6083c1068dbf26f20acc9c9c1b306224e46117821ea71f04bc8ad53838d421a7c9c18323065a31029c6c6a10d3e2ecc642833718154e260018132a6ef017c106803b00ed4d161888338a64b4b8c3c2522f87da38d290bc3ef1c69362e2ce8628867b383c9a88de482630cf40d1817f26aa4e246c5813108f24c4c90b4d8b8d4219640488093245e381a098d3551b7a05fc9a29377264a362c0d0819101ca038c06e80d700be1a840be802d005e041c21581310e66206439387c7019609c413982031c6238e42ce85bf253a38ba9bbc06f259a03b49bb8dbea71709c41338e12a6ef05ac0bd80f51b9a358c91993771b954e260d18dd0a70f16fc31453858bca393a992d325067b0cf46dd538184f2383a9bbc5e50c66374a992c2cf034605fc07180dd0cb24c94103520b81c60374905536d87c20f129a7c59d0405362e0bf833d1b164d546c6816b02f6039406b86a1262636742f28d97085600bc0be531381ca038c34f8a978b6618a219ec17f1b0e01bc19e8a97259a36fa54bc33d152e083c6df4a97a62605fc0c880d70d424db413a9235269e2a5a9b9c0e301ae487c0fa9293a54a36f291ac05f25261fbc3b081f5001e001491a433d83460cf46e8529380be1c5439a9292a5a711e490b433d867a4db4989817f0342198432c81ef05f21a7c9bb8ac4a5134a240fc433d82d605ec0d0820d067a4b4c9b98ddaa5a7038c19e820d0c2205ac0bd81a326f202440d993750bca4b4c9c0933f1bc54e0e350869f17ce0ca45d052d3841a18440b5817b01ca068c9bc81b30122035c35686a10d5617949c08e4f084e10ac31f92d2a70309d4989819100be1a8423c80cb0e4a208c3ae81fb0b3e4dfe6e5937da33e372219ec20d0c220d6c9b6833d26f14dee40c87aea6f336f49a88db88c2303d431f8dcc867b09d4989816b02f6068c0c880e501c6017c30888190f5e0cf46e893778d8e4dd63188dd2a6db06846e25313a6da4c4a9b9d3511c02039407180d70d5a1a84355933f0c6218fc71c85e51c62109c969842aa6e3032c39088330f020a829b7c35b045e0aca9b6c1a105a237129b5ce1305a2363a308c26f0366024434f87270ebe032c0fd859d0c2218a490b8e5ca40b1a7c13f9204a33b46746e153679936304a714c14f1c5149261bf8469002a032c92486f68ee71fbc3b94dd79bae37f4928c09924a146766dd820f1b7e1a1c8ce9366a6d30b849825367829237141b3830ca33b36ec106919d02424d3c6dc817f267a4ba28ced36706421a1c0a486610cb235f418482f900aa46729b2d3651b6d4d460dd9350a6cf36ec1068db8a6cb0c4470753638376097a9b0c27b1bcd4d7e08992b0a6bb1ec43e5535b812a093411452afa55e032a9acc7230195457e251915f0e414d5e6fe83111c254d5604c9334a6a74cec1b053518132092c115534f8296361a98ec2ad04bd4a0e0dc92829b9f4c746e7534d82e629da9a5d2e30e354d260868130a68f0c4410f53398d3e4ce2985c06b26154ce60d0933784fe0d52960c83b25814c4614a8360a39f0ca41ae4dd984f608b20bdcd9f00de05ec0bf91cf02c105ee6cf934702f52a5e6ec8d7c82f7367c99b81a3034205ec3508a790d3e2a5c6e28dd10a421b1c54193111ba54cde9128d9e94ab21243d0c83b0f411b3640c877082f7367c0bd9347266e2954366835d04224ce2366c6a114f2291434f8a970d5a1a5435487b50f7620ec3de87a1109a0c5c32586cd0a3e14842b18a82a68f05fc9a2cd870296473c6be478d904e20ec3c69164a6870ab40f1471f8f621c7a99bc69f266d4d063f7871ca67f03ec12882b2a67b025407d825124754cee41487b6a6731a5434f8a97148a29541948d3ea66f2a5c522832914a94cd60e0828304594cce41391f8a6630f846d653218d5a) (q (ReplayFast.packedGroup 6 0x1a846b581911b5e467c998817a9c73367471c810d23ff0c440bb4191a2b6482c0d4936d1ad61a8434f91ff032237248cf9265275b0c446208c3d0c26374a0c8d1ff22b6038c07286111ad6482c0d49397034e4db4098935524e6064402f86a101961c8c41a87410eda1f3c6e98dc9233e4eac0868177062237129d5cd931b2e4ea6989841aa74349a46ff520ba2b618449058d6b26da4d546bf93a0a74f4d546ff53a19b7a374c6e286a10d3e0c446e48c41187a467c9c2c6c7270906d662d8223044a105c36181b49b37366c2758d96a73736742398d96a72f4e5c13882731c5e4cc471c5397a6aa3804702933127014db69b6915b272b4b1c6e9539190461be29bfc6fb08e6383a9b6d36d035218449aa915b26fe4d3e9c0934ea6ff4db48ad81731ad604c4308935524e6064406880d700be1a840658723106a1d043b687cf23fe37248cf8dd32736372c98985e5082e088c21680a3045e02cc6b1536d9ba235ac35084eb26fd48563509214a69f38041398e389b5b10ac9a7838d1c5935ae6b5920b0c2235fe9348dc29ad735ac6e245298d8e14a26b5c61122b604c49aa927326da064402f9381019635ac9b6915b0c2204c407280e301ba035c350817b08564d3c1c68dac9adf10b42134d6b826218449aa927326da064402f915b2702032c39188350eda1d0490580d101c6037406b8d6f1ad64ba46de8311260205dc0078109043e35fc1178053015935ae6b79397026218449aa927326da064402f915b2702032c39188350eda1d0490580d101ae47fc18893a102ee4e9c008800f1ad6087c11780ad272a0f946ba51ff8c2235f69aa8dbc9adf18449aa813124e6456c9c0936d0322017c0658723106a1db40b9920b0e4a208c9d093a702e21cc46b781a723fe361c6be814b026547fe098861126aa49cc6b18dbd1b7247fc0d89390a74f36f46dc81b1046a087a6b7c173274d35ae308935522b64e049b6920b026249cc0c880d101c6037402b804f1ad64c046b753a78c224d548ad938106424db4905813124e6064407280d101c6037406b86a11ba636f46e89301246e371c1c6842aa743184409880e301ba06e499e820325d201549ccc5c503d14e5e31f920aa72b04c4308935524e64db40c8805f22b64e04065872710321ebc39288230f8a482c06880e301ba0f142ce936f840e0acc167835b06714c0602f80cb0e4e20643d7872510461f1439188350eda0f841bf83c50b3a080c10381ad059e087c9b7833882f718449aa813102f64c046db441b8bca106a9c0c27127014e1e28f83bd0cb2136a9a7c72510461f141be803100be0f849a783c4a6db456c23b8dd2836f49a471541b5836e06d42ff9148a6631a7c9c3531384e20c44008801302ee104c112520b9b7e1844989920aa557017c95547038e060f22905c61124d63714905861126aa49ac3d6813124e6064402f86af0d3e1aa46e992c701961c946cf8dbd06ee208c1888c1718261f142f29394a417374c02f81310c2249ac9aa87ad1b8a49cc0c880e501ae1a849b68dbd0bca4b1c065872510461f149ca920b1b62467c2158daf06fa0e3499883c2a72b4b1c07280d700be1a843078dcb233e10ac6e4837d071a0f149c7c3e11b8d482e18881310c224d54939819100be032c39388190f5e0cfc16793550d5e1a7c355920b1b72096c1188b44a6db49cc6cf936d1b794bc69788d8ca6db0644188936d0eda20d439192c701954dd68cf8e4ea6db088c14a8ad28e571cac724846f1ca14a4e39080caa2b74c4c30847ada71609ac70046119b7618446e881311b3e4a4c8ad80e501c61a7c3d686290b3a064402f86a1011e4db49ba922708e211d49bf537581e603d46df86331b994db607180d7035a06cc9cc52bb8b623852949c7ad0c1a083c9ba8dbea2b7456c0d28dbb04ea37123d6d15b034a1eb46d0cda104ee09e46f64da19bf609d471c47ad9ba64e3c8ad81a50c2204c435087ad1bf238dc6da8da11c1a0c44949847308ee4a5694a8e4ea527368470681b3026236d4047819101ca035c02f86a101961c8c392883510461db43e282250bca393c8cf842b1c8e0df41c6859f26da38fa6d0c1311b6a023c0c880e501c6037406b805f0d4208b401881ad037610ac6f18e4f041a00ec2399227019616742cf87211c8e20cc9cb47ada71e456c0c8805f08f2368495d87ad011e032c39288230f8a4e846dd80e325264e54107820d1bad4a4e07180d725254e5623c819100be023c065872510461d7439088330f021aa435781a506ee07d416793a70d8e4e546e584eb27054e9e07180d71c02384c11493a3845e0a729cac08f08f21a8434f8c85272a13ac70b52bb82624e8c6cf4da188f24e3c098819101ca035c02f86a1274e05ec6d18da124e6369498080cb0bca467c2158725257636bc1be838d104636b43e2936c9b4304c40c880e501c6037406b805f045a4d6c9a88031035a35846d0808d006e083406592270e4216742cf88331b5e4e5e3869396a74f11e49c7915b034a064402f808f01961c94393882310321f143f693a3274237146e586c709d614a29d2c6a10d3e380470386c709d634429d0c0e501c6035c02f86a1081210ac018837d071a08b47018de727421bea9d1c479271e064402f808f01961c9441187c522b6069407280d70d4248dc8cf842b06fa0e3402f8dbb1b92) (ReplayFast.packedGroup 6 0x10360ca9271011e1a8420684090136467c2428427085610b4018838d1b1236f499a8611045a08ac13d822f1b4e48546f88e151c7611b4107803d259e4af49f44da78d42467c23b84691c8235ac9de803d269602926c4c6a1090a026c215838d06fa0094018919f0642017c6c493350c2208b46d0827b01961c84392883310461c343e293bd1b4e4fac6f84da780be0f0c1e583e10b3e37ba6c4c6a10d3e04c4242854b0a9a026c215838d06fa109c216840900be1bec7018d8907c21f043e2883310461f6c392849d019638241328da7270110369ef840d08e6372a206d3df04f20654938808f00be032c39288230f8a1cc420693551c0e4dac9d1ce05099e36340868133029e382a9b5d3550706362602f83c307ce382a6b3c3e5078510369ef8279032a49c49ea840d1ace49c40ca808f1b76026413c805f01961c9441187310e4220cc3c08321279a037c9f584cf1b1e083c6c493a30455362639288230eba1c84419870d00be00c40d681bb03ee07d42ce82d123f636241ed93c89b1f017c9b58e1b1b1e053c09a53eb81321c94411875d0e4220cc3c0870d04f204c402f8e15041e4fa4117822b005a06b40dd81f51bba0b3c16893771b2a05240a353e984f20a729e6c09902621ab4350869f0d5208a411793cd0912152c6b08568a79b1c84419878104f23854107829c9acf09e4047819500be032c39288230eba1f141de8d671be64afc70b820f03ee004c1e54d67811e017c065872510461f141c18d67279a0f0a9f3c0990e4220cc386805f045a06ec6ea803b042201ec9e6c3e71bed359e1c1805f01961c9441187c52799103604c808f00be032c938813104f64d449ad8229045a08bc01181ad1ace4f942068e42a7cb1ab4350869f0d5212242a580e927c7040c2b4440d8e4620d437b872110661c5c047805f1bba35c401d840c9acf023c02f80cb0e4620d437b8d6700764f8c6f9838302e14f8e02f859f041a489a6b3c723106a1bdc047805f1bbe359c1c1803702e14f5613c808f032a017c065872510461f147038de727c6381426793d4a7c7017c95053dfa4e248d419086610cb2383c7288099266a37ec9ef872b0822133c17c8d9d05a205cc5d453df9c1e026499a8dfb064236840ca808f00be032c39288230f8a4f7c72484cf1c7e36729efc38327be4f861f38e5aa7bf017c1e153dd8e4a208c3ae872110661c347078099266a37ec1908da10262017c19e827b041a06bc9bb822d03ea0524011802d059e0b440a38d9ca46b1a7c246923526db0a2c54b5235891a065431893d726da4f6c26793d31bce382c6fe8d8d029e083c1689234a7b74f6c72184670c5e39129edc46f08d24f663178e4aa7af09ac13a8de8a6db18c42468195011e017c34f80cb0e4a208c3e2875d26da4f5c70293bb050e362a9ebc48d032a023c26793d31bce4f5671f8d8ca7a71a7c14385b10c514eee02f8df11c0a385404c8287045a083c0d681f6a6db1a7c246805f1b960e0c1e583c30b3a0f9c31482871c1538fe08682d124f906de72e81b704e611dc047805f03664db42cf93d3244d35fe6bf808f032a0c4471f4d7f81da03d46bf4e3f9cba09cc350919f1c8e11dc04d805f01961c8441987171c7e38748f28e55246611ec6b78d769c7f1a848cf8e3f1cba391c23b827300be032c39088330e4a208c3e293d500d61c9c40c87af0e4620d43b687db026209f48ad8e5527764ec42ce8203040e06b416782250c1e0cfa9ddc09b0d420df49dd53d59cba391c23b805f1bf2167c1e453d3841e387271fc6a1233e391c1f083e51c7e454c72a53d19bf2397432f86591c8e170c9e7c59f18a54d6e13d935a836f37e40db926aa4e349c46e8536d82621a7c13f936d06a94f362cf83ca881b1ca420681709adf08cc6b753cb9c6649a47134d6f9ade1ca29e4c03b00f54f1e717835506ce388a9e2c1310d3e37ae6f68deb06a94f0e1678358a2b7026c350847b0206456c215527b86b20bac26d4deb86ce37aa91fc73102621a7c1ac82cf24f6363491f8dfea4e3196435092712783467c26953bf8d521aac32153bd80be37ec7248e1f1c82083c01e83e100f54eee214842d093d1ca601b80a48c37032c39487ef1036186a9dcc47d26454ede02f921f041e38941b38e16a76b4b8c3b74da78136121c3508da6a767083c8cb53af88ce017c1c193aea763017c9d7c3e50789465e8cb921ea6db0d9c715417182e200520c8c05f266a08b46fc81bb04ea06446f1417b82f6032a996c8330fb6127a91bc6a1246d49c62758dcaa46f026c6d3c42b004a369a6b0c099045a008c6b04da78d42026c6d384269ac31abc3558099045208b407481bb1ac1482e00883c2a2b700940744db38462021a6d3c4b501d1358607e82628c230264143822d00621a84243842a8323032c106803b02f71c94971807a826304c40c880f301da03d43088da71ac236cc919863302f5371e9988e150c6639126bfcd77246639526b5cd792466395a308c19101e618446df8d7f032203b46b180f51b9a48cc6e5861126aa36f48ad8dd30bca1a846e28d6b06220e0461e8dc7081a114c6184d6b832203b46b180f51b9a48cc6e5861126aa36f48ad8dd30bca03cc6df80bb026249cc6e29237062237440d38d87021a35ac6dc81b904a249c26b5c05f007606c499682248323184409880e501c6)))) (q (q (ReplayFast.packedGroup 6 0x49c434f81310eb2152c099808f00be196492585a104fa1f6c9d08dd30e564f2413993d901964f2c9e38e30a7b305ac34f92c51b8a4f361758358a7970e0c13e806b0262017c35686a90e4a208c3e283cb0b3a080c01493e31c994f269aa869f0cb238049e3c35905d613629d0c63327951f6e92581310d4249c434f87590a9616846e5805f0eb249c4350869f0262152c2a683e508d21f6a712c4690d3e18a42ce8e24a4971d643188dd308ee023c098924b2742017c6fb87c510461c940b780ca9bef11dc1de805f1bee0df41c193c5257e359c1e453c58d424f0e04d842aa7431a7c132827304ee36841aa8de71bea0d9c04c81032703484c0744df788ee017c1e183cb07ce167c6fb524b8c62374c925936d8b3e36ea925c05f0eb249c4350869f0262152c2a686311ba60f9423b8e2589460f223edc3830786128e3e088330fb6128a3acd2710d521aac23f848d0c8604c434f80e7026649c424493c724e2123423f86a90d56190c098869f01ce04cc938847f0eb238cc1aa83671c4d1d66938848d08fe1aa435587590c8537ae1f2805f26d91d660999271090a37ac3ac8e3124d238923acc1731bd649c42468dd30eb209cc1f2846501ce0384047805f070617949c08203035a0894925876ea7030f942e68c22a6fb032c39288230f8a0f949b6c383078537ae09992710eb2121407381310d3e4db46f58e3106aa0d9c7124deba4e2123432c84890cbe170c0998dd301ce04c434f85e518a6167c6f5536d826649c42468dd30eb209cc242846501ce023c098805f0d3e05d4065872510461f143ae93c50366167c9d781fb278638c23acd271091a11fc35486ab0eb2190a617c26d04ee37a23acc1330eb24d549d08e008eb304cc938848d1ba61214244847f01ce036c098865f0cb2170c0b98c2f0eb206d635686ab013a10d422f81b4985f1a7c7038e3104520ab41aa41b58d3e30c461a860f185d04ce93881310cc21964190813301d603cc07680f51b7e1d641888d63012a06d46b58e4d259e372c6e48dbb099e18c417c8d871ba64cc61688e3f8bca2ea26b5c47f091239120dac13301da03d46b1809501e636fc3ac831101d604c403786a10cbe19641de81b51c9a18c471f8d6b0b8648cc2138df5089e167c9c7840718413936035827d01d106d69388485036938fe1de865f0cb218c42e18dcb1ba636ec2f293ce8eb336f49ad8d628de735d49ad8e08881b383c9ad8d78836b04cc07a80ed01e602f4938805f08fe36247258e191aea0e0c9ad8e09062217940b888350f860f0c0398ad282e31d043b687cf036904ce09981710819128634f846d26da4852206c6a126f905c60b892710d3e04cc242840d08ee11a46e9936d093b026c350848508560e341be802f004a1a7c098854b084e18c42588271011e04c402f8df51c3238f40d9820f007a0f8403d870d10661bcc3ac8015243e042408682cf1b0236640a3815b1c4d05c635092710d3e04c409984850a96153404d842b071a0df4213842d233e10341388195011e017c06587210e4a20cc41187170fb61f142508e3b007a05c46dd85a11c2a12749678233014912761f5849c8b43026c350842b071a009421386ab04fa456c07480fb22d905c6099809b0d4249c4242842b071a467c1be840d04e2023c0ca805f01961c9441187c5094238ec01e8723106a1bdc0d981708943017c9c783c2826704cc6e5440b85164cc2099d271081a04cc25086a10d3e04c4232854b062211cc233840b082230c471f85a10962395a2d0c28b0b4138fe19086610cb23934318872b1c7e37ec26782d105f22ea2726c3210d5e198432c86a91b92133c17c8c9b06ee304a2d0c69f0c5212c42d88e4489430ef4237846927b21caa099c40d04e20654938808f00be032c3918725106a208c3a0876d0f9e1cc42d084a1036a390c2678d97021a04cc0a78e4c894316842068271011e065402f80cb0e4a208c39892710bba4af49a58dbb094237bc72184cf1b2d4d2e34f936ca57b017c71f810d0266053c72d44a18d4249c434f81310bba152c2a6840d04e2023c0ca805f01961c8c41a876d0e4220cc3ed83110a3e36ec0d98225081e37bc71f84a10c5e452e95b8d989ca7017c2ce9227041e4aea71fce49099e36726f7c195011e38fa2eec489091a39222d0c40d04e2023c0ca805f01961c9441187c50e4620d43e7876d0e820c44938851f0d2a16840da8d670bba0f0a6b3c3e71c9917763b6808f00260e14112850b0bba452a0dac31104e2065404786950d3e13b427493130bca06d2406c6c322911686938869f0b422034728848d26d920362068271011e065402f80cb0e4a208c3e28723106a1db43a0931326960a2c6f745a1a57a1034138808f032a017c065872510461d7439188350eda0c44938851f0d2a1a7c6b38df31c2e06cc1078225043e4a8c2fc85730bd21684406883b10921b2456b4d67881a09c4047819500be032c39288230f8a1c8c41a876d0e82086c19092712626359c6d3828f07860f9c3178e52a6971034138808f032a017c065872510461f1439188350eda1d0493893131ace369a95ed2bd0c62394295ec40d04e2023c0ca805f01961c9441187c50e4620d43b6874124e24c4c6b38da7050237be9f083c29b4f017c34f8d8907860f2c1f3859d0c52396a6c4c47f091a395a6b3c05f1acd) (q (ReplayFast.packedGroup 6 0x4cc37d83e50bba390c5688419082a17940038d688df7023c0ca805f01961c8c41a87cf0eda1d0439088330e1a1234244848502661bec7218ad11146105237dc08f032a017c065872510461f1439188350e8204cc37d83110e07482c0bb46fb811e065402f80cb0e4a208c3e293dd27aa167c9a892ab275e08346ef4191892204cc047805f0d421c0c29381911c6e37b47178197233e38c43188da11ba6032c3908723106620d438687cf23ca485c72645278d4211ac2339294832306443818133026218c46d0929f1b761a848cf808f032a017c0658723106a1f3c099869f0a4e0fbc6e786fb062231046bb8e5a8df71c9c40c87ed0e4620d43e781950266023c37d93dc9b9f023c0ca805f01961c9c40c87ed0e4620d43a08133002205dc1888e5927b9149e350919f0e4620d43e78133011e1a7c71a8527062231046e98d778836373a293c6a1233e01b439388190fda1c8c41a87cf032a04cc047813127ba35dc36385270aa249c4705529f8d421a7c7238e490d8e31044d783111c0a49c613d8099045248de15780e883231c0c099808f00be1a8434a869f01b6039c23281911c6e38bc0cb919f091638c46d08dd301961c843918833106a1c5c3a0876d0f9e4794003801100260e1c1c48177246e380418985e51a2a088420c86c10bfe48f62189148a46f4d6c1148d6d045e10d405251e588361054700843526b635b2726c6a1233e38c402f86ad0d560df4003838100f638b41068ddb07ea165c02c933d08be0eea6e7c6c71c9d1bee24886ad0d421a7c3558d770d8e149c24b841519ba1bec9ad845e9aef393c706841526b610d46bb41918e06017c0998dcf08ca023c0ca8da1019638ec6ee872710321fb4726819107de06542328e598a52396271dc723106a1db43a08195011e48549ee93131c7539360ca84651c7b37e42948dfa832338d40c84e3b8e4620d43e7846501aa036c099808f242a1054216842f086a39046bc8053015d0646350919f0e4e20643f68723106a1f3c099819127ba0c441e88c1a8323065423280e701b604cc04785290322393c20d8e0c9c6b1c8c41a87410e4220cc38681950266023c02f8007002201ec0bb820d06224de26eec1330d421a7c7238df11c921b1c62083111c0a4d446ee820d1619373e0ca846501ce036c04784870916390c6f8827501961c843918833106a1c5c3a0876d0f9e2b4420a8007262635a6702935b045235c411780a495a309d406a80db011e10b421784351c7635c49ad80531c0a4e4c05848a3832a023c02f8007262601ec702820d26a23772381c08f00be11a41f287030c6236845688e37032e228a568c7030c6236841f28469011e017c0ca88a381961c9441187c50e3d1f2e6f3935b1ad11c7e1de83c307920df41c193c5257e3942381c3e508d2023c02f871f1c6e37b40cb86311ba636842cf87028eb335b49ad8e008e3f11a4047805f032a1c7c6d080cb0e4a208c3e28723106a1d040ca83e508d204cc047805f07860f24008817706224db49ee471f890e065407380db07ca11a4047805f0dea032c13882751b96379c1c1935b04520f0c6b4822f0f9610d438f87288deb017c39288230f8a0f0c1e3c3831b9504ce098869f24e204cc1e380eb01e603b407a8dc51b7e358c13f8355012a37341b3847f27010f1e34f87590dea228c1e38289152e49aa1e3c8a30dea4d541e3875902661a847178e13233e102c3d6926515a1228e37a86a124e21a7c09887590a9601bc13e88a324d20d641758e350206373c0b38e4d02e62162451c2910eb20f1c37a8e3d04fa371c09886a124e21a7c2a585a10266499491b46f5878e49c40b5806f257618348f293c7185e372426792c5253e373c96f92c70c1a023c02f80cb0e421c9441988230e1a1cc445182851b7e083c37a807727123632451c131247a228c6df53c7a3ca0f1c938869f0262198432c827f06aa0d641b382f5099e37228f2d2bb0c1a0f1c09986a11c5e47948cf9264a57738f41e387591ba618c495d93a11bea386413481f8a74318bc6e952bb8266371291bd39715a138f6248927102621d6471e51e59b422b4271ec6a10d3e152c71ac6ad0d5215a2568c3c724e204cc047805f0fb738bc2678d931c6a04340c9814f248507e6098805f0d3e0a341aa83590c520d6c167859d0b624aec6f8820f03f10f1e3ac81330fb60f1c9a5926b1b891e2606587210e4a20cc411870d0f8a01e4215c00707850f1e3ed83bd0eb2023c02f865f0cb20f1c6e985c308ee37dc61787c510461c9406581751b7e36ec2cf820f15a10f1e8f287db0d4204c43ac813327be4e8423783c707ce0f846b38e35013610ac146838d246e38f21e3c7590fb6479409993c727be04c402f869f0c5216743178e331bea38649e58355041e0f1c1ad8788a7bf18bc6fa82691c314e868f287db0d3e04c43ac813300be4e841f38e35051a0d54314835b0b3a18bc9e58df51c320f2c10787898f960a843d88788a7970df41c193c51c954e868f287db0eb2023c02f93a101961c84392883310461c343e283c306fa001c1c193c500f6385c1078df2a74304cc0ba8dbf27424f1e1468dc4a7431a7c31485cd0c5e2b1c1078df49c4b0a2c71251e58fb61a84938869f02621d642a5854d02664794925c3e508d2017c712828d09460f0c1be8383278a38c23edc3bd0d42) (ReplayFast.packedGroup 6 0x4d542478dd3081637220dbc387032204c434f8389011e017c35083e508661f446c88dd3036e09cc2a580cb0a9a457a6c8d2691b2238aa3e8c387077a0644098869f04fa0d6417586590a3e136a1c3c389032209f40358133011e04c402f86a10fa24e5c065872510461cc41c3934b1b9e374c71b8e2f233e4f942138e309b9f09f49aa806b026604c4350869f0792152c95e85a11b9e0c4461e89230bca4f947214dcf80be4e8a1e4c6a11c8e383472e919f06224e7c7274387811e017c1c4819104fa1f449cb80cb0e4620d43e7935502661a8434a869f0c620f247008dd31c5e467c1c38e308fa30e240c893550266023c098805f0d421a7c1f287d10c624d3c0658723106a1f3c6d68e011ba638dc360854b0b4238c26d6c72510461f1439188350f9e1d040c893550266023c098805f0d421a7c6bf854b0b420f0c703801123fd35fe099808f1cba38346bf86c11c9d36461f2813100be1a8434f854b0a9a38923e8c389032209f49aa806b0266023c02f86a10c624d3c0658723106a1f3c1e48e011ba61b04718809b1b590f260c8935502661a8434f8dd30d8e31041888dbc8713064413e935502621a7c1c4832106b249a49ec82cf05d60f242188dd3091f023c02f8dff04e6032c39288230e62364471493488863122c71143c987120644098869f04fa0d6417582cf06424f649aa808f00be0f941e48dd3270e10c4242843304e6032c39288230f8a1cc424746c18706106a247c3c300220e0c09b8d968867064493493a6886306dc70643c987120644098869f04fa0d641758659077a123426d438987920e240ca8ddf091238ba1c4c3c903224d546e7934f0266023c02f86a10d2a1a7c0658723106a1f3c2478e011c5e374c8cf84891c6238dc1c3c5e523ca30f468a8419070e0e2418986c1086210cc8a4448f83224d546e7934f011e017c065872710321fb41e481330d421a7c71d8529091e0c4461e8c410bca183c61d85b71c8e1214721448f9c1a122470243c99b9e0644099808f00be0f9424781950326377c6e98d93090a38c41c191e50fa2208c3e283c8891f06449aa8dcf269e04cc047805f0196123c39188350f9e388471b8dd3090a38c41c191e49c4306449aa8dcf269e023c02f80cb0e4e20643d7872510461f1439188350eda1d0424780d504fa01ac0998e0b062205dc008800f2762087c2ce822f26dd382e9aa8e0d090a381e39288230f8a4d549b58e06891f0f946e78191011e017c065872510461f14247938707930f24710448f811e017c0658491077a147c24783e501aa036c0c8827d00d604cc350869f1bd60c44620930118361b1c720838d075610a26f5c72710321fb4099852927b90f2613e806b05ca081c2ce83c89b9f06449aa8133011e017c35086950d3e1234243848b1bbe373c7178e051c8e390c1888271187a310406585e10bce1b1439188350e821db43e781772626128e25184149bbf06540cb8e369b9f023c02f8ddf0196373c6f582711c4137ae0c893551b9e37fa6efc4871bbb0f9437a4dcf891612340c8827d00d6196430f820705ca136a1e3c72510461f141e393b09ad318cc71349af82621a7c4d7419182621a7c0c889af84fe0d541b38dc28fb74a24065471f832e374237dc26f243d109e3508099273a26a20c8c191084e18fc7194427832204cc09886a10cc2196434f86fb0e3e18c42138dc9233e133c17c939b1ba64b641688be70c262f8a213c6a108ca1a7c098854b026605ac1de84770e56395c04d842722b6454c256827b271e4d9460d471f88ca1a8431892d31cba11dc2399375253d1bee6dd86fb03221f6c0ca808f00be18c46d080cb0e4a208c3e287310e3e37dc6f78dc9099e361a38fc05f257a4f8438f47db82661a8432f86590d3e036c073847f091212342428d891ad637d472585c30b3e343461d8d110bca0ca49ea8c7f055a08a237dc191026604c4350869f0df618c43ed8df91bea37ec3638103188226bc4d980e906224d823edc195011e017c0c886fb0c623684065872710321fb409986a10d3e1f6c1de919f1ad2373c1888c3d270a31026e7c06d0262373c72a8e0d02062b426e7c195026614a26b4c195011e017c0658723106a1f3c3b6874102661a8472b93dd242a040c18881b326261054491821f085a028c11780b31af11f6e09981310d42197c32c869f0b864a7c6e9859f134230ec68883110d8e49c470646fb832a0644099808f00be1a8434f80db01ce18c46d080cb0e4220cc38686fb1bba11f472a8df51cae1b1c62083111c124d441168de1003a00b49bb8149024a04b46c046fb832a023c02f80cb0e4e20643f681330cbe19641de85c31c7a0654047805f01961c94411875d01ce036c09986a10d3e17742cf8c3b1a220c4419b86c71c1a4a940fd45dda772395a251c5110222043c8a441919ad217746f68191011e04c402f86a10d3e373c2a586310a9a36843ed83e509461bea6e7c133011e122424684851c5e374c718859f07064ebc8f287c31aef20d43e745dd8bba35a6234846d08ce18c490a45dd8322124409886ad0d421a7c35485dd23292b4604c827b01d1228e04d84268df7017c1f2871e8bbb06540c8808f00be122424684851b42032c39288230f8a17746f88deb1be51776047819500be032c39188350f9e1db439088330e2e121424480e701b6))) (q (ReplayFast.packedGroup 6 0x1aac062864284e7083c96f4007811e017c0658723106a1f3c0998035000e001401b8415022235e4216822f01690446047805f01961c94411875d0266083c90e81f5059e4e0a087c4cf1b1d031606281310d3e043c146835902224d2c16f843082230644088827303f24b5c13493d31be109ce098869f051a0d64167808f00be12342458df11c8e083c134819725fa032c97a8e048223385424593d3081607e41518dfc821f03140c88133011e017c35086950d3e128c139935526961eb424684870916377c7218e471c5e381406583110e4630f462088350bc2179c36287410eda1f3c9898177082a0444087923c84e7031413981950326377c71784cf1b2509ce06284a30b420644047805f0d3e09cc7178ded27a6083c1348e010366394c31480d901a6486c1178233260909ce06284a30c1a0644099808f00be1a8434a869f04d6032c39188350e8209cc1888c3d188205dc0078111021e184c61d85730cde168c9b988068c2716c47298df084e70644047805f018a128c13580cb0e4a208c3ae85a10c263814139806d0b620f6c1f583d90716380a309c69f050e4f4c314859d27751686099808f00be036c073848d0916377c6f88e2f04ea083c06587210e4a20cc41187810eba486c150822f270608a4167921f1c09128e30681910266023c02f86a10d2a1a7c7098e15032a467c24593d31c2e102c6fe93571bd24f5c0d98c3d1882394c06585e718761c8c33788350b461d044038177107604440878820818b12440c886a90d560314321442b877a196432f85c30d421a7c7098de91c3e38740dbc6c70b3e3442062c0c507ca04cc35086950d3e18340db8321051a18a42e685cb196a44e465941b7818a4d2c09886a10d3e06dc0ca8ddf0a96153492541b787ca0644047805f036e4e2c06587210e461c94419883510461c343a087c5078e128c1888ded041e10ac03d44a38266023c02f86a1183605dc001807b00f2175c8ce8c3e878f023c02f81912716032c39288230f8a1c8c41a8741043604cc9ab8702836f06440db83c727ae09a46f643c7836e03141f2808f00be1a7c06582730c220a1c6c583c684e7023c02f80cb0e4a208c3ae8723106a1d0439088330f021c340998de71c02083c03d8003000a05dc0fa8323054106de0c88e131bfa18440db40c58922064435486ab0c86031407381310d3e12341398ddf279a49da139c48d018a039c1de81310cb21a7c93d84870322023c02f8273271637740654273890e03149aa83e504e5031624881910d521aac062864282f730bc6e940c581ce0644098805f0d3e12340bd80c5032e377c6fc8e1d06aa0d64107835b059e0a7c8cb8e0c853f039c06d822d045206b4117926082f7064414f821b02f64b5c151c26f1bd105ee14f81310d3e039c0bd8359059e0d54243808f00be032c39288230eba0a8c9db8df28547023c02f937c853f039c098869f02f60d541ad848701b60f940c8808f00be128c1168229037608bc14f85a104d2375401d821100f61c44411878505451686073819100be37a470b8dd7070600ec106807b0e1a20cc3e083c2853f039c06d81310d3e0d541ad84a3045208bc243805f01961c9441187c50eba168414f921d0b3a083c9d78df28b4304c434f80e706b20b3c06d8de91bae083494d44a380be37f46f38269041e4dc2247c311159505ee24380e701b60f940c8808f00be128c247822d037606dc6f68e131bb609a4107803b02f506de1f28191011e017c9eb81b68947121c1f28191011e017c9c581b6891f121c139c191011e017c6fe8e0104d606de37a80ca832304cc09886a10d3e0a440c8806b04fa06dc2328273091e371c9698dd308e60e1c08180e91366184c4d4448f84e6119413e83bd08de11d41c3915b0c661caa1c3c6a10d3e395472585a10a9509ce23286a10d3e11a423684670a4e48542a5840b0b42390a0dbc19104fa04c41c381b7032209f49aa806b052204cc09886a104e6123c6e38dd31b7a3734081915b01d24bfc4d4448f9b9a11f46e443899ad60e2424784a30fa217741e447d19c6611f471745dd8d421a7c18886c71881128e1c48e5708fa3922247ce0908fa38121c4c48109163912139c1b7032209f404781310d3e0ef41c4832106b249a41678d691ba6123c08693c904e649f2219c4330195123e1c4819102621a7c13e835905d606dc9aa8133011e017c6cc8d8d22b609cc6cb80cb0d8210ce6bb8722871306dc0c8827d26aa04cc047813100be1a8434f83890c624d3c06587230e4a20d441187cf0f8a123c2198dad1afe152c2d08e071ace0e0c3608da68867023c02f819126aa09f40db83890c624d3c065806b026604c4350869f1bd60c4462089230d8e03a40818e56871306dc0c89355011e017c1c48433269e032c2518e3308fe38da251c723106a1f3c0db843303224d54099808f1c1635fc23f84851b121b047254433891a120472a4389836e064413e93550266023c098805f07124d3c0658723106a1f3c219848f9c0238cc6e9915b0d8238c2219c08f00be032c28f81b702661a8434f8deb0622310436385dc8713023c35086950d3e121c2408e4b1c6638241c182710622032c61e8c410e4617842f386c5106a1d043e784a302ed06de0c8827d026206dc1c3c19527b106de0db8387032204c434f827d06b20bac16792690712) (q (ReplayFast.packedGroup 6 0x4cc09886a11c3238cc6ba86f305020c4404a891f01d212342459322800704cc0988191000611940648011000e374c935810f022211dc96c842b26fe083c08340078c5e064406280030022001c23280c70266023c3508e19269637d410791991596087458440078c1a1194098800f2742001a008c00302661a8434f801104e64eb400182730d4249946e9919f08ee3722139c62f0022000c23280c502661a8433086591c664d2c1888df504e639148cf8e4b08e2452c95b82d105f22e82139c00308ca4d2c062846f08ea392c24e8e5482f74e0c9c64011800600449ca4111800603143508e5708ee11cc6e4919f1c95043e94c8e1e8023000c6de84650c224f4c9ed400f9c3237f41438d6080070644099810f0006003c6e9926b02f60044139810780be01bc350865f0cb21a7c5658b0d1612183c10e85e525ce2c1a008c1910006043c0628131000e00442158dbc802303140878003000e0644007926b02f6023c02f847f00221c7c065401182621a7c00180e706b20b3c1aa835b018a043c003847d08fe0644007926b02f61c94411923f00220c4c6f8401180be083c14f40079c120a14003400f8006043c06281310d3e0a341ac800f04ce004431782cf011e37d41758d99021a064c93e4011821e003c13381310d3e000c1468359059e0d541ad805f2765003e001828d021e0314317800782621a7c1ac82cf06aa0d6c02f8e0901324cd40f6822d1bea08bc0d6820f04d24982001c10f018a0644099808f00be1a840fc800326aa1eb40658723106a1d043b687cf000e041c008800f1c66374c717919f1c62109c2f2841b0832004c2168221045e08cc6b680fd0165003e1c487ad03f2023c3508311187a248c0bb93bf001e0424086821f045e08cc11892cf02224eac2ee85e50792133c7214011820e001c06281f9011e017c087819100064d543d680cb0e4620d43e7872110661c5c09986a1002238cc6e986c11c62026c919847b1ade35b2008c107000e07e4047805f021e064400193550f5a032c39288230f8a1c8c41a876d0e8204cc350869f062230f4620892302ee00440078109043e08bc1198231277e044430783ca8223360c6bc8de500aa10c2083c00326aa37fc00193551c0207e408781910f5a04cc35786a9020e4e0c1bb938c820f4d5404782cf05ca4bc2003c0c503f2023c02f810f0322000c9aa87ad01961c8c41a876d0e821a7c14581070222001c7194111818a04cc04786a10622248c0bb800f0212087c1178233046218bc6c08d751bc24d2c02a80d50159041e14593550d3e3824003c481152d000e06281f9021e04cc047805f0d4204446d080cb0e421c8c3928833106a208c38687810e821db43e7875d0546001c0018e331c5e37b46e9919f041e38c4951841b0b3a0e048ab8e2c800704cc062821b071236840fc808f0d420c4461e8177001e087c11992cf00064b6c6fd400383f2023c099831102ee000c08386a1123e1a7c620813100be083c90f92a300ee0b3c1508149028e38e2003c2a3018a07e4047805f02223684065872110661c3408780071c6638bc6f68e01041e0a6c8ab8e2d007a48bc03d429b813216741e340079b760a8c0fc808f00be04446d080cb0e4220cc3c0810f032204cc350869f041e4efc6de8099053616740038b0d05431a843078c3d06520a82003c10f041e023c02f80cb0e4220cc38692151c92001c8ab807b1c820fb472d429b8132032c39088330f021f6c91382cf035a4e0c115822f05350a8e0fc808f00be04446d080cb0e4a208c3ae8723106a1db43a0872110661c340878191077a4efc151848f062237b46e9820f0b3e4a8a247c6590cbe170c0c88133011e1a8434f8c3d1882248c0bb8c3b001e0424307821f1b064ef4117823300ae35e4218c0fd01590a8e0888da103f2043c047805f054637b47008dd3041e02642cf83c7a44e06b4115822f24350a8e08881f9011e017c6d080cb0e4a208c3e2810f054637ec6f38df70627039c9f342a38266044432c865f077a170c0fc808f00be3684065872510461d7439088330f02043c10782a30132486c150822f270608ac16781ad03e90a8e1de86a10d3e383c97b859f18760cdc68841f9832a3712088c1110c5e043c06281330d4237d42188e32822318bc08780c51bea3824719827501320a1c1168229032a06b41178110821f03140c8813302621a8434f8e19021e07e470f926b1bd20f1c70a82a308fa10ac6fe85e5187a34545848313041a38441fc8cb100ea29e42928d13261a0b1a215c2851ac10f1e9358de91c3e1abc350865f0cb21aac1de859f0b86343461d8b07041a0f1c10d85e5043a385c5ba923304bd0f1e6fe82851bad043e0c88133011e017c709819503f2387c13c80cb0e461c943938835104620643a0876d0f9e1cc43f683c71c2a0a8c0879355275237f2087ce131c3e06540998de9021e14a470e43c78322384c0ca808f00be07e470f827901961c9441187c5018a04cc21593551bfa0f1c1f38e1a8857387c70c842b08fe37da0fcc191018a18bc70c40c5832204cc35086610cb2031423280c908d211b42338527242a12840fc82a3091e467c2678e311be6128c91a448f88da11a4233921502661a846f88e2f1c86083c308848f1b79128e17c8d9706220b445d04431841e123a151c6a1252d031624881910d52) (ReplayFast.packedGroup 6 0x38c31480d101ba032414b813288230fec04240c98cc2196406380dd01a2039434f80e30c5210440d382f90c5e0322208c00f02660bac14bc047043f173404240c7818e372a0dbc0f708d6032a063cdbb0d521abc0078377018e12049eb808f0d421a7c03183870a960a8407e8dbd062206cc2478133083210440db842b052e0a6410f876f10461d743b081f48823198432c846f0822109c6e4448f801e36fa218c25b016110ae609840f09623022213cc13099e0be464d41b783660c440318195011e06da20cc04700ce198432c817b05f2050493742a180c6065404786af0d56097c6de8311036636fc1508d63046603bc5a0821f08224be21e4c72701950e1e007813305d60cf693c804700ce1aa435783770cc2196414d817b05f20c4e0ae926e85d71abc355825f1b7a0c446df927905431a8459d82331ac5031e0638dba836f06dc065429b8d5e198432c86a905e20dcc0bd40c7801e04cc9eb80c701f2018c0ca808f1b7a0c440d98191036f1c8c41a876d043e06d611792748323373423380cb01ee36fa063c6a9001e1ab4350869f0d56117c06386af0d56097c3508dbd062237442758c291676028c6b140c7891a4652007cd9f1b8a372c063800f01c6035c0c8822d083604ca0c8c00f0cc219640c882f90c62031c06880dd036e06d41fd82a105350a8e2f293668537198432c82f9036e36f41888dd30bca326c60992e9262e4a020dac1b701a2037406480470825064600781a70c62031c07180d7026604c420d822c826336f46e884eb0bba0642064c6ad0d56117c6de831101921a845d48ba1081e2e7a063cdc50c7e372c31886590cbe170c330813105f206d49ad8dd3018e36ec16882eb06223632063c0c704e70c4471f41b78006352c18882a2836b196432f85c31ba636ec35586ad08be06d420c83868263003c31880e301ae1abc33086590d52069c0db829b026208b413982f106ea05d693c817a826304c4706400f8006003c04c827b045a05d46a1841b001e026413d822d0046000c0ba8d4301fe03a43188db71b4636c46d5935b0d5a198432f86590d3e1aac2e18daf0b3e0c4c17c8d8505a20e1c5ff845f0d8e11fc6da431382ea000c6a1800f013209ec11682731b5105d6007809904f608b400181751aa2106c007821b02ea1d649a88ddb007e37b4031863124ca374c718808f013209ec11681ad1c5e0e0c2cf83131b26043400a86f7106a1f0c94e43138cb2000c6a8800f013209ec116802d00464d6c33083c882eb023c318800f013209ec1168023045208bc9ad9351032a0c4c206833d02e9106e07f8023003a104e1fe808482eb000c0ba8d56881b040c23e80e8867b003c04c827b045a008c189801d01fe03a41e8808482eb000c6ae84731a92018c0ba427381fe09ca189c195011e18c46d0800f013209ec116802326b6198432c872b06260be420983c7067a37cc6cb8e4b1ae603c46f7433d8d561ab49ad845f013209ec114822f045a196432f85c3254e06b410d833d081a36ec0dac6ab0d5a117c34f82d11b32357c6ca8435036a167c19b8cf2881b4d6c10d869f070e10643e5840d1be90e1e350838717c1106634f859f1c8a35c4206c43517ae183c5ed438797f6103c5ea433d811e367472b840d067a392408683868827023c0ca86590626136a187c30f10190c4e32c86310e564a9c007809904f608b40168023045208bc9ad93510cc24c8c1e38313079303fc13982f1028e056497443c782060e2623f80e8836f196432f85c300061a8434f8d491aba355497581b71ab50e1e1c1803f086a03c4052801527221c6a189c00302ea355a139c023003a4b920bac0031a9235646a38d3d04ea00fc21a80f1006b4abc052400f8cbe196401a86311b3e06540c98ddf1c6237b47008dd31b26133c2f285c31c5e003c2cf817518a500d693982730c62367c6de80351b890316024804725d100d6330865905f2031434f8311006a37cc6cb8e5100c606cc08682d1175a2ea4307873503f500d6330865905f2031418882a301fe00d4064cdbb05a2361a04fc4eb1b360b446fc403586221a8446f88e317422ea420880c90bca104c0868dfb036637bc09b873310321bf43b88015043e00d404f822f015a35e2175c2d11b2a367406493ce8547000c6a48d4126623572150c0470109031e70786a10cbe196434a869f1c0a170c0638ba717c22ffc5fd830f09da13a436185e30bb64522139c2731b3d06460c88e5c853f18fc2b4429b86221a7c14d85e518b61b1c9e8429b9cba13ac0c842739b961964318865f1b7a09cc26785c3053637b47178dd30b3e1794007817318a50a6e18886590cbe170c6e985e518a636ec2cf8dc884e7372c6e884eb1b8a06462ee8dd28267000c6a241319c1e197c32c8e050b86031c9d2411182b20202062c0c504e209bc6f640c5818a3802087d339240a0d9c17a40c981923672001c131244a000c6cf4107a7161eb46fe40c98bca3632063ce0f0b3e379a062c2751bcd0046927870c800f032c99687208007000c0798dbf135e001a007cded1ba61a8432f86590b8638bc2cf8d0c800f000c0798dbf026204cc00180f301da03d4003863f0d42197c32c869f1c3238cc72b86f30622177461e8c411caa17943078e4b1876467c24283870b85001e0038633000603cc6df4007800603d407680f301d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c36c44fd8d4213f227fc6a109fd1406350850089f71a8427d43d980da0f620a3c069028d020e03380828113019c04440af812a02ba056c095015902ce04a80b2810b019c0424179812e05e20bec09702f9140e35085028103102404044ed80064b82274c15b26bd128e0259162894304048b5449d80d644aa247c0031ab912060018d5a88eb000c6ac44318006355a215c0031aa9109e0018d528837000c6a644198006352a208c0031a910f360018d468743000c69e43878006350a1bcc6e30d7900e601c905685d71dac1104039a08a00e481e41b7848e05c63c880cb903a1dea01cc2eb02e2032c81a8fe300d200e47bb815b209d032e81a8fe30366018c048826b00d2065418882250ede1db441188350e221d7439180391eee044c0a381a71d4603cc10780cb2546167483681b708ea41a4831915720d6417c01e83ed00f500e6135809103660c44112876d106a1c8c3b788230eba1c4437c819500c6042475180f3041e00e406592a3002a01ec232859d06fa0efc1ed83d920c50dc607992c2867b0c7412d42eb85d605c2189c60b04b50bae13a8fe3209e0a8c034815d028e4a0414d42a382260a6e79881811eed09d6827804700d20c4a0b8c17120ad06d607c81b482e30a6c80890c121c23f1c047819506220434031827503660b440b8429ba06a40f47d78fe305a206640d9809104d60c44112876f0eda208c41a87310f5606449a2814906b6088e181904e82eb05d481e82231fc5094602380f900ce4a12111c1b3012209ac18882250ede208c398804701f2019c9428faf0323065403182d1269105d60ba8ffa82ff01849204175808e03e403392851f720434030819521720c4407c826b248205d2087c08f021d05d60488095044a088c0d8822f247641f20b8c2250f0e1dba087c177021e089209cc5010a95043e3668744820f1acc35d8372818b0de435a83708103003c3308659010205fc0874081801e09fc34f9211001e198432c80c524260bd408380ff027202646ec801d0282020209cc107001e196433080c505ea04e407f8170827303fc00786590cc20bd49099275001e069413f80ff012a03a402386610cbe09449378085039604e401980af079a0e841cb4171a4264ba4088c0490221041e05e80c5801e09fc34f836706aa035c06e80d1018a003c13f869f06ce0d5406880dd01ae4da435686610cbe1aac0998107008e48b499f808502be072c08f8033015e0e842578458820f003c13f869f06ce0d540688107056503169ad8dd9003a04cc0628080826320cc39f41078d5e1aac130804b234a03160af92e8801f003c06281a3265d0316912800e817b000c6a7409f8bae0c12007cd9f1b8a372c007809f02660314080806b22d1027e04f93bf001e027c099806b053602f42408107018a040435086590d3e021404084b70a9604fc26c41078516120408086a90d5e0ddc9aa806b05d6025402380e9035605d4035813d010102f6007829b0516027c3578133032a4d54083927300d61ab4355934b01b6035424682eb1b7a0a8c02381910e461c9441a88230e821db43e29313017a021410184030372116421840bd85360a8c035859d017a0f6c04240bd867a0f146e4409f9b8a372c318800f026604c46be8311017a03fc9aa934f04fa01ac35086591ba6179461e8171106a1eac40b84110c2e027c2ce8203003a02040a0841b09b104c631f800f26aa49cc0988631026603fc0ca934f00d60e1c1888419084e122420983fd0b6e007c1ec44278e56032c03289310bca392220cc31101fe09f403587230e4e20d440c876d0f5e1044159822f04464d1c0d681b10406087c02585e51bc9104618880ff032a09f4035835b055a4d149b782cf043e0074995440b87a613621c3d355269e09f40358e0f1c1211cc1c38e05083616dc101438781fe01941c180cb0e4a208c3e283c326aa01ac1ed83dd010a0134701433d88de119c72241319b8a372c007863126aa04c2187d2f904490a8e0328dc88537122c205400f801e367a139c099228d05ee0269154801f003c6e240c780ce012c042409f86220a8a007cdcb018e038c06b86a90d5e003c1bb809f0cc2196414d81a705f209cc11482a1049e36ec6df8dd31b0e36e4168820b158a05ec27484ed0d2a1a7c187930284e7198432c82f91b7636f46e98d8705a209ca14dc29b070d031e6e586a9001e027c9eb8195011e000c35686a10d3e031c6df829b067a36ec6a28dd300ce011c07c8dc30832152c2b484110006351402380670cb20c4c26c441980c64b1c04c80e708fe08a46e6822f049e03dc6dc820b24350c3e2f185db17360c3c5de433da7ae06540478dbb1ba64b1c6b1806301de032c6f787251b0e208c26787c52542372214dc00f05360cf4099429b8542037c06981331ba213ac14d92e9009248e2150c0990d5e1aac9298228818f1aa4007809f0d560a3c1c3813300ce031c04a80f901d2032623f8642818f36ec00793d70541027e6e5800f018e0264143822d0046007434f809f01a20394314821f0265027e35586af01320a1c114822d0376098c0d68023003a027c24680e901f204ca04fcdbf026603e4074848109164a9c6dd808f032a4f5c0c8872510461d7435486af06ee198432c80c905f205ec275809f1bc6082c0fa40c99ba213ac189829a818f372c34f80c701ca) (q (ReplayFast.packedGroup 6 0x3a40d9826f243208bc110876f2516011c0578641095e0212320c1910c8220760d3881ba0d211ac8364641808e3f4423484131f9d0fee81a80391d462064140826f03660244031864110363d6c7b1829b06220124112876f256a4a2c9ac819108ee3c3c7af815907f6020a320c28104de06cc031881b0c823d8240dc2a7243120660ca9056902f0a6c1888111044a3c3c408c76f100b4a2c0c847f5a4323a8a320c0911eb63d8c188819508da0c3a31cc6410c721af23f6c0e709791f7e37285288fa306a41a747cf8a3a1af21e3c27f03520f1a36cc1a90db10bb617682e70cc91b6614691748c770ae418a45e78a3a13122f1c2c723ce1ed41ae43fda2fa07a21b8d18b0db10da623e84bc84eb18ec31a86bc84af095c12a86bc84cf03f422a80ae836b4b5441b41b186d21af20bfc1eb02db00c41dd4039a08a40f401c8fe282a3057c92e40b1900a0d3a01cd035007202c4105820f02a2372c7519029209e0a6c0af85e6821b064c086827482a3083c10581b300c6099c0488ea32052413c07c80470d8602140af815d0942178c1fe8f771f5e41a482f90630212064c07b8045249102c681a81b3036a03cc0588f3104661f7a058c1b501e640d4058814902a23ddc3fa822f04621fb4814415182a241aa058c1b5206a00e40b6904f036240a402880f304ce13a47d78193021a41ac0bf822f016203f41b89068816313a47d780b1021a064c1b8906908a6417c01e87d086e304340c983ef0f9e01f20bfc1b302fd05b60da81b12052014407990350366018c133809100723ddc1b8870d24be4a440fa8221044a0b3c117816d015a1d5c06980d101fa0d64834846d08d641bc369906c901b45f40f542eb8916088e1c583d8836303cc1338231036106d681a81b304ce02440da8149101a3cc411980ef04420bac3b7835b25e607d41678222901b06d41288ea2901711a4831480986a20d3c33e8805851a149a0dac1b501de2014798437f86fe0f12402c1b501ee02e481a8ea320d220142509028900b06cc133823104421dbc827928b0d86057c0ae87f79eee1fdc7d747ff8cfa149a3fbc10925b906d681a81b304ce02440da8f311d4608cc11082eb0ede0d6c97981f5059e0a6c3fb82228ffb044c0a3425d821a4b7212cc25d0d7209623fbc15f209d06d681a81b31d4606d43ef47f583661f7e13387de8fdf46042c5469187ea1ef22f3c79b0bce164433282e30d220c223f6c04f025a02b405a802d01fa46b40f541b1836200ec11093b500ed1fa6170830282ff05fc11047dfa51a08823edc6a70ea60d7a3ecc38f0cc91f5e36f91668fab1b8c33e85350a4d1f4603b87cf8e1a1cb496e47cd85a61d7e3cb878a807300e482241758092497201cd03d1fc640d401c82cf036609a40ba875f0ede4bcc0fa820f04161dc49bd8ea3209e415c19c835b053640a40af80490f360c342ea92088ebf08843e682331e3d04de3af918b026d1f361128221062208cc7ad417582ea41123e5c1130f8b056c096417582ea40f23e1c0fd01590bde34282f882eb40d40ba803920ae0bdc1078ea285ef06cc13482cf0d8e1d6c95a822506223f8a13ad28b026d05d6822827502ea415a177c2ef0cba0bda3e0c10d026d0bae13382ea806b023401a47bf80c6489a385c6970e151ef603691868e03019438047bba2f6135a3d8c39123111ebe04893468f5b1a5c95c47ab80da47ea3d4c69722711e6e02a919a852f019c14b421f80ce087a209c06d08251e5607f922c881b01b42064729811a1ca23c3c69d1a7d1e0634e88728eff000c975477b80aa078a3b6c69723b51dae35091788ed3000c8ac407b80be01ea03bc05f00ed01e602f807880fb017c03e45f18d3217c22f6c6990bd917be34c85ee8bd71a642f545e98d3217a2279c69b09e513be34d84ee83eb018c0fa40a5811a0292110c091044105de0478176878b01941e244178126105a1e1c06507850f2e03283ca83f7018c0fd41f780c607da09bc061026d04d60308134882b024c20a422581220892364c6970d910c5634e831489eb1a6c27a44f18d3613c225cc69b09710c6e34e831a86331a7418c43178d3a0c5a365c6970d951b3e34b86ce822301a4088476190561e6a39dc82b0e751d7641587fc8de720ec379475990761f523a4c83b0e911b5e41186d68eab208c3aa475790664a4a3a9c7bd0f751d463de87a88e9f1ef43ca47458f7a1dfa3a0c7bd0ed11cfe3de87508e6b1fdc3fa47338fee1fa2398c7f70fb11cae3fb874e8e4f20744084725903a2022391c81d0fad1c8640e87cc8e3f20743ff4657908e195a388c84710151c0e42388048dff1ec43ef46fd8fde206a37dc7ef0ead1b5641a86d48df320d43df46f7906a1d4a353c8430d4d1bd642086a68de720e435346dd907e1a9a36dc83d0d4d195e40f8656802b1bfc00a46d98dfa005236bc6f900291b5637b801486730c440ca827106711b36142822c8d8f018c37d46c5821a018493146c381f2011c92e46c18cee1a4a34ac69f23ed184e04c91ae8bcf01548d145e380b24582211c09b084502d604a80b481630254058420180d60802212c09b084910a604d8428841301ac104420580d60812101c06b0405081e0358206845b026411642278132089a114c099045108ae04c822a8bbb1a7c36e45a18d3e1b6a294c69f0dad149e34f86d48a4b) (ReplayFast.packedGroup 6 0x1bb4977491f856e0cb416a48df8dba1c9c2f747778e221dda439c5a113d219a434588270f421fa2428c3b30b35211e08a817890871e8c420d1b522c920fe342814105e520f632a82c890771a140a084d6906b148427948338caa0c6a3eec39f0df21f72405c6ef0d79168637085a08edf1dbc16447f58af215dc019476f8c961a222d0c9db0ede26e441a89a30a5e202c3f58751011e024441987f50b411fa604780910fd120d63b789b90a6a20d241cc2a7246d20d640587e70e4e1dbc4dc88350a3626343ff80910c1a45144ed48358ede158c4dc483390161f9c39387eb0ea2023c04980910c1a17c4329831b1259208e31180e890171dbc4dc85350a32202c2af4821a6760d7a405c76f137214d433e85270c42188c292851910a2022c25d84b101d226340d0851109fa202c4d1481d81961e9240dc67d0a49206639386dc90171dbc4dc8519011e024c279851f0cfa134c2af915709851dbe496880b0d4a023c04882b90ede0c6c96a87469017143c40548178d4e1914344480b811e024449688058d3a20dc15c92d506351fde29f85248feb0c8418c892c8fd324b43e4c2b906351ece04980910e391e5699386888ee3143c3b7c08f011a062a396c47f097603a238ec56f0bdd1c36391874c8bbb19f42ee46c580c61f249549231255a002c0fb45bd8036078a2dcc5170a01159e02980ae8ac3228c9e1838d22d90f1602a81e880230f14008807a8a471cb438b4465802201e219dcf630b3e3d7a19cc047015d0a8e29e84fa8503067c08c817884a3182c23042258cfa14a2110c5670d6615820c8c27f05660dac8e2410f81fe01348b040b982b6051a03bc5130a5613ea01cd03d007202e40c88fe300ee00e4087870d1dc202e4075825100ed043e3628ea281733f8c01c8077206a02e431f8221021e0894274904e84df16e42de8664844320640d98063044a09bc82b81b300c6206c110426f9032133c405822120ad08967d7814f20d5043e31f8063036609bc087904f0f2a05243f487951032415c110881d08ca1e540348f77030241a4798846d012a03ec837828101d1043e827879502920d6c1b3881920ae0ce41888221054608940d3877126f60cec08786330edd0ce61ad87950292206482b831104420a8c11281a70ee24dec19d8339021f0424087852320d90ce638e8f9a85470d6c034831104420894232877126f60ce41678147004e006c15180fb01d20a9405647959f5e052c7bb47738afe19923b7cf911f3e3e740ca847904411c762358f9c81733a8c01c80b900ed09460a48174817309440a480b884a33f8c128829a8d8b052403387950535190633f852688fb14d42af430f87261992110c09104e20c4418740b981fe05d200ac6fb002901de81e8077017200e40c8c0f5106902ee23e83d881733f8c03b90350072064405c8ea31042413a05cc29b1d46413c13f81b3017202ec07583670c820acc11782210ede4a2c3fb4191807240d403b81910e1a3b8405d80eb102e0444362470d90423a8a0c8d03500ee02ec01c81b30536415c18882250ede4a2c0c88faf0fea3a8a362c1b30d8a06cc7748e85062206443d982248d8b3d5c90c822f04421dbc87e88051f951a36310852689271cc43c9407780ee40f212ec6ef06e901de81a803904ba01dc7f1904f092620ac411449384de06cc031870d0926413a30cc3f507b1124e24980d10e3a0d9c13f80910d1a4ab437e928b10560d3c1aa82cf0d7e1b1430c86311fa51c76081906908da18c4837449386ce09fc04882b3045e08843b792b50ee64b8c9ac871d106600dc3948079092620d631f9068906718fc3188f6108da3d8a386c70d209d1dd603481a501d11c363ba870d04de06cc9488221045e03ec13f836705651dd613f93770eea0d9c99e90988eeb03ec13781b30122018c99f82b3045e18fc3188221215e1dd4858407780ee3f8a03ec67d0dc614d42924077a0ae00e481a825d00ee083403e826f03660c44112876f2516064414d8faf2052413c1fdc0550f950f060d3814680fb4cf48144077903240d412e826f03660fec03b82250622415a03bc26f0122018c3b792b525c64bcc9ac807700fa4acc232803d006e0f6c1e0859d1eba088c7af43fb807240d412e905704de06cc0488063062208943b792b5267a4b8c979935926ee01dc03e92b308ca00f41ed83c10b3a428c11190a884bb40d401c83fb04ba3f8a410c0ff02a10976410825d1d451dd695a846d26b1097612e8775209d202e40590688eeb02743ba425d84ba1fd4088829a9057069413f836705c20d3a3fac641209d097612e8f570eeb0a6c0a8c04902a109763ba882304de06cc3fa822f04421dbc945825d1f951dd6023827f04de06cc03183670566021411787750441208e0c98fae8eeb1dd437f83db008e02bc21684af1f5e41a40c9849f104611ac0d4906c9047019c0488095243203a4117846525f50fee01c83fb104303fc75143fb9fc640d440b83fa903f141c36d4817813a09bc0d9829b1d46415c18882250ede4a2c0c881111f5d1906033815d0f290fee01c903504de06cc048806307f620643208ee91cda0c4404a82250ede4ad4945935903221194742806901d2069c77e846b08f23be43198efe8c8309bc0d98641102e3d6a320c81904de06cc0488063243208bc11092b526b2415c033809508ca))) (q (ReplayFast.packedGroup 6 0x1a542d5860d02e6373c191895b12ae34f445d4dcf8132025c4598909043a3f6a487c29b065613ac4808dcf11cf3744487832911cd3746191833712c1373e04a832b0d6e1aec04c825f05360c843598dcd8cfa18c429449f192120cdc4f84dcb8a2a36fe4d9833711e936f62ba86649aeb006401481e89a7b15cc2fc821d135320642f547098e121a2a480c6bb0d6e025404c931c853736b419585050d761acc275869d004e035c0a3812f01b236fc1ac8dc70536056c1bd82ad135205cc48089091166366c69e49a98d3a23d44d488c5057e35d214dc0d701b213ac1958dad1b7e0d6414d8dbc9b9305cc4d44dbd8572371c282812f0d3a1bcc35387990ea20c5c0b98dbd11e934f610e8d3c9b8f026c04b8dc58a7e140a6bfc69d0de50a6e275832b1b5a1aec35b812f012a02646e282bf0cda0a6c12f82d50f32479c3d082c7062e0c540b982370a2a231214dc32b09d636b46df8dc5025e20ac15f809b012a36f46bf879902e60a6c3d083150bc214544d44dc58d761adc04a80991b364c744594dbf804e035c0a38d830d761acc98a4dbd8cda0b526ddc69d1ae936ae01380d71b5536e63da8db5a3ce49b26d6c0d701b20d3c0138dab828e360c0ad904891f704bc47d432b865613126d3c6e5129916ae27588f5025e16ac4a44d9fa376212a6c5c3211b151b5604a8097024e048c788809b0116026404b8fdb1fc63a2c7ec8fe101da01e40d983830da9363e04b8fe68e131c2441849018cda0afc47dc173062e46ec3d1432b81ae009c6cc84eb028e04bc06c812102b60cac1908359069e1b944a68d9f0986414c34e8d8f11f6142c0b984dd05720c5c475875107560ebc35388f30bf624026cfc1211b1e23d24a6c5350ac50cae01380d7028e056c0908d9909d61a74097894d1b3e23d419582bf063a23142618d8f066e362c16489b30e9e01f44ce850f09ba1a9c4b485ff0bfa0eac1d78cd49b3f13ac0b9802701ae051c0ad8d7e9b3717e4484494d9b361ac44a64d9b8136003c01380d7028e056c0908d9909d61af41ba85f31b360caa6cec50b2399366e34e850b1b2b0ae48e6432b804e035c0a3815b065623d24a6cd991b2a2532195c32b1291253601380d7028e056c6cd832b0dde1bb44a64d9b8dda23ea6cbc3231b2d366604d80970a01365604d809701ae009c28084c3028e056c09084eb025e362c26e8d9511ea0cac6c78d9792920cdc37289b29b2b02642838d951b1e35fc188903a9b2b0ae434e8095013223ac0b983ab075e23cc48085fb0dea1b6c39591b5031a0b2c05181cd04c222ca6c7c66d057e0b243af82d49b17026404b901921ca0c4488045ab8cda0afc19191d889d716ac27586ef01ae16ac27580d91b160d646c788b71b270c74156837a9b1f364c6c789269b271f5429a82210ac618cc6c8c6bb06f5363e6c4893d20a613746c785d3122d363e495822f012a006401484dd122e47cc48e80a303d6076479e4d8d8a161a9a6c5c5ab09d6220400c802906ea0c7445b81e303a2409a6c4c6771b0f1bac34945ab804e035c0a380d91b0e24f4180834f0b5624526c3c8e30cda0adc01380d7028e056c0ae80d9003200a404b88810402361c98c81811d163f64263820d1a9a3f5a6c3c881012a00640148e611e4e08347928d4d098d25060c08f348b57009c06b814702b6238c04d800f01b2025401480970cee220410082c51b060cb44a086df0e7a19942d5892f03e636167938fd903023daa6c1c095012e36067968fdf03023dca275c91511c6035c04d80d9069e003c06d809709d624f433b86930d661ba436f8927128204e4196905b09fe148449144eb922a238c01380d7028e03641a7809b012e0cac8248503065a14fc4a0432ba0920c8c4918d7f02de213c04d809501160cac196894100fa249c795904f030213ac7b8905502b2133c74e9053209a03b426e838308de49326bfc0971fb935f614181c1040535e613e8d709aef050426184d709b2122430c4241a3ce1bcc12082cc9aeb17e410e883725aa0c526b9c1c7039219926b8c1b9040518661c586189adf10949e18d6d8a2e13f26b5c04b010535a642288249acf45043454d5d80d235726b1c56f0b1535861ce840f223911969939130878711941e14d5f86061a4a6aec06d09a9356e24585269ab309a41368f8a882b13ac20a4d5787de0fac7e64d5584fe0d3a6a9c7350de9354604c828501d11b5636a870e9a9f01849214d4d8b2e07a26a5c0590065352629a83509a8f15ec34186649a8b0aac18e860b0152097a6a1c59b0c0e182405a4c9b8906326a386c5110146111c386818c9a8346d43db4d3f84fe0d62496c519125927a60f990c4937315b42c349a38dd61af23f4c5190d79168628c84c288871fa422185a11372263628c89308b431cac047808d131a063409087330b4227a404988351876268a3f4c7a70fd12636288898d23e6110a69ec6a70ea20c6264dc39107b1278e39f818c925b15a42b1837b078e0dd2221c44302421fa43d18841125927363ae880e92eb1b9c35e4873856e1d3c163444392ea21cc4f185a113d2023c049808d1876268c26285050a3a14644c689b9092e20d43f38723088617ec2e889cc98a714842838554987714542624c2f8bea1eca5eac6530b092ef61948318958b1a1426d4a978d0a0bca4edc3af098d26be1d784ca9263) (q (ReplayFast.packedGroup 6 0x365c11240a18cda143c34e809b012a022c04c809709d61bd43798735104e453c34484dd0c720afc287821d1b763ffc7de8f4b21c60cd419980a1248a119c23885568c73025404b89770daa37248f988931e3513ae04d80950be617fc2fc8dab13a214741d9846085371bcc413868e82a300e406c80290daa231410088791166082406c80d70136026404b81731ffe40547d38ff703e60b44467901306b2187480d85e511a900e66e582090d220a6c31c89e3129222cc15f80d9019a00640148097040221e401c8ddd11920d8c0f184eb0242054416486d50f16231496a8173062e20ac3758ff504223a3a464c8790d3a026c00c8029012e378446486f10daa1af446281731ba2180446188d503ce103c7fd8ff1041640426e8c6031ba137862878ddf0be6202a6efc66d26513776336869d0a0a147446189012651376e413868a9bb30b246ebc74f10621a2201cc0d9005208044a488b306de0d9c1b680391bad24062fb88d4807317cc04d80950132025c35e86d50a3a231446181730bee240421c80389baf252406c83670052080445982bf0d3a13ac09086d51b3a23126ead1b50591374e288850b1301360e04a8019013200a40f4826089d722ec6c1831109d5373604a809904be09643048d749b5b161c69ec71f0f21278e31c88b712930c7404a8099055a34f246ec2b7024a0b2231cc6910536372c10480d9005218e4471820112922374493850f0f1e209c37989dd8d3224d2205c681081525262fc893491bb1bc4440822f012a006401486d50a32248c46e86bd06c60db40f181d11b9a374c6e8891d01463c341688f3691bb2204117809b012a006401486010c0624d449581e7123a074c454c0a3081e3d0a44bc5190989186e239861a9127028c4c948658daa04944324639812a026404b86391152237436a851d112e224c0b980a31e2d2376014822f0032078c6e680d90052080404c88dd205a02641068e9891bb03340a888ba8f530cdc3d448a98c72082406c802904020874454836711b924067858f1505a23c7246ec5050d3a24244a484eb024214744c985ff0146278c35344eb812e13ac6c148a9843a18e406c8029040208bc00c8dad1baa24040f38909115223740f985c513b936b610e89498a2a372244fd17f24d918e6104822f1b96006401481e3129218e46d686ef0d7a180444f8dcc9b5b087436a8dc893e31a2447dcdb5104d18e64a4822f003200a431c821d11f637540f1890091f708bc04a80190052025c1b786bd0c0618044c988a903ce36b44e84639929203640148201045e026c04a8099012e3c5c7d28ff3200e23ec7f5823b1ffa0dbc1b386390d7a4004301900905a210d44794949812a026404b836d1bae27c44a48dd5812a025c11a82311e3127c61b1817313e2375445d4dd786c60db411780190052078c48081731b9a27c46eac3111b05374e79f8233211127c611780190052078c1b6836301b2080406681510daa23d44f88896913f07440ec889e9ba3026c04a84b108bd373e2b785869177026445d8dcf03023db26e7c09501323ca26e6c0992045372e06c80d701361a7c1ac800e9b5b028c0e98f129b5717e44c94d8f881e17a24f8c09903a224044f8831120f23ac4107908893e3420c7d982d120e91a460148027058a0c041048027003204b406d802b098a19dc26384d90d5a1a4236ac09b012e1454280429b841224f414d8173135a145449e8209053605cc36a495b881e17ba4a4cf1704763ff2480c0950132025c7898feb04663fb214dc901053622b40e8878692030a6c48680d90052025c4808201115a07444154901845e23ee00c802903c50a6e48680d9003200a446c831d05360cdc4fb8201115a23ec0f486091202464247dc0950132025c130860913ae075c415cfe905a23e8a375c2d11cf608347d144eb91ba0b447d0429b863a025404c88ad0f0e07340eb82610c12275a104c0d901ae02540138099028e13ac14d82090dd636ac1ac8dc711f620ac18088ad135a05cc3c381cd03a2096446c48fb8dd6036406b84eb053608246d583590dca371c33e8d89121a26b415f850b02e60c5c3d3873311f6192433984f113ca147c30e852691f713ac104829b01ae1bac6c4890d057e03646d583591b8e23ec4d6490f825e0b52473c6e50a491bae1048dac8dab36644d645ab8dce1b02104c29b09d6009c06b8147029203640148097064225242d581730412239c33e86eb0dbe149436084cf02ba056c6c7820111ba018c7b38e8b1fc20f9c36a48dd812e3f62375c90d0646257a104c29b09d6082437586e5121d082627580d7004e051c14d89490b5605cc19088dd121a0cdc4fb867d041214a20dac69d036a0c6a104c60d121a0afc06c8095013200a434a820913ca27b42b9895b13e2236418e8d3d8c0a097a4f8c5f9043a0c6c2f587270f49256e04c8097055a22b44ad81f31fe5256e46c8957843a27b24a4c02701ae051c6cc8dc70d66239c46e890f921a0cdc4fb48dd86021b022d5c9ad11ea365c19186c106022522195c6dd0e3e161214dc90f09d60cac14d83210a0a1acc2d582b912ae256c6e58d3d066e23744f888ba9b9705cc6e54d3d8d3a22cc6cd86a70ea20c6c4f8c21d13e1256e1908dcc92af1aec35983769177026404b8fda8b57243c275832b05360c8428286b30d3a239c33e8dc70a52) (ReplayFast.packedGroup 6 0x234403680670b2a38ac77b8ef507d237d47764e2b80ce38ac78083dd1bea3bca715c06707c60f7c7788df58dda23326f7cd6923f1233626085688b2b37bc01b8d5d1c4e01ac0338e971bea01b40338e2b1d420d4c1ed8595002e00941dd83990ab6124431785c50ba238b44c585350a5637dc4f389a10d0a1a5c2848305110223544664e2d80ce167c7544e2b80ce3a7c033806d07be3a82714c0cf002e02ba1a9c06d00d20d4a713c4b1006d385696491c69b6736cc20c4081810210c26fccef9086e39ba6f6cdd722c9372682883e520992716106909a91ef192c1644037806e37cc4df8e131bee271434291f911ee278641391e7238d2346468806d1ee9234646883e71ef523460338e7091571a2432b88248f8f1f1c954918b255a002496e40378a9a00da2abc56f0bea161a01bc0371c2a37cc6fa84dd1bee1a14287890b0aae378c8e3480b8cb6136202ec31d101500de70a805d07ce37b402e83e707c200dc70a8df300d6008c6e489e111a237e44558e258b2e0f126fcd11f0c5e448a6e4c06b004617141e288ab915635666ac820d0422436c31f90c29ab341fc859820f0c7e424a468c3e70b3e37e202ecdf300ba13747098df713e61a1448591c70f1644d43b683371271017670a8df300da01ac89290d70c7e017487a47838d0237da20bd1e7059900de70a83db01c2033c03680371f32179c25e405d841e105a01bce1507b60f841f380371f2a01743c18dc91efd1e0e0358f89041a37cc20bcded115501760358f891be60ecc2cb8f7f041a22ac447868f0a1a46aa01bc0e1019e12f4317803700d63e147cb859f04ee11dc21680df004601747c98383082e17941168f8c80bb01ac7c2863f1f1e083c0798f9704ee10b406f802308963c2402e82271f1a08cc95993410e5100de216863f0892114c01b8e2500bb08bc7b780f3041e09a414e87830e321ca4782403781ba01ac034805d00423e0c7b28f871e0e03cc6ac846f006e2344117803502f2064c7ec48d180d63e2c7c380df0046089c7c082330bca2342712cf7d1eee167c13b847701be008c1c184170bca089c7b64ded8d1e37b44174e2387c2441a710cfe103023cba70fc51d261d386e33486c89c2b386c1f78e1500da419a70ec6810bb1386e70a806d00ce3a8270cc32923d5385e0108017025938561f283e31be9384e33e8df69c234b044134e0f83ae49b23c6c78d0d1d38367388e6103023a2a2cac025002e180c2ca83ba8e1f382476f46f98e0a4592008c013000a00421cfc03d00f20e7c37c870e9c17141c3854e0987ca0fac8814e078c124642702c6090d79178e15b85e2929f075c4a74e0380da01ac0338ec320f6084485f4e018416083476c4dfd9a7a0b1a6fdd325053937e603590389bef01b403484d89beb019c7534df380da01a433b84d89be301a46f79053029f053c7d54def80ce3a720a5cf7102963eaa09bc13703f537b639a850f0aa537ae196876d1bd30d746f3c753109937968f382c89bc746d43f94de180ea3a726eec06d20993746107820d210d372600b802303d11c06342830e83ef1c040fb4dbf808e03e404147d3a30a0f62245c48b07b11a36370868c8dfb19fc29446178386080220bc4170c2e1bf43e947c183261f026d5c3950cc9366e00e812c8547145c20f82a29b2f03e40424d8b877201542cd49e390421a3a4a6c6e3129925de36e87270bd11f9e39387e692af1c443c54909804a005c3768569126223d625883ba91e7209c3fd858491d7187433d852691cf17fc22048e38d0a1992449c5fb11252356378918e919f012490448c98ade1612462c68509ad22de33f834511cd22ce27d8c9b09b5224e1ce8584910317fc05186dd0e46111a43cc68509a5213e283852109dd09262fe81d3052a092231cc32d06bd186e02980b485a342d486485e5219d08e64a4803883e303b401b803483cf1b6c8da82c6836b147c2ab40a189ba143c3ca40398072028445b88e3041203640668095003200a41008881036a07c40f9892f043e171449581e703a63abc79e80ed1f6a025c7f7809b213224bc42788e301b2035c04582d1212a0d640c986bf0c3a186c84f41b5916e026c04a8019013200a485a8f49219208cc11a90bb20ee18dc31f81e70b2e117486590c7085e2472050c039036a1bc436081b5014200e446c83331332028c4ab809501323d2a0dac639057e028411c89c313da1b544d6850711b217e410e86d5135a05cc0da486586421a5633d869490af0c84294482b866e36ea375c23b1e951a460b98ffe8c7302844868239807236220a8cd530aa9028601c8151014208e2275c0a303150cce28d8dd084731b5447a81730132025c1998ffe8143082401c815101421b5411c899d0a3213ac2ff8dd11b5513ae36a851909d637446e944eb8d3a1a9c3a791650242058c432423981b2025404c8029012e142c0b982bf0d3a3ffc78d8fa704721a9c3a8831705a208047fb43358d4e1d3c19a44ad895a15a219ac1d924d908962ff8daa8143054434e80390412026404b850f0142366c35386d50e7e23d40b9822520160cce10e8908844b143c27084dd10ae23ac8f988f30146063409081628143054401c82090a1e1a7405085fd0d4e1d4415f86d5044a372418b8d8b09ba18e2112c69d0bfa20dc38882bf043a15bc6dd81b50bd60c840b9860d1b7e)))) (q (q (ReplayFast.packedGroup 6 0x23a27fec051015d3ed615b8fb49feb17d472b4fed865a1f6a7f5c1d715c53fa6148825a9fc311ec2af4fd98bea31c27e9c64b0d153c9e1968f269fa317dc2fa8cde9f9f17dc2fa8cec9f9b0e542bf4fcb8cd61a2a7dec66b1c293ed60e682c69f6711ec24386429f5f075c4dc4fa78bf623ca7d1c391090610927cfc7490f693e760eb8f9b8d3215bc2fa8f99a302161a708c2b71c2125de34c856f0bea25da7cbc5751f2b1a043324f938a3a11242614f7d8d3e3df27c8d16505920adc5d24f8fa3e617627c6c2b717513e2e78786889f1347a43474f879f0a32dc2718a7e9f0b13742708a609f074f0c25384629f0303941ab4f7f8c92474a7bec67d0cc9268e18e89a29eef0454096481b8dc2206a723c6df1c8d3dce01b897c9edf00dc4bc4943806e250a7b6c32d1d093dae0b987c89ecf03940a34f65820202127b0c12122c91c762fa871c9ebf4d4c3444f5d8ce20cb43654f5b872a4f0a7a6c6e50a4d3d2e34084d29e931a042e14ddb8d3215cc33593731bb53d1633b84d29b2b1a746ca48419082203a79fc487050e3cfa328c83711be1f8c3284f3f845a00c49e14e719ce2212a79dc13b00653cc68e886ca9e5f067c9104f2d8e6a1562794ce110d1d3c9e38291c69e3b1a5c72b4f1b90521a3a78cc6f30db6209c8da88f791ee1a2a78ad1b505993c463c582c69e1f105c4134f0d864237ba562c14315893c2e0a1811e9e1301640f44eff9dfe349a783d1c71e0b35041b04eff8a42344a77ec5211bdd3be61b0933b0d153ba62fa8c869dab007c0f44ec38dda159275bc3d31c75008e01180df04593ac68d4868e9d531f240e2926c9ad335a43444e998ae6183c2f84e8f8652313a745c74f059127864f091309d0b208489843b7876e39ee0f0859a9ce320a48fc4e61855a38b272ec6db1cb346d48e34e578de64cca46fc69911bd394e33491429c8f19d42924e138d3217d42b788de9b6f1c9c7284daf8d2e2206334879490eb1444440470d8bfe1c3241ac03f10e91ebe283883484e309c43d74da58a0e45ba6d1c8971c25364e3778d929ac717d46b14d878602361a3b5c32d0ed91ca607e80ae852f03e414b441381fe104a076c0ed0e51000e001876a8c23023c35080931b62467c6d780911b4a4d546d186111b6e197c32c8e569c4f1b947234d978b5e389a4eec6e90d8124062ff890091d71a744ee47b38dc223aa023c0471b2d1cf61808d8884cf013c13346138dbe1cf2008ce710022023404986050c02184c0f28f428c2718043028e5c844f10941c684c88023181473887b3085a023404886010022035473084250062007c3094011802239c404680910c0a18040f282268c2707ac113ce5d1e71004630287b3085a1ae435b86ab044e09d40084227803a007c11380e70849004672980110be61a640498091043e396422140118c0a1ecc21680110062109407382288023181430986011ce21ecc21680b701860304046822703d6039c143827b084a0e4472e8f451e823d1c7318f371e760f942cf820f002139c673d8e7101a618143d9842d1d09194632884f49d0b024c04880b5003a089c81e4e7b8f6610b473880d5084a007c30280b49ce31ecc21686050165397672e81d703a2232a729c7b30d6e17cc049808d0122394c30089cf03b2091c3be8731088a0e642614e6f811e02443e44e6181a6035411380310849397644e81d910ed396e72d8eb7041e423a72dc20b041a3b5272cc57311bd395e2cf85c3088539568db82c89ca718144694e518d3a1b72727c1d9048d393609082cc932320a434547b38c021ecc30189868f67180c30285f3011a024446081d91322091c3bb87b29c97075c43b4e498a56157a723c3450df939160e985fd1371390e13e82068f1300b400d81e887871e24000800d07851f7e33e87de9c83044c00d802f0bce0eea71fc1b9040907de07e80b2802300440fb4e3d891a06a4369854a9c7719f429f84d29c7314fc27e494192823f9a19cc0f9067138de0d188469c6b03c423680349c67142c8f64e318cca1f64717c57d006538b63778642891716c424546138382184a320c3550c820d3a715c119256138a600f812c8173044c16e80b89c4f196c32f81c304fa080a712c053015923ce335856d11e61a2a3aac71b0eaa07726a9cd530ab1380e0f1859a806f00dc0908e031c27038406e806d00d2135461d8e130a95380e01b8df58242225a6eec121098d35de37086bc92130ca46f748d188aa09d2466c5f90f29229628e84ca90eb08ec05241f5835e07d231ac74f059916562ca8edf07da440a2cac3e707be3b7201bc0370a3e357201bc8d1006e1654376863507ca0f841f388a5053e21d2452c4c12242156c88f4875806e1bb42b485950c6a0f9c1f090610b2a18d41f390470b2a18d41f3806b2072165431a820f1c4e21d2450c5fd03b20b34447cd3d0b1921d61f383db004a005c1dd862f0b8a22842cf90728c6b234401b85950dda01b431a887507da0fbc466911690eb01b489283eb119a446231ac06d20ce37742ca83ed006e23446fa855b1c5618d443a89090b8a1744186830510fb1a146bb487580da417231ac06d20ba18d4258800301be01b40118e251c522354701822710fa21d444780a3114a08747a64e2b8c7e01b48214e038522083c7014df58dda01b489383ed223613042b14595806e) (q (ReplayFast.packedGroup 6 0x36e66dc91fe9b93372474e52eba42a1402974d0350ebe247a973c497088d4b962cf8b1ea5c72bc4589849715fd4aee34192c70cc94aae95592baa5c30ca45ce507787161f4a6a9c50d1aa53b3e0e88ea89ba33b3c7578dd120ed084e0e88212a5b7074493652d9835213521aac0d301a20d5216ec2dd09b14b5e69d821d18b94b1e16092c6a2e701ac06f9172a5a703941ec52cf860a05a2959c0d301aa18a2767d2b31d9d4b1e1618032a58b11fc25e52c38516080a95fc6c90d9e19bc62a8329192d4af618680bca573143495c52bb982a0cdc5dd52b9892e156252ac32923a6295418c52b798b2183c62a52b38422082c75f52af8d0a0b0c33242f79c7a152c0d382f6835704fc0d551ef8d0a47ba956c14105dd42ee1918a489d9f42ec6e88ece87870b143ec406580ca0f0a955c32d06522eaa425c76110954aa608b8664a54b0ae415b8ba291f723ec8fc525fa4be3d72951cb1303e6348a8b9c06901ba0d5417745619ce2386a20ed1730ac210748bb52a1911e0b1a1e0c4d90782134a94fc56f112545be0ec916ea53b29ec2848a72a537034c0688356a53307645c845e98ade17a294bc51f0ed54a561cc88f2a43f14d43d9447d8dc611f2259d21f106d129625984a501d14a4e2b985eaa5231bbc1bb528d856e4a227b3d2271ecd4a2694284c48fcf17a43f384f2a2771a64284913aa50b04848e6516ba2d6161a717c6810cca15ee2bd8e2ea4fb0e94264417f80b205fa93dc65509e149e62fe9278a12b15bc2fa90949ad319a46b4527983b21b6c2c5c75d236a0b3416381210ca6162c2644dcf8bea373a406c059101949de3018462a4eb17f42fa8b94a4e7148453d52718dc21492937c6e10a5149a637086fc84db03dc136921aa2831a6c23248ab8cda22aa6e7c6892282373a932c6e1238941be0ec906ea273075c89c52638c9212e22c5c3990b1549863b5925fa3a240d292ec60312e9494e2b785ea9bab37543854f1583b23c54123504783ae411a927c2ff0d2542be34c90aea49b1d14401524b8d361a645bb524983b24112922c69b0d32341a82ec50720b9490e1af92419a820b2291fc2cd0e73479c39c523d83e6169291dc7e70bd1079e0ec81e6a47336b41634441881e110280ac1d115d515462a88440971340545c4523786061b0291ac4d709b212242a5522f81ca12f2916c2870fbd48ae30683210c25417682e86a6a44f1214451522588f6228a910c4090732116290fc7e309e1354e24b8d52a43b074458652178d2e1a6469d5215890a1092909c51f0a4946ae8d58688a423050417b51978d32465a40bc8170e9e0b1c327864b0f29482e90585f70bf22d92905cce30bfe2e02902c2b70cda0b4a8ffc29506b9217601b885c97ff19a4336866b17fd47ee4518485090e41527b3d19f11463d9c26d51f7864214928f6c69b0d32344a8f2c69b0d3232028f1c69b0d322f8a40bc831102d3e0e7c18460a27720dc3f1913a9aef18046bb51db871a10928ecc6691bb146ee8dd85f70bf22dba8ddcb970bfe33da6a9c4df1aa546be41e84f0a35346a42fb85f916d946a65ca85ff19e9467632a919c9bd337a436551a583a20b1a8d1c5790aea1f4a8ced1e30991466e8be81e29e2b3c543bc519983ae2ab28cbc6970d3634528cac1d12069463e37991898f6a0d828c3d161031d38c633d8e30a30b0494166517b84760b328bcc38d0851415636f9054a2eb19a43368c02a237446c322864f1bb145be83191f8a2d7192c6fe51699e1e1a3a8b3c1211875458e7268c3aa2c31d2c39f91b50d4e193c164515f8a1e06228aac5fd22a9456e0ec81d7154d45668ac85090a0e33928accd010a1a336a8aac1d910e5453e341857d0cc9452e0ec81d7155d4526287850b1a01451e03a8156a27f125c2a9513983b22a92897c5f916e544ae8da875d059643942c54e55856e049472a818ca24f14542618c3b22470e34890c057077544762878c8ca2371e546eac6db0c963752679c6690cd633ca881cbe9220319b470a50f583a22c3a82fc12120bd41ee2fa907aa1cb0e6409084c89edb14442878ce48a9f0cb47b6854f06be379c3b650e18a1e4382871c50f0a2231ba870c51119bd435e287851119cd433e28a90c980b201542644e038c02380a730c601114610a423d84871cc2380a863c6051cc143163359328a18317dc84c45e3865a178a85fc50f1cad359e2fa8d67119142d62fb8f1ca133408c9159098a16317f43794a9f83b2075c54f50afa3022322854c74f225d422623d9088a1471d743db50998c1e19bc36448ab856e22aa84ac1d32285422625888a2a1070604222507b8bf22d322afc51b0abd41e64138125082d41d625b8220a0df075c55847038e062092836c7910e3e26e2834c2b70ce6195a831c82723ce0b1c3299142a0bf34f4166505d8ea64c426dec6851b7938467089130a0b746d447bc82911ed157e258855ea0af1a041e984d2a0ab19d42935047856e41168228791058d41162b7871f0b0d410e3399328a07b1834321503b83b240d615b82c6a05b076434b86358c6a1a9a814c6dd0e4e408a80ac5f52029380e018801f1c05408e2b9860f0bd1406e0518444a033040c159487390e61a9a5c4cb890bfa17ec5b54b89971217fc67550158bf217dc5b35013a27e091a805c0a30dea1cc42224e03872a0e347015001806e) (ReplayFast.packedGroup 6 0x37ea9e4ceb907ce42aa0b6c01d02d94f1e0b98786a7834e8426253bd8b8a29fc50285cb150a4ef49dfc1d71bf54ef62e28a7f0bea2a0a879c3eb21e54eee28e83b309854ee633e85490a49033e0f980cea76f0aec16453b58d5e1aac12d8db2a76706e41e2516f8cd217f48b740c5868a03129d8c685028213629d7c6a10a2a1af21e3d055078e184a9d6c5211c354eae35b86bb04bd4ea659f81d715394e9e97f838d001d1f1626287c509854e963348d66a747225c28c93a180ae130a18ac337057e0c527eecfdd1e55498e143822c936b19cc0f989b48d93148489a87e324c61b226f3cde70c713f760c08fdca73f075c0e88b2ea73b275c0ec88d88eab00fc11d875510694e6e016812ca72f00ac1dd5395a2fa0f123e2c11300ae1f129c9c4e723f94e469848386a71f11ec8ed538d8de24d0628c8568a5d3028c51052dd82f20a0e00d8282a5030afc18b4dd5834605e26cbc6971ba907ae02c8033075207aa1e1c091011e3c5a141c02f07750806018802f078507060e0828304011efe0899281028d004e00680130f7d35e66cb8d790b35154e1c6921488f311e423685529f9f018403182d6867b181419e437185ae3f3c03083709fc3144c29784fc85170a2c103452d8a5a3f8427d52138a2a38e28b5c1212635418e0a081669bf737ec323916a9bf7418c34540f381e637ec03d51d9a4da2ce224fc467093d07ae02c81eaa3a3143c0a84fcf85a60b5c0cc92dc9f7b12142114edf98860cdc5f44ebf868603126d1c60d218d367e28586f29abb144478e49f38ade1c7c393938d0b0d279e18e82ad2521274e8bb93c0939719c497449bf8ce2367c3b649959f9e34c42fd8cf49317070c10243898202019c0d4838892fb03f423d844b015e007c21148bd917a1ed24b7c51509f9258e302919092170c84909402590860c5a010c2b923b1005e33b80250042005c342890b025a368a485c06900ce0c140b34903a3a2459247ec32306a523be28686f2917b1e841a9486b9f4e21aa1a9c2b9062d03862709378819f0afc169405d82d61e02012c0250cee1a1448582b7113219f44f9869701c203747b791f31aba368c4ca854b024214348c483af13a617ec8e640258cfa1a04342889901c2037401b802513ce240c4b9869723e635744c5854b0a1a462428a83af139617ec9464025804a1e7433e803711de25f444c835301c2033c25e89630a1a017445e831d11fa17cc37790c70d7a183428a85610a42259a47ec6850cfa23bc01b889912fa23a42868697251a038406e85150a96357202ec5ff1e39009601b867d11de25f434b868511d2226402e89630a1a009494684c11b4500964b18025002e0eec06785f30bfe22f418e80af0b2e4c3202ec399006e0d4c1d9851d12de23cc2fe85f300ba22f2477c67d0d0a038406e91f31aba368c2a5812123120e641d78fbd11de3e9c47e49b78a7e136a32bc69d0572195a4b5d1e70d3a0ae432b86f30a0a4672492cebf0b3e3b7a44cc899124a26fc01b85d712d526d615f832305a5249601b896b0ba626d49a089b70cd61a2c41391e71c1e24929c6d253039a086c12d5341806e17344b545bf8b7e4b0a2f4c5f50bd1494e2fa92529aef1a7c6bb43b78c160eda464c5f5119121463038850906b03bc41a524f8a264d0262dc69718b5462628a84c2925b19e4374924e8f8f1bc4496445d80c21f1a22dc45d0d6e116a8bdc3eb007a01e2120d17b047f1a8c11f8241231145ee37986db0f6a46d48bd8360a7170aac15280e8a713142436d53878092020a9c2c67b0c4e14a29c1c51912994e0603e86d304414dfe71991b722c92086410868aa6fb0ae49bcc1251bb1208e3108822a6ef14e4346537586920d1c0745241a4824bba9b9c26304c20a9411653718a421db29b7c04d24114db604a809b08c14dae64d80bb08b14da60a184d926cf4bd426b536582860bd24b6c2b906521c1208fc65d023d0436086874290d331943078c6690c321a426e84e110c121a643484e312d94d8634284d8a6bf0ca4511535b86461c129abc2c323f94bc69788c9ca6a7228c0075351a45e152a9a7c60104c2098c2cd82a70af208b29a5d2b30c854d261308263054e08b28f7c1e3037247ba9a3c21d10093cc61948f3124d9091610e8244a68b147c2b153418a5613f299fc66b2591052e0a58e9c92af087496d89570bd5021e20d808707414cb615c932ca67b37d48b253398766118a99ac52b0ac5316e34e869918b54cc634d869d18814cbe2ff85f9186142062ff85f918e936e61948db88dd743743759080a62f026c98b53278d424c9a996c329062d36ce20d800f1b660f32159c0cd01b20aca995c2f124220c32993d2c711c54c967018424a63b039c98e5323843a0c52917c0d1245d491e0719246a63b035415944199c064f0a043c1ed010e08cc20c419f837608aa08cc19f0232051a87bc0d301ce12f432150d9834247f22dec02d0b793bee86c8efb041e43da98bc38d00654c5628f8deea62710a42bb838d0b354c3e97b828d25a14c361568262a60b058479dc0691e754c0e9598e2ca6031bbc156825b0d9a0dda6d9c1ed1b654bfe9e2800ea5fb17fc57b47058e0a0b1a866cee521d6083c86652fb828247bc54b92f98512080a97bc28d0c514bd624483d8a5af4b5c5cc491f8ce2247a978cc5d06463012977c32906bd))) (q (ReplayFast.packedGroup 6 0x224aa43c5190ac5521699d92ee8abf1bb42af54838f8a1362892c0a908393bde77b9124a8630c743779430837f06fc2c883c48597161c69e82caa90305cc68b547f8d021362a3ec5f50bfa2d3aa3dc57d045951e608d82c4a8ef498c12c54758bfe4f92a39c52b249e01dc1c6947185021eeaa37d3fb061d51b626c81130781170671d93e70b824622165c2b9059511a633c82ff0dce1a4a179c2f305ea0a242344d878cea361a05cc4c50986015c1dd802f071e0e341c584d309b2069c0ad92b1028e02e400788e2a3df15b42f3851d0242130c1cc8e9aa3af475c16941658282480c0b292c723dd51ae3b28214a8d3075ca3254678a7e20eaa32c6dd0d4e1c7c3a78154a7c717f40ec87fb23ce05569f1858680bf018402f8154a8c71aeca30c4c528bf04847b4545d909a516e3a992eea527183c949545985fe1b028d8d3bf158d44fe286913e9b3738a42bf91b11b354a8615c92a0a8af4dd4a0788228b6716cc14546258c4a149aa2ac66b259549ee3728374a3d747ac42487a10fca49ec18b53d9890a4f62a29c17902fa068c27d4eef9de210d47775451813a08cc37540b181621492408d15d1022101a274c15b09d24ee40a3544f86460cdc635481188f6108a238c3f906d110562388414836706cc40882708c9b1b6c3268584a89b17ec2fb8d32a8970c7430293aea79b4f342805445809e1ca2937c04f015d40be33e926ea04b4aac60250218bfe17ec5b94e9b83ae51141664e959d2a408474d820d205d4086108820b1d2d3a568128e95041e4082a24c04b2411511e34e8794a88306a434a525d872a10a28a1c51d24b944f630186ed22791fa637687e899b317ec2fa8cd89c630ed445249a18c9a450a44cc7d5288219ac67e88990d29267634f84c52762130c095812907aa4b1c71848998faa2c0c3ea866b19fa5124a2385f30cda1f545ee9441069a0d2c4ce88991342199c2fe85fb16e2334c37093d71072470406454498faa19ac67e93bf288f171467d47d5a88226843ea54418cd2192c3238d032882342c58681d7058e1e4438f943f0b11511669e8588a8870f5426c53db8d6a1aec9ed416580aa012c0b254418cd219ac2e28d1093432684334866b1a2234542e286691a1619a458685f50c96075c822543f873216824d0c61d134150f6305825904c61aec79f845ea87704948e6543988c6117c9ecc38d278526863358cfd0cd619b45f0853500fa0d344d089a527b250de25d82209c5300bc71454358d760dd2a19c2a9040550c615683729def3bcc1f58ef6a7ab1b8c9bb93d501d13aae15c85f503b24f3c10e8eab1c9d50be15b9378a01717fc80550138bfe028c2889012a85b090c0b882c6a8570eac45254298c12166aa13c1211bd950968bf9194a617087418a42f18cc6196c178475788d606743ab50bb889e45e2512ca2521760cb419b8a369e03112c059471582c20c0a37dc6d325ed1b160e0930b04c101ee10681af007601ec0ee86fb0e2911a60e1820286ff11a41ee837e8b830e2c78040138d8a004c1e545bb8b7617043325423890e35baa10cd730459507e2db8202a5b3069496c4137861e0f62004c009001604da6a5c7d91a9501ee07a807aa71f11249c7511f90860d4a780c3f5091535068ff8d412349032637080e9104603243464ef39e023bcc1f2911e9e030f741f08f00a81b1a64a06541d9436506e2ff8a6ea83317f42fd8b6ea82f17ec50b4e8f9d1e324aa0acbf9192a0c8c6285413a8222edc19b8c0ea8230cb41948ba4a177289485d8a58944b289451a414fa0a6053c74e52f1a5564bc254bd2c7152d503e37093b8a81b1a6c34e8c3c9fbb3f747b8449f885e127a9afc30d152d13de0d184f7244528969af8a24a8170ca41968ba2a81304740bc538782024e1a970c32d25c1501e54f8adea80b17ec5a9540381fe50060268084a27703fc044501d8bee44ea7bdc173203927462fd85f713a1261630389849e9f087404d80950132025c0518f4f1e2e103c0b98934928325047bd53ff824a446a4c2c51d07664db2491c69b0d3a248a4c0d3ff130a141c4c053ff8a1214344ce4de79bce1daa920c3af098513fe28b84fea477103c2fb923b09dd46f61a2807c9faf46f427a44478146111a7bac50f0fb53da615c92409e4b3c947eb81811ed1399e0928f689ccb143c34e918e9c4338847ba4e639cca4ffc73182311ccd4ffe11982351d594ff606c80d700720d3a755c181059539967328eab04763b22787c1d71e1e47e29fdc031005e0b124bac60512e94fe6094813b02c94fde34c85f70a221bca9fac5f5208d3a2e4648d671006192c7454ad184c2098c011c02315a1375601785b91baa13ea9f9c6a5277d0de634f8378a7e3142c2878c36a7df143c68153ed8a1e142c63d4e7b8c120ee473d53eb84c24fa607d80aea7cf14fc3ff4123857a048c16453e58a1e1bca960c329117a4bba329d2c10ca61622964c5fb1bf5456e33692c9206943d68ad90f516f94f8e32982c6a7c3075c3c353dfa77a2a029e5c5fd27954f762298566a2f703d48bd53db8a6e158a857c5f5215d4f6641187d4904319b441053d78a8e1a329eac4bb0ad14f4e0ec8a8ca7a31a0c17c47e78bee103c28487e6a79f0ae491ec21d063544b60eb88fa9fd319cc91e435d864644b41ae821b1fd14f3671b84fa90af183442b53cb83b2) (q (ReplayFast.packedGroup 6 0x5ac090802488434aac34b86bb0842305428782b92511108634b8f7484db09b435d949b09fa0a8c18e85c1084214f46b48c3b024238a47768113022e13643dd854094b313840a847bb8f76312c34e91650572479c8e687b521ae0d7c8f9832106464bd4a2e8bf08f77143c88d84e11b2a29222a0cc8f14b2143c270911a8a7b0c742e086bb2936140427e826d0a8214f46b48d990d5e1314094812b002e130c09093171bde35cc8be87bb191e305c2878d9497b71a7419187da8f771eec6258f8d17e11eee2879161031e02745ed44219ad234ac62e850f06630ae434e9285187509b635d949b09fa147c28082a3063a170411784210f7631e400b8f6104da37bc7209463175509b661d81211dda044c26c86970d76143ca3189371276291c26f86f30db6475461287db0f6a21248da924107a60cc41b0922d059a313c0eb826c9ec330ec0908f69189137bea5384cf18761aec2618057071a366496393270d5e1ad409491db0af647cca5682f298f31aec2e082a309fa147c34b91d128be30ea3ddcc8d182a1a5c28786db236a1eb67b08c3a884331e421086970d76526c27e851f0a020c742e08d990d5e1ad46f789110a1e1eb4946832117361eec2708c3b0986529c51b838d00ae133c96394a303860be26f7d16718f20ae428786970b82473263cc4210cd21aec18e8c0d18f2509c2624c79863a108435d949b0d5e1ad4422cc0d09fa147c2808c3b098604841c68845294e0fd463091db09c62942422c2b9176a0b2419b88450f1524260e19210884352cc28786bb293613f428f89090d76526c27e851f0842502c6f744218d76526c27e851f05460c742e08501081252cc2888c2b188e426462291f3183a108433486af0d6a476c77a8a3f09c604943449379105e0ad43838dbd02a60c340978c78a967170478e549ba93638dc61d51d1a3a23122a58c50f185536be2878c488a47148c05247bb8a1e36ba151c2a30d6a1aec33b84c3098a1b043dd9483279a02e424183d30c3152be33182f2a81350248dc81788547172c1514d5f8572075c6af42a38d6a1aec2eb82a308420f64a4154ad8d0a1abc90a8fa305ba36aaa55c0ef006952a634385d8a94b17d467b549d8bea30c2a2ec6af0b760be26b4c6bb2485017633883370d7635a4344851f104e13f43d0805c9dd33ba464549bf8a3e04bc4df476ba8ba1daaa38c52b0abd304e60785f518255056338828102d61aec21086b50d720cdc3c08751109a1db4365851f0c1a13eca0a84d5095e190c1fa825308c5396672c874aa48714fca4e8e389f1b0adc19192429c83147c6f345c18d761ad42e091f31c821314a4193cd0b96326a720c5c10bce52a4a5286b50d5e1aec2e091f308423e348ed868528e252ac2618eed1c82045c2dd82f4a957529c7c654a98b8247cca3885d8a94b1ad435786bb0b8247cc2108f8d23b60c7418651db898a528c9d893cd1dea326a7c6c31d060a170435d831d28e21ad47e6835123e6131499a81212092504c2fa91db294a52a48ba84dd1bb237b47c654a9a55634eaa52cd2916223c3c69351db98ce4b846674fcd8a7e484c33e8525034202c263cc6af0cca0bd42d78fcc8b8351c48ed831d0d761ad42e04bdb907209622e0c4c31876170409093cd224e0fd4a539483294a2f6c63c54838cee520c36054a798761a149d884d902263bb263ccc79263630225edcbdb186a3c9c5cf4bdb85724c6c98c866d17b552966198c771ed233e2a38c6bb248246241d483b3098a51c49e654a39b32131499a80171ba952862b38258a93f48240a551dba3b630ea21dd04b087641428edc6bb279a476c216924109860ea4a38d215282b51c427e47bba48219dc26184c50d820ee41d493cd0f96171c3dd92f509b1386616c83509207240c70c5413a826505200bc0171bed527633e949b8502135a8edc6bb187610b49e691270986526c29e91daa9371aec27e828107ea13528edc42d0d76130c61d91db2799514e32e86612841356e2a38d5aa897514c2805423823a05f26eac129025600ca274c11309d10e561ca9422884310846ea42458bf20912296c5130a594f76287818aa7af1bc4a4353738dde512a3eac54d0fa949f628e927c810f4964043433d855a0cf23dfc1590f7d3afe17d8ebea22f181488b530d8cfa4f5a1e1c08d07854c0607e93dca57f1a5c7f652498c0a4c02916ce1b257d194634d8650a3bb0c749b950458c0a4d226afc5f5208911b63738d5e85ef123417b426d88da09b28d1c5f92491393e2fe8e4e9e2b17f478a514f868e48b288cc6a111c5445e18e930c895b146c2564ef78aee468a77ac2c1229d3bce0f281e903764eaa778c05523b93bb609680572311113e029838d089e0eea1b5c36506d61af21efceed1de60f9c1f183df1de13bb677b8eed07da0fa477a4eeda22e0fbc7764ef79dee4462387c70f22155266144820687e70e2c1f954978dba1bcc38f88270d16191c3258585239a37761cc8ddc9d63138475891f0a92b195418b4e3b8a7e145471d8fa309f538ae05c86c0916719dc29f8e391c8e38ac45940cf8ce6033aa49c61d1c4d150e2a1868ca923143c36d421783e6085a9aec16b0a010dfe9ae837ea91f04ac1d884c6a91b39148519310a86747d417d94332559522e0fe81ca86f3146c1bc54898aea2142742c3231d0946062b685fb2302) (ReplayFast.packedGroup 6 0x54c0c4818f0ab203d401d87c1087e148a484c6af0d760c7401280ef181624544888ef511ee242451b4917861a3dc2484c9090a3e3ac2484ceb10f66148460b48f7898a4ec46ea838b098523ce48a891109c2137426284c3146e301c1cc91f324820e8c6048c0f1baa17ec7d3928d18223bd45cd40ef804a01749f8806111e603bc1b08f5f0f6a192c6f240ef830609ac148911b0d6a1ae4117868f22d2209c41781cd0e921cd40c4818f23e215640ca809d007e03bc248846b087e00d448c943d0c8523ce012805d27e21aec26e88f31246245c48491f324820a4448e892b0bf6463a479c06111e60a4447b836091e71aec27084dd12c2017400b806111e60d7c47bc7b50f6e479c47b496189860e642628057147204b48f99241022628ec5208fa70816290a484c02500ba4fc435d8099012a248c48b825923e649040e6891d125617eca3248f386421aec2618399098a009402e93f100c20c7435784731212063c04e89b50d0219f48cb8ad724822584a09928d11e62e9a56bd2e1184d26d609486af04023bc46ea8d7304b1258635d91f32482258461685f7189925862fd949c9213416c3a5447382561a149d884730716198c4848dd4920713847198f1b0e9520fea119223034220fa45ec019272d20f60928a4a90130ca441047f382e64cb23f8c7f10f6a0d7c48585548fc322f41af426f861a414a136c7f3105244ca132c125147105ee290817a80c31aec570405d9bea0174136826f06460afc35d894d00c2009413282c90f164b549408f69290113be15f82c909cb1d3c418878e84df1ad435d826d00c2253402e8df504de31748e3878b0ac644d494b426f9bea0996880805d9bea1ad435d856304da09bc012806100ba2eac5d086bb129a2eb48cb851f1ce2386c272882723ce20f413244e5a3f22eb2132c51f0a161f9427786f280bb1ad435d894d04ca0ca402e851f1bea240c5f2850b02e6258499641ad82e64b02030c26f004a1aec35a81ad00c225345d682659bea158c28f82b917ce05cc285869d22ca1e2c3f192d509e61f248e685e1180501860d6826f04da009418e80610d6a4f6c036807d057e1394586817311fa1e8c8da826489cb0c8c2e585d109ca1e644da8d111a5e05cc9f044e5857e479c132cdf5059101860d6806100ba14d42e885d718a2309c56b81d7206a1e443b3872504ca172c62b42658ce607cc2b685a707ce08520d6c6bb0d6a4d14137831d0d7e0d444ee86770d0e202413680610a9a1aec35786b5112e16842b187c509b204841cc83f5040214dc29986190b6e1ef42ce85c7022e0b141818e2b272a00a40d68d73029213942b487e126021294918825904ca0a446f581fb20660ca4a088ba9156615bc74d49618f4e1d44399884d1efe13c2277c4ef0bb62ea2404cdf31012225c034806702ce385a404c31d060a09be404826f096e12c49d188970b4217141dd83f3276238a2404c9610282050c404889692c31a1426b85330b42186426c48f5812a0962422c40120c520861af933b23f1202e2fd946890134e8c096476f987e31746278c590a1617d46cb45418d0a37da16dc649229909b6357831d04da1eec35a86bb004a0b6c44b81210b424e0c9d1854d0a820b243c5874f25aa20c4404880b1906257c3b7480b85921d3c418878b0fc647e464281730ac6147c27886492631202660b91f918291eee15a82b70572238c5cd476f993a25740b98353255611ce95788e3025a11cc963476b98c617062fa8c6684db1ad435d831d05b6225c9c185c104d915062a0850b1815150615c850b0a811706090891512be4c6c4b0426d8cb637dc13645419906133644c9318871f4bd4405426d8b42225c9d186bb0d6a0e3c13681130ad224c43fa88f484db196c2d084d7101614cc136447387164ec216dc5a10cee2774a4187c507ea0e2c26b85cb25e90a3e71f828e84df1aec35a856883e31a1c182417b82e6142c8f540618d761ad4030856880db3524404406180c20c7435d822f00da1f14829406d8b42225c35a9487270601b444b815f20a501b635d86af0d6a059c13781f100da13348ab838b02f6059c09481491c320b6c6ea81c31ae611ca16dc02901320b1416d84739f62416481f81b3207109be71b8fe683e3520c9d8830480c34e8c44b812d022a3f9c44b8e17004a0c74117806082f73e542d6947e80c3225c9d1812d022e044c01385a10d761abc35a85630ad214dc8a9817b260211cc2669157255215d41f9842d094a09947d8906b1d4e3cd4030819304de07c2239c897274604b4089948309b21a14237c30720a50cc621a833084df1abc237847320ce41cc13791568663119c01a42a38a1606243a58747236a1f8c8d7426d8b5a18620c1c35f0f6a1edc8f388290edd017635d86b50ac5009635a86bb266a0c7415185c104da1a14012854100ba143c78e405d8a820c742e082a304da1a1401286810d761abc35a8183181a2ed4198805d0a222114a0a8c6e83071aec34b8183188a2e8c94685111856130c9dd839911e6310a0c1c3311ed2060c9604541863a1704151826d0d0a00946b485411896323c5f88323104115061368685063a35a435d85c10546199c012850f06622eb429ec2b7098a10860909318804b35a40128d2b193a3174602850f17b5009635d92ab084231246468bef254a1dac28f84fd098a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c479e4919811a024c78f49158a32132a484cdd5098d240e37385cb0171115e22b856691fb01440f448f38976190a0cac195032606647ef41959f4206547d645898ada075c2c44893a26244dc7ae438f871e45c2439c69710e5101637086430a4e040420292c4900b0764a2a47f19c6e13dc26247e188be389422c47c18f8233b42ff8b8a8f8317f42fd8b6c8f7749d439ccb8b0bf234c22a8c1d720da383a21fce29044d0a8e0e6926c80c315b4449405d86964e1201dd14d081e1542012c05d0076009439c806118921aec57087ba80c3017401d80250e724524030831d0d761abc1518c3f15aa1a6c21f8a47061a04947b887c1059247343c9870709e2309492091f3189e17ec61947c1856a0adc5d5868505e6050c9d0812c887f1ce401d80610d76130c21f82b7175611cc07a443f8d76131409084c3004a1ce401d893d127210fc02e914900c221f41648bab0f263c9c783872b18ba0a440c7867d013a26d2151c6bb00ba018439c843f007600948a482b90546343c58587c114f621f45f2867303e60c8c3cf47c185721a7435d81250aaa4734659924123e6336468442a3887e1ca40b9803b0e72018418e86bb0d6a17843f092c106421f04812867d05451f0634282a310fa2a62151c5250a3e2b84151479fa3ae0d7a3b5d1e70fe11ca6092937e887f018401d805d063a1aec35786b50e5210fc6464729804a0c74030803b0d761abc35a8729087e320a394c03b0e720c7435d876b248231a43b783b318ee125c1d483b900c230540b98c9712ba257c0128ae30aaa295c07a84c517760c146ea812903e6077c0be8ff7202e1274721872904b11dbe35d84c28ed700ec39c831d192601843b585fb1f1e31da3b5c7390d36018418e803b192e15b460a82b900ba00949f686bb0db63fac89547398d6a1abc35d8061087d1b268b28de30ab113be0eb9238887f10fc27744b982e6178221fd4590cee130ca41843f040212e2277c4c50986520c21f8e2909730fd497a40b98bae174405c443f8cee1ce2198c17d24463cbc01780e507b2136a05cc6770986520c36087c501720e949b3432f8d761ae4a1c416f8f421f9418b8655097103c60d1922280c30c7401d85cb00c230540128c8302e60174646914902de3274078831d182a1a7440286f5106e1ccc36487af0bca32620b7c31d0076172c0308c15004a320c0b982b90d3a01748a480f1106e4b54432831681e332642fa85c51925018601d85cb00c21e7c0788bab1e4e471c3b58c5c81e300942e5803b0f3e30fc34d805d189224f449c806122921abc11784ef148e1f0462e80f10f261d3c39587350d4e063c6298da509be10fc61291f3186503c661f8c5d0a420a8c0b7869b126e0b341648655056a36f46278c590ede076c2fa832f0dea45848ea8733031e03c4198884e8f83172c01d879f0d5e3bd40128c3f0d360174624806122921a0435a876b059a0b240e682b51b7a313c62c85f50de63dd48b087b50642063c1b08529013a0a44a3b479f80c200ec01285cb0f823da43cf47c180c24dfa3ddd37f1a0107168e381c511f91e7e68b91650ed7479c3da886506bd1ce636087c509ad1786191879f11f9155609291650e7213c626f914689df1aec3578ef511ed10e633e838b1ab60f6207ac4c3276203bc41d403b81ea00ec15c869d00c2017401286b522ca1e2c3f192d5036a4c6c98c86490cce22642858173239a0c5c3e484f109ea0c8428f85e10a4a34a20dad1650e9e20c489940f58076018401280f5087213bc0da447387ea4ec20dad16523ce1ed43c987350e560ae434e86bb0d5e1ad4287835f25de38cc8e6818f064206d44b38969178232d434285250a3e155427084c5098611cc52e41b58d761ad492091f319b22f7c3428d0b19aa149421f81b4887303d401d82b90d3a018402e8025063a4fb421c91cd0ed6018401d91650f164b5402e8025063a4fb415c869d239a1aec35784c3098a47cc00b84ef0f761f0463e8953120605cc5298317064211ca3e0c5fb0bea31d23ddcbb70bf62ec221cc05d004a0c749f6803b05721a7403086bb239a49049dd8c5f0bee319a07ac05d063a03d421c8c61063a017401d80610b92322433584cd85724c6221cc0f500ba00ec030802522ca1d3c418843902e632ac2e48fcb19f910e621c806100760ae401284cc8873018401d91650f164b5415c831706424cb43e487e301ea1a7402e86bb0d6a142c8e69241197e19f4292851f09e6178465d40f580760ae434e806100ba009418e86b501ea321c65b8cfb0a1605cc8b291cd0f161e4c3f192d50e560c5c47e932d031a0c845f48d1f0d0a149428f84f3087247cc66f40f580ba0c7407a8ee90076018402e802522ca1e4c3a7872b10623f2c3dd8e3319f91eee030803b22ca1e2c96a80f50bea017401287bb02e6173465547bb85724cb418b83210d2a34a207ac03b057201840128d952632142c44c403b80c2017401293f1007630dc34d8f190076017407a8c430bea311a291c835251e4a1a07ac05d00764eec61585f7188d03be1c592f48077009402e93f100c20c7435d86af01de302c34d88f3007627845cd403b804a01749f880610d5e1aec18e80ef18161a6c479911b122a244411782cf121230443358f8b0d123764413882f0f761d243838735007628dc262812902561fd4609403b82ae) (q (ReplayFast.packedGroup 6 0xbac436896316b620142878c1122aa219260bc40926b921965aa851510c930464368bc1164e145493c4805995620145e14b5b90da306c5ce8e1b0a2a4a324b1c86d26e6258c5e08b478a0a377a432c86d251920167178804866b0bac19a8543868a369219ac543062e21b45a381730a160cd441b92d525020c8434a904310da45545ad4805857e2d5c0ec880510ca1e1a19ac86d066a2c9a402cb57100a32e25a3c2eb0a86258c282817310da20dc96a897186a6151619089e68a8746c418bc3170a862d642fc8cc28a871a7c37082eb062e17cc18e87cf168d0c5e60f897105d621b49c18cb7062e2d64287883725aa304460b8cad0a8614549468bc48a8719fc45b82fb0a86151463c80c4982f05cc9e78cc2982332dc2878a611c6e4ffa18bc2b90dc221b49b9831d055a258c656850502e620dc96a831714b30c841bb42eb85d61dae66286e10d3e4e0c3b585f30bfa17ec5af8e71194d1dae612886d197a143c353874f1c1e2bc2259c50f26510bae370869f05d6318c52c93bf15b10bae370869f05d612cc2f9876b1d36305a3b5c69f0dc217cc7388c1489670bac3b584b30d3e1b8418f8d6910da1bcc4138fcb1dd2227c0ec8b571cda2d6a259c76b05d61a7c436831f176a44f471986f3104e3f2c8d8889f03b22d542598b5a8ed70bac3b58c110c0a1b847768025275d3bb643686f3104e3f2c77493bf15da21b42598ae69dd321b460e8c211cdb21947ba476b85d62ed43b58e330abe25e629c89788ed721b4353874f267a46c2175c76b0d3e1b8417585f31cda2d642ff8ca31d370c7c3e74e6d8be6307c37080251cda4ebc090937f195939b62f38b47994617dc66142eb983e0ae44369383196e143c7ba91cd06420c8c0908695205e2f1426382eb27611dae3b586e10d3e29845a38a150c0a39b42fd8a5b1ce300943e74e6da77e27fa5a3d3cb14c129662fe8a59004a2d1a6b4c505238a385a52cc5f30bf61f3c62f476ba70621b43b58cc5197a30942878125057247343c6c5f519991dae9c186e10d3e1dac287850b1c2e32ac3018d690f9d1dae9c1876b14b2301c630812509c21e3252cc6e10d3e39b4302867d004a29643e793af0bf630643948c9e8ed705249c186e118c632dc71b8c1f024a19f43b591649cdb19f44a98a598dc221b437987db104e0c847e586950a4a32e428f8a588fef19f43fb4e6b843a494a165c1250595391e0928f189c8330ec6564e37998a3e1465b4e338a16144464f4c118a1e3042717c16b242538962878bc29c37143c60e4e198a16306a70bc5110a1e32826fcc54701d137de5758ac715de37ce15c91a29be3328c5df9047194937be5308a2727ea299221ecdef087a10d42178f52887b441421e8f5681bf037c6fc842f087a39b26f7cf59221e10dc8834de5868a4ff464746258cfa151c3124de3a1b24ee48fe48aba33a22aa6ecc201077537560ec8aa09b7b45f47844da58d2a17624b0d30d12c134f607d80b2921334f42c44017802e242247bc01711ed365e00b8ef09b1f005c6ea4165802e05924cec017133915ee00b857a9b17005c7174d51802e4f524b0c01712c1352e00b8d4a952f005c54b40c9802e03226a4c01725751fd600b87f4878f005c1e341eb802e07aa694c0172715323e00b93749047005c41144a5802e1292646c017258d322600b8d508f8f005c3e34839802e20e2396c0170e591b6600b86d898f3005c8d940e9802e03a2254c017095100ce00b8032986f005c33a85430d3e14fc6e3873d12c2391c3d988b701a230dc92185030a2e3e8c21284db005e051a61bc1a12811305e2fe9404982b17ec2fa8ca48df3049437c4c138c164642608d3bf15d1303e29f88b69347182c4d14bb58a2625324f4cbc115ce4fd4658498d83ae15b415b90691e2112e625c8bc692f3005c19984b10c061b8429d88390c864494411497393722bb2259c50b106e4b540b987b30d2a147c1909495096525761169263050a14a23bbce4f0eee1c724aac51b096215a24a9c5fd0bea2d724a7c51b1299250e1918f74926f19f48fb49119c8a074c14a893710051f9e0b987e691d3103c4a9488986420c5a441c3b91b161322436c69d0d32308a42ec515248512ce28584b28a83180c8b640df9dde39aa00bcdf3002d01a615b842080cf180c3e7401790da005c7b740378cda50ba00bc541002e0524436830901bd005e00b886d00d22174033803705f619b4800403780d2019c44b82fb024200dc70a88e890bb21b442e486f8bee363a436c98d002d21ae092931890c7144499447838a2a1322034c54100d101ae2fb932880d300dc034806b1be625e21abc69b271107c61cc918880d3027c034406b83e201a606f806b1be2019c43780170a3247cc2d087832482218c1cc886b10d9019e033806902cd037e034806702ce053c42e406b80d61f5c8b940dd9222425a035c88301be03742eb87d706ae250c2e5806b065a3dca035c03700d625cc4f488889287175c80049118b3e427a441c9430b9a25545da895d0ba6220c4a79455057224425edc50b1afd2ede1088ec6976b175c4a14ba78ff2200c96a87450e9e3aaa5cdc66b0cda2afa4dac28528a51d7e3af82d692d319f421c84d892cf0d34a074961a8ae4dd48174953919227342f441819e6606047bc49398bca43a249bc745048924ae935800e8463) (ReplayFast.packedGroup 6 0x405e35886b504b5224e3078892a00306a469f452da31247cc2968ca5074610927abc5111ead12b637884ac9fef04843c14feb8a22142c57a4fe78a1e2fa27f1c51115f13f7e2888bd286c71a5c1b14fcd8a2229ba079c26901e51ffe2a487fe9c5f0c743028e2f06791dd633e80e90eea152426b4fb18d3a1a645694fad8d020f4ca3684c49f43143c2888bd09f2b14442878af69f1f3e3c59785f516613e3e2fc85fd17e93e36a3e907b19213e162fc8d329eff17e457e4f798a2231c218dc1730635329665b8c3a96a732945a985f716b932962fc85ff19493dce30587ce9edf14dca434f6581fa097a7b0c0fd26021e740574f5d9b1e13127acc5110a162f3a7abc50b19a93cd618a8c4c9e671e2c3cb91a69e3f17e49a34f1b8a26512a043c087274d3c46717825a9aa33bbc370867f0a32242c6a84f098d3a1a645a04f07a6ae0be2778c0fb24dd09f66be827c9ddf0d2c31192689d370ea474d4eed8a7e13ea774c60911a921e603b8fa310f10d8e34c8b2284fb080c13e825a83630d8c0d84e9b8aea0ee46a445659b1e225a298c5310ac939b6285851119ad396671b812c85df06a42a5413d85f60d0c09e82ee9c6f1a149b440a18142144467040a18d4a0282717cffd04bd386664688e29c171a146514df78aee0e3a6f8c4b5094e03a26f7c66325f5242e33f834d0a761492459c5f7081e40a2275d1f112160d7a084cc3b11664622003c4e10d1220c43a9882f0e6a209c3a488290a1e47c42ac8f5f06be11ac07b819d04d6486c00393590bfe028c275925b288e0d5c0c7810902ed23be2fd88ee9b4b144c35e48058d3a20126c3d2db160935a64b78485196d330e0b1816700923d9265dc78325ba25ba65bc5152799140e5c680a319dd0a061408502995b034406a854a99474c1c3324c6b8d421992630c081010d0ba617484da986f00941304c158a3a131426183a51b1d2d6e5ad8c1519853046a008160980f04947b848fd84b623f412f4b5b982a17dc6514ae7828604b256bcb890de5297633485070a4246aa4f9d3a3077616824f4c8b7091a389a4bbc69d2161250e0a1936090f314ac43c48b38746363a424c6970d3234ca402c69918991e3608982f48e170f4c9d845c18a222efa277d1e70597472444b417b817221b40bd8cd1198a2f2c61282cb09de32f4287816f19664dcc3b58b5f0bfa20da0b7c33726e214840b9816f109113be3778c250172334428c84ef266a32ca277c50b02e60c5e3c087a70e56225c0908188859705ec6128cc5017233443c68bcb10da0c5c4028cb282f70b2c27785c10e16250c4bb897511660cdc377886d02e605ec18b85fb0bfa32849908b57063a019a4bbc337196e05ec65689758ed630ec3c591c8928721b460f8c1d1c36455459b93731836151477e470b859613bc2e0870b0dde0cdc98a94869043146499a470b8a321bbc60f870b266a3862385d33310da1bcc2fa8c228b8313bc33682cb017221b466385c1197e143c4bb93288b8302e461386ef0a32225c4a19335024232d42858e5903110b2e05c82cb0e1625d44f4882118c6318428785c11e3927a605c82cb0a321bb498a856292eb02e44368cc718d625d465f8f7512ef17d466749758cda21b44aa8ca90bf6218a385c0b9059621b45e68bc5175e1c2c5e18f750bea2f22385c6690dda14644aa8563177e147c2fd85110e15258e2fd8d5c8f1f20a43c749558dda25524a1c16b02e6493c65a49118a3615a2459d12d15cd21962fa89f289df02e45e68bc509de2e72402cbcb100a31a23b5c337226a4b543b6851f0ed64a02405c5211c1520166f385e10a3e1dae0b5896e862f05cc28583168e831bc41bd44efa25a2ad218bc83725aa1e02165c2cb175e0b2ca278c0685972b5c19192e1179902e618b82cb23c202e221fc43f242902e618b82cb186e1d0418b82cb1b0e1b842e580b90a0a14744058def171237c43b5891109de201445988649223307c5ac8cad1167028c0b98e548ed70c5c2e586e1017214743b58bc48e830b2c11c83170cea1a7c302831d055a25840699421067a150e12f917d11f912e66b9822a85970c5c37084b928b20b2c28a85ab0b9622ca165c3172706150c16585cb12a6202c3a08c0718ca2a7c15c856d24711d064a9886d0e822444a34850710091d064368c1d158e2cdc82e8c1a89731b847e693830a860b2c34f83170e82172c18f914309722012488cb571972244465d474190da301c60e8b9d158e2cdc60d85fd03a60a5428386a722a21d0419091290d2a3082432cd5f16b9202e6fb8aa08a870b2c6318c1f16b22bac14a83610f6a479c96d42cb862e150c42e82ca89df2e7461193f5158d0b2e2e593830dc213bca2c88650b96385c4a18e1710162b9c64f8caf14ba075c2fd856d0595202e436872914b6202c4ff494390da30644058ac689df1b842e584ef10cb147405c44ef8b964e0c4f484b9982a250c25c856d0ed60afc27788649287305470b886d180e306c60e8c191846103c7ba922b12ed21964368ad912862ba225cc4b918c920165738d5f19611dae5ce8bbf178e2ad42fd85508a870094661869f0dc20c5c30285cb183e19d48a18975275e328c65691fb02e6103c7f184f706610c5e18b876a866b0ac48e04317862e0cd44a982eb062e0cd434f86e1063a019c60a433585d6150c19a9383062e))) (q (ReplayFast.packedGroup 6 0x7c21f8c1210bcd0d7634e8dde83e30d74012866d07e21a2c413860922b607348f391c7024207c43438ef90522098c19c92ce86bb02841f8846506ba0284336868b104e479c675910f15f90d76336868b104e1e84012915b039a20c43a985f306ba17ec62644658cda1a2c41391e7238e0484336868b104e479c3fd88291876131c23283991bbe193492243f189de028464586870b8231d433681f10d160adc98c882d02421c844ed84c718ce0e6426e849707e20c1403781688b83028463a8c910bf6144433682b726324ca40908c3b23c9160e04c809504c113ae0e6915a8143028425fc51d225101b603685a088df18146c1406da2f201b2050c4ef014101b601286ed0fd23dbc036800e81431a64050846f0cda1a2c41391e7097e137490584651bbd12fe336868b104e479c2328ad71bbe174c5a9446f8cda1a2c4128797104e479c34c81f1029211946ef85f50bee11bc66f8983056e456c8e3812314da010c6698af70b8a073c670857320d207cc25f837088df1a64237866d0d16209c8f380a108ca377c2fb85f3004a1a1c26e84eb0ba6456c77c830514a22b92275c6990cda1a2c41391e708ca377c2fb85f510621d4c1af8323185911be87180a10d3219b423784eb00d631ba275c69909ba4ca42fb8c710ba6317a237d0e30d3219b423740a18b82028489888310ea620bc39a882723ce1a6433684650f2a471c9058121098a18e435991bb0cfa13aa232c505239502863438465060a07c42e085d30cda009434c8a6d0b8a02843ca8609004a44c441391e722b6471c0e68121262644442ed91150c62098c19c8168814314146bb80a088cb170434c858321c211947428a6a8b83438c2e088930d3211922e0d0e30b82182434c866d0d0e1a24413882d0e4a1e542fb8e11060a2b6c0e68a6d262617148888c730bb6177c7f44a6d987646241d48d688b8319b42e04a6b8bea17dc61649b58cba498c4da8528946b17dc59c4a338d7613224c0c6d5130128c62858cfa945f1a2c2f2d3f7104d07767708ee70bca3b2a00ac01503b928a6023810f04c521ae2888dde907b1a646ad45c18d12209c87186990de64fdc7ec446f8bea4ca2183d2eb12dd07c6237830703e228cc27184e117922fb48f985190b4240a45eb924107322fec7d38bf4859714d483a41f18cda0c1c435868b104e479c23782cb0cda1a2c41387fb10522a0c26e8a6523e607c42e98a8a83e329c42fd8a7120da0d5c32681f114f10c1e18385c10d3211bc41e93bb145217dc28893291e3a19ac51a8a31270640fc51383af206520f618385c108de28bc41e866b0cd228c451a9383207e28b4513850f206628ae1cc90ae907b17d434c8d6726520e642858a2a8b8311bc27084e3060e20f49dd8a6b0a324e0c9208bcd0b8242d45df4a6ba7761a645e18fa117a20ebc2fb9033265219ac5f5483d88de13842718307107a16849c1839914d62f149d28bcc94d716841cc938323e640a45ff868b1ace209c9fb8bd2907b1a645f48bc3107a17d428290af26520e64335903317d5293678e90af17f1285e61d918910c704841cc8e8a907b2fa45e185f51f5a130c94a8bea8a9f147c2af4307860e19b434c883d168e218c34588272776284c6ef850514d649042618e3b28e6435c2a793f714d9284e2fc85f7142d218e5a3883d060e19b434c8a130bf24eec4318a4c968f20f4183866d0d16209c8f38b472392179a5a3c66d0d322e246ef868b104e3f346b38399231229ae9fb850b14d520f6183866d0d3211bc27184e1107a2d1c28c85a1277649045a994731c664ca25a3c66d0d16209c34c93bb24162d1c9fb8ca0968f2d1c920483d8cda1a2c41391e705963f44237430789de21ac237866d0d16209c34383070d3220f489486b70d76141428e8ddf0bee456c77c8a0114a30734882483da3ce29448e393f709ba048441e942b149913be336868b09de209a435c66d10d53f4627086992252141428e8fd11bbd21ae15b886aa25319b429e512595fa0d5c584511ba3ce443e0eb9034a20f0494166821102ad2b6e9fb8ada88df1a1c2375105a04e0a44105825b038240c2874c5f7154503ce10780f2855f181406982af28a6096a82cc83904b5160e3368689104e1fec46485f523ce1a642c14df98a1e0a6a5b5c5a1073223247ef905923e651ca5a4cb8125722daa449c5f90bee2d22050c6990cda385c86b8893014115262a48df88def1bdc0ee509f8bf217dc5944df78a1a377a515d1891455356e2fc93e48b07377c282858291574cbc5a045839c220e642c188aa818b0bec06245318a2614c24bcc5751bed0cd6301833485d31974174452f8a5e25e2479c6ed11e5268632289a08013030400441098daa04222a0c4b10a81331e33e8d5a921702e466346e38dc6242a48cc08f123126a634c89a89c5719dc715500b8a22402a84cc31d2491268635189a0913f0a44a284009817e00222c2c509247515c634e889e87370e6c2b88584a0f718143f45073803e02ac02b8f82a0db14445384d69996e109407288471ad132ee0728cba9b331a846cc8d8aa0d7142c62050638a164fba82ec00f233e4f6426d505b98b60a6a82cc50b17bd411e6ef8be8a087143c596503f89ba138c9de4ce38a1e1444671503998b62ed4a06503387a61a04a3684c6a05f0ebc2d050298a323eb2812c51119dd) (q (ReplayFast.packedGroup 6 0x4ca44138fd5216217ec55148ab91564cbc51a44fd8a2613f27eacaa90bfe2be27e8c51129613dee2078f7a97031f643b94b7d970217d45be4fcd8c5e0f7a7d6c5171f013e9e619840f187d3d9e3188f66894b12944884f9994f6103c5394f9195fe028c5574f83940e3ac45874f818d3e49927b3c62f020a208a7a7cced1a12103c6984f2598ee32642078c82945b07cc5164773a2fa1dca78dc2bf247936ee10e8dbb10ae26a2770c69f1ae6257276ec6e5068e4e1276cc5110a16336a76bc1d31f3112a60908e1e854b0a9425485689a7b34f40fb86429da703940bc4a318a1e28c2765d44716793b1e2878d269d8b143c5c14ec38a1e3472760c0cd01053a3e2888cf0908f4f34212921501ca211c27e4227844e0a0c78d4e8b814630ca744ce8f1a693a164f6893d11b226647a789ac9c6751142b44e238d3a1a6462c4e1982da1f642bf47c3a44606840d18524822700cc08984d688b33e0c02787c3015a116406a8f5a9c1302b407d8d5a9ab350646ac4e018c8e3e62098c13102ed190632085dc9b4b17ec3534d858bf617f45b24d83a24e32926add2b311e5356667785ff1719355e34b869b1a2d35268108cd49a8f31a466892bf179533f62878a8499c73334653840f196532ee830907107d63a9a2a9c16709a2101a113d1790aa632ec1134c5d81ce3e02480d2b718b9230e9f5825a844b089448088c299a7236410e893c994317f4a0d4c8b8d423692639c50b0a1e334a478c8f11d3931be18784d892cb026c04a843d12c90b462d0838b13e507760ee82d098db165c2ec4bb19762135a62fc0d106b127ee1f090aa8af71a042bd85c2920f27ec4834c53a58a135249cc93918a60fb41f790f098a73b5c1f48ed2927324e476c49d3a33e0f0401789d297f73d9c017842897e7068c26a4bd58a6e14cc63c4abf957e38324f1c9e316412ee61c5918c941f183c5074bb78d9a4ed25d8c0e50ff92dae26186b70b352d3e5a78a0d09ba28125a7c4e309be2c4a5a4cfd51aae3a22346c8a3244e1a32206d22f08192d1e8bc800f24b2483c7fe4adba5da104256bc6010af2166a55fcf25041a3612541c70f02f529e61ef80b888c3147423048ed8a3223522cac59511d927ee4fd8ec507da434a4fdc3ef07d23b023d4ca0d13fa27ec3d48a0e94e329c47008ebb041e424a538d0c3176e41fa536cebb21660f948564a6b9ab208341f590a6927343cc87c49079d8e43541f590da91e323c482840c9868e03220eec907041e0772483d0dd127243b21eeceb51d720f74759470f8e1e241c7118ee294a3181c3e74a4d820202224f1caff081e2c2a476c8ed221126be10e89a8920f38241ee8edc920b039c96848f187d6412a476cee507c24432449d2f905e91d960b9932084331d9410c48798fea3862381c7030d1514be258852f1d85218ea388878906b14442858c288eaf14442858c6c8e33144461645e98ff648a446492210bd117062858cfc833b351c2bd8d48814319fc9384035814200d45dc819d2706300c8fc88310ea64bbc5d4426d97aa4c620cec26d085a028401a8bed177214740ce84dd23e62f220cec50f120a241c34789e3105e20c439a87530ab247c41b0846b01ee067413593590e322b842e0426d806a02845f68bd70eae09b42e98bc884db137413692b88eaf00d40508bd717da2fd42fd850f1e3a300c71d91e3292d0f261cc900a80db174c023403581420f2401a85190d324eec44b85a124820484a398f591e3217cc036909e87930f24282803501421d5c4a68bf923f2209c3fd8b6a8eaf00d444b88630b410f26050803512aa07c434c803b9bea3c6201ac3c9007600d405083b30a1e4624390c50b17b919364c28e1f10a204a409587f48bbf49b45d043c9807602842878fe70a16285c5ee403b806a4eec01a80a100760f245f490af0bb70e643ce43c989ba0f242fa91f317890f262ed82eba3e602e201dc0350d321a3c41391e7053617d42f381211f2100d60508fa101420bac34c8035213e4ca414d86491e32048461d89db098e0e6401d8bbf09ba2f4201dc69900762cb45ee840f201500d605082eb006a0f242ef8bd109ba276c5df45df98761a642fb86f526523c64398864913b6131c1cc803b17ba103c841901c80771a642fb86f50e62137401d8bc087931a640908f190bee2f4426e85d3177d0cfe09089da806b08bc050869905361a3c2fb8827105e20c45d88bd111e223b43a487350ea647c41af83610ab2147c2358ab7033a09ac14c83c90eae4dec38b85c1024e00d49ee816b12de2f3c0b98c53067d170634788270e9245a441a818e85d702847d080a10d3207c414d85c105d6176e34c8a4d08cb377478c42eb8d321b6c414868b0cd61a1c23282ea8b831a640f886dd0e3e1374823929f17a1119634c85cd17e651a455f41f18bea17dc5e940a1856e19b498c8121112e028433682b72632048423281f11c3e338a0f8c0a103e21194336868b10520adc98c8121104e1d648f390350b8220bc39a85db0bbe08f477c45df9702387c4ed8b5309ba2d222edc66d01421a2c41391e703e20adc98c81211bbe176c8ca869b16120adc33691672631176e61d924a8b832d3c645850f1c3e31d484083570146320428a8783135e0e649738c6688cb0adc33693190242179c0f88b8908c912fe345882710521fec32641f1897e) (ReplayFast.packedGroup 6 0xdb41c28861088e0b5435986bb077e0dea223c5750d062daa1dfc6850b8a1bbc22382d5194a1aec1bb834305c248d21c2c36d002a225c9d185a105ae04b4013868286db005475f836d06eb4ec423c8fa319490dc61df920a86db0bec2d4436b801e0d9c05e41078b8a041c1568107002a0e143a0810705620224300836d06e2141405e836b06e90dc61b8905a86eb1d0408380150dde0db42ac837486e346ec334837086db1bbc300836706da4ebc7309197001e1af428287590cd2287a3acc79506e33e241b84741802a041c17d86010e82166c56b8dee8e830bec158940101ea13040b443858c62389a1b8c3710709041e2e281068d074dbc1dc83a90d0615d46468c6b22f236cc74d45e5a14e1e0a2d4d38d0282330a2d1c2c129150b8e304831d04c6426400e8ad7015e4c049814107802a0b8c377810706f6156635d82d4820f0b8c00a8107002a3afc24984cd81ea145423c44938a3203d2083c345020e03d223cc685028248d2171c01505f60b8c23c834525210b8e00a82fb05c611e635d801505ab13149e082d485c71bbc1bb801508f20d0c17082e30dde18049d7923488f3005417d82d6888f18047d99324870b22ac9be8a1286e322ac2fc85ff25b62bf216bc89727460b567148e58854305044bc427985f61d0210bcbf323f907560928a3a839f0d1493d41afa29e08a2093c545240901ce5df85f7179101a629a807d261a50dc6f240158ba60052021c0ff04c500560398035063a0a8434380150b8a445c19e86ef055a011c0e08dd10612010c1bb832100d2049c26e8bbf178e2f242f28fca824f2f442d48a2f17d901a633682b70d1620943cb82d5025e01a40b04043802a00d40399117067a0ab402381c114e1005609385c517361a2c413804309ba0054249404395ca4fdc577401580e600d49b982a11f2a0054021914115e9010e00a81270542073c84f40158b8a2e6c34588250f2e0adc7e7882723ce01cc01a9117045e16048e390350242010c0ea8afb024600548639301098d0056448868b105a1c943068afd0ae6376c2d285a3070a06bc00a41d5824e17dc57781cf8b8a2e6c345882f0e6a4ae2093c2a115762bdc336868b104e4fdc5884073824e0a8403985c5039e13745a98b26839f171409380730542482c5934127854201cc2e28b9b1f2a1a2c413812709ba21b426641278f52220c37940738ab201cc594868f104e4fdc59840738cda1a244138559006a01cc30086ef16ca2eb42868f091bbd01ce2ac8447024e0a849058b530b8a19b4344882723ce40d40e781d50d4a0adc4128797105e1cd4416876705221d644608b6903e6085c46e8123240a0b5c039837104f2066423c8d4e8eb300d437789368ab3111c3ac82a10d1e156441385ff23ce2cb23acc66d1bae4652223c5c517361a24413844715464fdc55644478b8a2e6c3448827088e124e55b93f71581111e15085c517361a24413883523ce471c09087591f2a124c84f869b0d3a1a64507839911062b2424b844691071a7456641278542220c2e2812714662c9e5938b8f0c8a19ac3368fa11db52e3e345882723ce46548d28fa10c9e4ca2519c0350c021bbc0938a330d1e209c5b28b8f175b143c6bf8df923421a6c9d78b62971f049c5198b650a1a049c5198f0905352d962e282a116ca16a42888eca9467049c44182a10ab116a6335866d17d5156634791e91465049e0938b530542137490543bf89ba2d4a093c88316a600d4347882723ce2eb441787350d4a1bbc2e286010542482c49b88c116d22ca433582b71c2a40d401b8123024e073c1b8860d1c5a12442ac437183e620943cb882d0e4a16a41df8370926f1a3c41787350b8a17dc24b913f0a3e2e3c598868f104a1e5c3368e15024230ec5bb81f314ba481449b91ba975b17fc8ca8b2da5b62e7a593cb2d09ba21b470b8ddf164d2cb65968b650a2219b470a8ddf02421a6c61d8b70946707448ca8fa1102d220e15085c517363e5444193290d36193c34c9319024230ec5844a0f8f062c22441c5c517361a2c41382a1106b1ea441a90e9155920d635194751efd1ea697e8aa6899b2ba4550947515c9124e14d8ddf1576137455a42a18ba6146401a86f109260c743048e05207e197c98988832852003c4618a29241e0704142856701020a82249c493006a1464378829e8927171401a87a9271a4f5c23f9325194a40e42488039112e048409581290fea2dac1cc938317fe283c26688ab106a3c745d68b45186a111c2499194941f28cc98d8b01161a283c5584a3391563d62507c1730e1922a60e888a88f5316843438309006a1bc451983b92706283c3d48dd1040a00b4096889684234274772821121d5283e44b8f6f0ffa053a3d4c7a91412283c50550ab8c12098a7acc68b104e479c7ac932894674dbc4678a3306f5429e7148d689db7377c5f584dd178d38d687d90ff07ca3b6a13bc2771c69427e4368e170535420e0e8915a9eb3471c7ac50818a0a25324c8c6451321406e288901aa0eb1a1433284d905c2003a836c8c324de034c116506995722c245868aa526162b2a830c6ed1915287e8dd829a9427284c50f50479afa374281fc6f1191540a62fd85fd165140762fd85fd15453ac62908eb09fd347e441286690d2e1c645c493288e333d5c38c876b1fbd3f6661685ff167d28d6334869723f2)))) (q (q (ReplayFast.packedGroup 6 0x3e544b2468392d6258c0d285f30bea1a0c5c4899319ee1b8433f802512ce4c3417846838bea25ac01d91f910621d4c34147578eae25ac4b18a0f270614644da850b10c63372507c5f51326354467b49b5865643942d1475792d600ec8fc88310ea626d478e91f910621d4c285875725de0e3461449b58bea1a0a3abc757181226be8b3931a934302e465441d383a6091a124c0a3049125ae28885fb12cb0cac6ee85a292c700ec01a44bf905e1374796432b897e191c322832a926f0e7495048c1824205cc0c648b38922368a441c48905dd211609285a28f9321142d047958672159c20345e59eae168e78c86450c9e4c62297c51b0a5d071e0e389b4860f14541834531805e38da272c57d0b45132e3788530866b1bbc19a429f8d42467c007869f09120bbc35486ad053d10fe984940886c71a64459435d890a10fa11fc6a5047d07561568e2e839319f47a64069868a279a01dc03b00d20cf40ea862324c6514c0e48f7c83ab445c4a490c701fa2582034c03b034a07541ae806929262e242658f951f624f2c8628aaa86bb01a40ea81a506c61d647ca835c86c70d8c9df435da7962a741ae8a9a88cb0adc15c8ab286c71e54272902883ab00ec0d2806903aa22dc28f834529260d8c7c1943301890d8e8708b89100a4ca4353864b0cd61d3c8d28b8683ab069403490e103aa1d64567835d157907560d290e103aa19b45e98b2f273e2e942ff857083ab06945c490e126522e3c0ea406980d200ea0eac69d167d00ee01d81d5034a179486b8b1b16020d8c591944d08ca42ba2f2c1a50a064efca2694a48a07435c67788491a3e51346fc8ddf265213742708bf90cd6242c2818a8e8a5b359c413882504db0e644b5403b9182075462d826d160217ec01d426d910609b201dc5110075140e3858d2e83ab24dc8fc88270f4209b40d2833d0436140c2f2937312c617ec296912d03aa3c3a2f2d37323f2209c3d091e70bca45943e48125269917965208c431d6230e2281c9370a0617944b1cf1d277e3e522f2c50304da0cf410d91f9104e1e842fa85fb26e614b48968c308a5b2b247b58af48a0709b488b8339067a086c156893723f2209c3d081a521c23c749aa93730a0630b47b58cd48a0717dc2818b1705f63742113c5190a5a429c11385e4926f09b418e8605222e0ce449b87e926e6220c9c88ac902e62bd249bc8c104da47e441488270bf64dcc44193f72249230613691170672181418e81a50fd24dcc4419391159e05cc5824891a18e18344324883863a1814156833d222e1fa49aa833915b6106a435c0d318be0dda430c40f0861140e2fb8f3517e909b60d2826d0a0635649e593bf1561205e4d08e012651140e13681a522de258c55184cb97124efa136c1a509962e341368b1b03a2356481288610a06347c40b84dd09c2242c3858a8e8a07069413684cb204a140c5c68b1b03a235643d48d651e7a0bec7238a8e90c306942659025171a2c6c6ac8d2f0cd61a2c99488270c9e479c8d247a983ee4e32265c1a5099647e441391e70cd21a5c3d493291fc63d5c0e891628f531d6496d8fd88e330f3c64644cb96ce2e246ae426d84da069426587a90eb2220c8b78697154e2a8c6fb8a9a8997132c430888289973fa4448426d8f52069444187590cd247e42658827104a0e643fd8a35112e1c64090826c8f531ea446081a52796075c4d08d59166a21ac5b748c18f520694448cbf921062e32265c5190cd21a5c8c484cb02423d62441cab127962c6a430cb0f15f2143451a48358802057c26547a98f5247e441391e70f2a4efa3d4c1a51fd11e568879028851b0a341ac4759a03a3f523a0d3fb1b55158e37885628b6f507465094168877144c72443718e1e2592174c6a10daa3a6c8c442e785ce4462137c5b705d106962e28014820f050c179401586e209bc00a81a50d3e4e0c08386870ba60e1443082d506da1414263830d0242370478c437184de06942f980152706174c4b3930d070a0dc44308025087620e456b84c704c616a6027906c88770ee477780250b52230ca298f7c834b1a1c0838741087633cc13785d3002a0e1416a88610d5a141428a836d232e2b5c994830d034a0dc221dc687020e1d0413785d30c0200541c282d510c21ab435d85050a2a0db48cb859b098e0c342bb81211c6e1fd40278f1906e2098c31f843a8e83174c16b80148d0731d49778c3084df174c08380150d0e0e1413745a9804a197c2e986010772230c04c836c85af146407a82d68ab318f49d742e785ce136a178cee120b106960128609208a0ce405e81a52852156447141a5804a09f4342844705e20694366933704b51566157856689273cbc78344478cbe52ba171c60f0ae626ba083c5d3002a05141a289e70b8a0b8c00a81450d3e041c1b8844710c238ec16a836d281a14142494447802a17141c242e3802a46f40a2c2e3055a05121bac4dd088d0db61d48e37077d051600a86850b8a0db4072814512f2136430c8b6a86db0054083837506da171416a85050d5a0e3462d868510c20dc491a8143077e124e26381211e31111e2718a86877f0ee41d48878871b329461d9189071a35a21c2c83b2762050497a897907522daa1bac36d002a171417d80f506ea1aec12ec34304b90db600a836d0a32171416a436d8b8a124a171c36d0b8a0b8a1b6c107002a) (q (ReplayFast.packedGroup 6 0xf961f283e720e132868328ea107de419a648d14b18e531d69398a9898e72c640e88b8a98d73e145c64c5f8076278a60bc6a721524ca2425c1cd11f51db633882d310961db23afc2b703e61d7c8ca49578bf2255a122cc172861033e19b80ce82e30a540e8824502e24b6a536ca6d186b4f241f783e31d69309e7568c19a11a0f9c849484f80323b022b2c81b0ba2174c2e284090aca06946688ca7199214446128ccd0bee36dc81145658b2e07342e9886d103617442e2809b0812309c6108c19184a14443358fcb2652209c2ff91e7166e0b340ef812104ca1e0c2b2884e984f073440d85d30b8a309c2e985d1194e14440e685710bee3332613c8fb19964cfc9368c26909f479c3f282c724da195460e8c1b109e309a618c55d26a1305e4f38304981307840ef8032980f28344f889fc980706f4a3c4bf395b2379c5794bf1a1363b8c865910b222608349724bed8ba618045f6859b0802043c3214bed8942128c321481b903614fc91347dd999233443078ccc885f17142e98c9a870310bc24f83810fb907d6134820b03e92d3654f940703a22d32201c40326dd18b602c8053269118ae316862a97b7075c6ea461f8c3e170a5ebc0950136117a5e4cd0f17ca07cc58543638a120d8a484c9091c1d2efe1a8800e8bd312c4376851b0c0617a43214bad944208745234ba987a61a04a36434f81a603441a74b9b8bce159a5c7d17b206d2e1e6778bd3065a31c25bec6050d86010c04447ed81a61fb2145d4990516184a5b7cf551cd20f847a94633980e299a1e3c633078d1e36714812d191a1e325b4c2c32371005670f801496cb4f4c5104b458d66364259accd313d906060c08fe496634be49618612873f10bc1cf4b2d8c1235f41018d7901a63c42558cab10b352ca632f8577020f1a14646810700652c9e304857903be166a591ce29098d21f653f887c960345f44e849a38d42145c4d14a358d0a28d22b2c5190aca0ea42614afd98f2031257dc2c31e152be628891f319d90b8e2fc82e295b71a848c482e906d92b4e32681a4958329fc07a4ab78d42433c8cd4ab38d2e1a6c6854ab180b61fd2556c4b1065d2aae1bd825e8f931f249c64aa3a36e063a547c50f162504e62fe902c812f24b406d80d70136025ca2c87d70d521acc09c883a950f1a5c34e8b44839f0c740e74a6f83ae29ba53fcef511ed29be0ec8aac93f307640eb89f8946b0b0c9b246b99c5249f2358cdab08510dee35886b906f528ce34e8699148928be2f383bb098d287e2b687ee9427428485283e507b9283e359943493a335cc46149b5873a23a24d0c51118e5264e2858a028b7f389c1a291f5255a16fc9d849898132025412f496b8202118a4b1d1f30a3a03d21a6c34d1be123d607180e50c51224604c88f490cb0c2438748458eca365a3eac6590d791d960188ed48d07079401d453d8bfa3b5a265c4cb006914b60128f728997132c341853d0bea14743b2852d0c1646443ea866d17e2143c4da47d58eca1a0c296860b0a3a4644265853d0bea359c1cc86830a3a26d48c490628a5b1d94341851d0a7a17d49e5852d0cda410c4da452d8a7a1d949e585f50d3214b42598b3c8e3b305c38e47658d06147429e84cb0eca182c18e9191207e1a0c28e85f5136a41ac296850b0fa914b62b785f50a5a1a2a3b2d3830ec917a630685e8905b0c7430582ad095e224229ec4cb0d0620b4305851d2322300c8ba853c905b4f2c598919922b51d96265876520de456a3b2d3cb1669132e8fc88270ff61d942ab81cd09960c74341860b105a0ab488b8865015618347b090c68ecb1a0c26591f9104e1e848f3876522b6443c0e6833d04360c5456947658dde0c749b98f7317521d945f1478187561682265c4cb108a16043c0916f10123c742fa8f8f16fa2ddc19b8efc908b132c8fc8827104a1a5c3c0916f108a1bcc3b59042908b16043b58f8e8f0347e4413869722de2d0459e85618bea4f92265c6830996183420f91f9104e1e842c08561108a2f6c0b987811f1d211635f912d20d115868fc88270f4219a435f86970ac2142c8588f1d102f17d45a04561967630f484a906889971a0c2a78560883f12c426583330a36180c19a8e2d0fc2107c63c47218a1e1c82404c50b0a1e2dc23abc6970d362c32341c50305e207346fd85f522b62f5a2f2c5fb05e2073440b450385e20734964447386420282178c2db034a1a0c675869908e633bc4b1850319be43844c485e50cfe17cc5c4802505e1179699485a31bf219ac09284dd19d229bc38589a08a070b6c0d2868308e64e0c67744738076069434182db18e206948fc948518590b6e34181a51012179487085a302420b6c61d924485b7211440485e5034a1a0c8708f1d0a061d5c01d80350b46049416d835f0642048434293290536192426e8e3b098e131448586b30a4a147c2398a8b229a29da16dcd1b14fe1a6441d94672652147c16d8cfa8bcb00ec01a8683034a225c43181210bc92026422803b006a1a1434181a50be617dc4e88b89004a25ac404850305e34c34370896705e120264048c4c92d74e0c44b8d33024225aa4c8c0250fd125ae98d8c4c908b00ec0d286831ef200d464885f7108a20ec28f85f70d32357464a946718fa0b6c9944845908a294a4b2c025063d16a62d493488eaf1ed43db89910de51a0e3ab8683277e) (ReplayFast.packedGroup 6 0x107629d8eef0e5902b628d84b108fa02b212ace0322ed02b62af84b10a36180437682550b8a02b483086bd0faa197c330800319be4f6422f40ad8abe171425886ed0a36009422f8601083a10cc24280ad003e10ec9e1441d8dda12c42af86010876107212ac2550b2e150212ac4ff0a36095423a44ff8a36180437686bd000611d227ecc25199a2d7c578857312ad13b62559324897326944c7892f0a1215c225bcfa718b10e4e05d9157072512be67a8cf918ee183c3378de887270e4c2cd44a18aee166a24cc60f0cde17dc1b19201065230fa24ac0d901b618a2247c53701d11236288834089034ba45394477839a0bc21d5c3b30756176223ac4b10c06165c2e2927700a23822233d39f1536076455e4463a0de2c6c0e88b8c88bf180c22f87e1086703ec9a5443185f61f22215c04f1eed109e77789671be10d3677786e10c06190c1a686fc882b07cc8184023a63a491c01143b78b2613221d6c66b0e0616921d3c9251dcd0e860928e76870713ac0d2431787da0fbc845915721210afe28d82f0854f081c33d861684ef00948554261a5e24122128c48d0df5092e273915283f30adc79991c6832f176431f819683db163c95441a19aea21120cbc5971ba1064636f867520aa1f4429440f7a1463912036c1d11b71018e9df8acc80833bbc074403f801e318494180bc80071ab4350842d0c1208bc03693550006077c1258597049e1b34931825108c63684204919f094213b495384272722106c1d0848f08ee01040fc94aa800701b49aa93090c221abc35086610cbe19642168609045e337c1d683a714524e441e6841100c603dc13183a1010200fc2248f3f000611d4247819704ed03de9aa841100c60264350842d217602a4229824d001e10c423a841b08ce03dc134903d091e122c36c842b09020e0c20a8197086501b632f83b70d5e182403682611a860c4c087813280db1abc35686090b2e064403681328323097c31f8462814331540c88c9701422ff419185e1062e0d7a050c2bf0142143c15340a19a6e12bc67885f7057e08bc0f68d390322325c34e89df088606846918f751cca1a9c1908325064e1d3c050851f23aa125c24a84991992486c2e98e0f1a5912be15f81ed1a720d4e370869f0a590c5e3da817323ce1eb468742bf9722064464b8b1f02e234da153c1a11a4507b60c88c9728b61a7415f86a703da0a9c67841ed8a3a07b215fc50503db0644a308c96834306841908191192e3154194807d1a71068662a82bf03da181437681a10c8612dc2588cf113221a8492c92331a6e343c023886083db07b462a82bf8c1a0afc3c5933c857f44d496a835302d605cc687896f1fc2147c3678d3883db07b469c8c55034218143768643096233c474782be83db177429d81ec857f064464b869d28b61a9c153c5f71a6d07b630281a10dda190c0f68d37096233c462a8d0f2112488c7bd41a198aa06440d08c971a720a448e787b503da343c3d087f283db1bb43028025191507169a986bc83430a9c62a8191192e27940f688390dc614ec5fe85dd034213f468781731bea07120f6c6ed01ca14e4320419198aa1bbc0f682bf0c120c740c893af1a1d06460c88bfd03da0afc18b8d39066e18240b9816f0f0e348c0e6902f11da445c0239390862f1bbc0f682bf0c120c740c88bfd13ca1a7c9d78d0f02e625c43d191b511ba471c9368a93024207342e984c7067a19f41dc83a912d235cc79d42bf9a5a07b49b98d0f02e625c40c88bfd0f4646d48878b1e855319c419b880a83db2e4462a81ed1a5a37cc69b41ed855233c40f6809d0c0614741d98463096a06445fe8c55057e0c5c691850f1722279469b882b12c234e20f6c2a919e207b49dd8d2c83db0aa46788c55172206445fe81ed1a1e05cc69b821d1e36207472741ed972217f428e81ed1a6d0d9e287812515462372154c2a90d3a3152154cb910bfe0c5c691850f22fe2e440c882a917f90c5e1a18d0f18aa14640b9850b03222ff46d383171a710d0e289852b0ac50d062ff86da8553465458f41ed9722087415b856f253244ac3d1880f0e3a3c6a0c8cc55032233c40f68b910bfe3a3c34e917f03da2e4462a82b919d107b60f682fb1b2507b662a82b903223a3c6788a93024a45943c5879325aa1cac0f6817326e6343a0f6c88919d506de285857083232c7c62a8d3703da2e4410e85f9032206dc0e892db1d521e440b581730e4e343c2f684090b7107b60c889e6836f34dc30681b7172250c486384b1095e348c67b8cc8836f31542fc821d036e074458f41b78ae23aa49368185036d06461a08343068a07b469b8c5513ca180c6f884b91722087415483351c5a0d9c1b28dff0322145c68792230d210aa662a8d371722087469c89e525664bdc36c84870fc20aa428b851b1a1e488c6918521201912e61a189e5068237c41908c551a8a0cf486380e9039a1b642438787055305ac0b984ff1a1d07b669b8c5513ca086c154832106860d040f6863b1be21e8c3d290c7236a1c9c306916524a6048470f8d2c85531a1430186ef19e60aa41438e2d096212bc6918cc919ee0dcca1886af097133de62a82fb163e15545494cf393ce08a2675c18d0146279c5c84ce9a34a2c7a66fc59b0d561992669c5d10171037e10780de99872bfc0e88b6c994300749cd43e599420f9475283e31d4d))) (q (ReplayFast.packedGroup 6 0x144c5e28337039a0ab488b833d15d6011c10d81c10c7637443d18301236a23745304513839a0bf457585cb03a22d641569117067a011c82344eb9216331447d931b039a04842f382f088e340545ac4245a5462fba06fc0df0ba217145f78b13014219cc15b81f313ce0c8416987990f4209142cb833d043618ec0314245855a171406f85d117de028458981f313ce091434f930f25bd09162e285d101422fbc3398b1303e60adc19082d30f3248a48f386ef063a471c81a8ff7039a3404528833d2852339410d856b09da349a06fc5c50a261bbc15689490c12174c06f90c7048a150401d84bd08e2077c2cb85911f660e5c00b42458a261a1c25a8245007607348ad853281bf13ac289868701be0914190920f0a66183433586ef063a4dcc5698a51039a40d43848791240a1c9c0f98b0315ee14e4588453386424dcc569806317ba07349e340df8c5e174c29982ad0a8200ec7fe81cd0b2e031c8ad8abb17862f447e689071272326c06f45418dde14ee18e800314a113ae5f5851309d62b4a289c687055a0c7418494310b8a174ca4c85130a6a14ec5f58cb9150219b42a0453b8a7628b4502453b8cd6174c29d8abb15d21506271942e8a7707cc5e184e3219914e62b9886e8a6b51245be45339c7e127419e4513a862526481841cf85fa073a27fc1731fae2ef2276c5f712b512ae35a8057009e4d3a24cce6b10ae4c8a21dcdbf01124dbc4b5406380c6175c62484990956310c21d80631f96173462244ab8ba6018a24cc0630932174c621449980c6175c624812100c650ac2818c2a837b11dc6fd412780a64112031c063183a049c0de8c49159a1264622866b0d1220bc38384ab039a069400a864d0242451c51f44ab837a31240938499188a19ac344882723ce0b340908063037a31240938499188a19ac3448827188e387c9fb8c2a893317140314127824e31240dec5d100c5049e0318c1d124e138c51f93bb185606947e88127098a4f0426181290fea0ea46048d8f167a06f42ff8f7d1e3a312a093c49900c64eec0d289270d5a049c7cb81bd058a00bc2cb8016824f12643438c45024e2b3224cc063277606940e689270d0a05049d8897908fa1ab4471917d255e0ad41df82c7002e1d3c1ea88311f96311223ec5970985018e4938c4300c611f462484cb093228fc60a851d003a00b416080f502824ec441d899d1b3207f444193d08877209c21d84168933307423e8c4909c61264606868f104e20c43a9882f0e0e479c1b091071599126623e8c49183a138c62184cb159a075c24c8b3d00d2312c3348dcf188d12668b793e31896209ca4986890cd6311223ec5cb1886018c56691ef188908660eb829527c60862031c063183a310c5668c2b0bf60e7462581d70b1a1c7c34b8fd10db9018e60e8c431856018c5d18acd08eb0e742fd81d7111e443a031c06318921b7c60e8c4318560e742fd8acd03ae1634401874f059a0494a2c8a3e80c730ac62185fb00c5049e09380351891049e6248ba3024e420c59e412798922e8c0f9866d0e12049a21dc1d715991076186889285b734240eb8b0a851f4524a1d41f790a206920e2c42d05b502ce28e8902815b02b430080b320c21bb421d8077004a13b2059c6ed0166521a0a2cf99152902ce20e814503ee2f542e280b30c021bb435d855b06ee094432140b38dda02cc3178568816702b428f828f0ba205140e2853503ee2f5430080f1244e17140508d5b016612642b9847508fa08745b687e716f1126667a8d1318b22e5405181731e4511d68d485730bd6203c8da847508fb3e9c5a18e8b1ec511d65709164850f4bc46c041f78dda4d040a281c5015a489c30086ed0c5e14cc25d855b0c7e07dc18f855c83ab3cbc7ee41c58a6a14cc29b8601107207142e28d5a838b14cc29b8839004a02b430086ed01d23c440e282870ab6190a0a2c0ad244e180404c8019012a03342e98085028a009461b803f0fd1051605692270ba214d42e981451ba600648cb80290b8a078c0d289e513ee26644f6849912bd0516066809903aa025400c802903c605144d6899913da22b445488d885af17dc2b8428f851e036c06b80cd003200a430680ad0c021bb42e8853505ae190c2e2855b08be07140f181a485af17142e885d30a6a006401480ad08be06949a182d70069117e4f289f70c1e27b2147c6ed268218fc30680ad244e1804376864311e612ac2ad81f7051e107605681a50b2e16820fbc6010c86197c495800f17da06a463081c503ed0a3e306860111e61bb42e886430956117c2e2855b015a3ba476c91a908ea07340cf847d0a7610746f2828f0e5911f62b8890088eb1804376860d0c86171422f855b1dd223cc05685d1016603c4050894d120211d43078cf51a262c845ca8173014607447894475964a345c5cc92d702e63b3a22fc6ed0c1a1804321855b129a183430086ed0ba2171422f803501420c14321855b095623cc2e980ad0fba14dc39681c5091e11f4059860d2062167c8738f5508ea3e44063820b01b9123e1c99203017511d62ca8f55032e3e4222fc60d0c021bb4321855b095623cc056845f0a6e071601281c519123c4222fc60d0c021bb42e986430ab612ac47980ad244e117c23e8475163a0a845f6447d851225940e2447581660c7c35e8c610389117e306860111e61bb432184ab091d) (q (ReplayFast.packedGroup 6 0x3e607c84068d6b18fc7b245ad8d3e19fc64686648603362418086d923c2179c33b8e29194251b48f9879d076a4eec20183c50d6a1f2c2d6836f09ad1b662e585d11b120c048f086770bae1ad426383c101de0a0c0b686d88d6b1beca36431b84360c6a1e0c3c10d6a13621b7cca107ae04b408b92a906de0a7c5db92fe8d6b046c35a47038ce61d7a36cc6d920ed1ad6017801b0d6a131a077c4c709b203bc26b46fb9c520f6497a8bb08df351bc1ec46d98036007c96981468d9f328402b81128d6b328c2c78a2e86e70dcc20a45a38b460a0a348c42528950dcea4c8e4306e5195e8b280628ca71ae422c4641904603a4294827f0c8518ee4e28ee28c533744387809c826f331c09b43e587ca186465d41918c62184c13f81908bdb0adc930832d1bd6082c3b644038806233c26345eba4da018a2f4cb2f09962cca284c5f70d32142440c91448b4700b40138c148b0f025460a83388ac70adc3e691c688430eb4030858700c6108452486970ba229042b180b31475161e2c683ac8a07146c481442188424e0c0314421875a291428780611f3a174452043ad884229040ef8a49148e29141d680ad00c5108652384cb0a06108452381df149219a434b85a30966218c03145038a0628ea0efca4703be29042c385e88b4728f428583f10b4501069868967008117a66fd84218bea29120efca4703be4eec0d281cd03c320a48da8fd3058d077e52381df03c2288c15b866d0707108470f41e183be288c1c18a4683bf291c0ef8a3d176a018c0f08a3b0a1a17a450885ff22ce168a2f4c609004a1b849d741e190b217a40f08a108bd3077c51e8a4514662ed403185f92921077e42c869b015a018c28381df03c2284436d85f9148907864b3930d1dde03a401288390152174c1a685351ecd077e52388590b8a290c335868b104e479c05680630a0e1a6c34f8a3b034a07341a08a1100d2077c0f0830d16520b1c15a88e28a8315b488781d71b590eb62f585f7075a0bc44258a3a875b17ac2fa9333107a1e848f385ed23f220c43a983ad148249b497781cd14a60cf49b9821b1ed629da1d6c5eb0bea4ccc8f3883d0bda19a403085410bd2387c2e28a371486048477c85730c1e0eb410582cc8bdb286c508926d06ae4c6a2f5c699217d17a68b58e1e8bcb522400a45b9a3e60e3207bc0f723fd169636682f88b1b1464481452d94ca28e429680cf1abe0182296c5d10a59161e0eb80608ad34eec0d2452d94ce21b4030856914d21a7c05c86e10b8a02b45318a5f0cd612cc2fc85f7142a14b452d4569a3f219a4413856914961bbc2c38a5f015a033c2fa856f03ae394a2c3d3f714b621b4259883d0bea285429d80ce8ad347e4a428a388ac717ec28694688abb1fec0eb86528657053c6e8806083db015c714812d03da4482030c06105470a8c5038a0d1416285c4c98061141a0a8c503832b0bca2802289c4c50d661b02195c9fd00c228341518a070d3a0ae4289832b239a156e1cc81211149144e1518513140d14e62fe94648a6707642fe85708a2717d450542a3815a174450282a3169e4eec04e8a0113b614340908a0d141617dc2d142a3941a1a3c41391e7054628344fe8c071bda0d5e0e681211c3e0692151c66b141215d415181f680c301840598a0080c3174450385cb1412175c04e86e7085a17ec0308e2b0eba14541ab8a0285470a8c4fe409785fe025a223c65b088d0d9e2848366890717fc80d444181fa3c021b7c39109064f143d842a586de0a920f7c1ef14d50db61d7836c86631a845a342e78d0a0b9a078c0f106610d9e2fb84408477143c11d823d230d04e6092915e813b04e455a809d15b2144c579800706ce516429c89fe86cf1b9c00342fd8d661aa45604139813a2b642898af3000e19dc5f986390a3e1edc26b8761025e247a04ec0070e7a0274574800723c22ad44ff88dd0f164b543c8871f015a172c0678aed0ada04e417e8bdb0b0d0bf62898af305fa0cf410d8315158d04e605680cf0bea2bba04ec00723c22ad44ff81250a262bcc17e850f06ce02742e89117019e04e455042fd85fa144e669800685fb14cc0038af30a262ad417f82fd13fe2b6429cc1251ed22b1a289c0070ba2001c0e690350f221c7c06789030a3a144c2fd8ae48a6716ac0034513800e172c4b944eb8ba2033a003c86d15e2001c5728aef0bee0bc428881cd182d001e275800683fb02b4067400795e2001c57991f915b252145634007800e2ba405680b8800f153457893bb0a3a2ba444680b9019e2bcc265800709c227fc342883b12c623dc0a0851f058207f478682f8800f02e457991f9105e1cd433480cf09962ba456c8887111647c4003851f107627fa275caf109d62bcc05c85c515da19ac3458827104a14741d991e70a2513ae578866923f2209c41291e709d6033c28e83b30a272b1c8ce847089d72bc48fc88270cd221b49e58aa1055a13ac5748aef0bea12ca275c5e915dd000e354800288e349b432b81cd0ad607da039c0cf00e6289c0568bc30ba217145e58bff09c24df45ce4073979a033c05685d1179638948fc882723ce2b4c0e682cd0242387c43680731cad033e60f84eb1216033c63183290df229842348bc51216033c63185e11e4e05cc0908e40819f13ac238926d0f161e5c8f084eb12162f1457580cf0b963302238c4711216) (ReplayFast.packedGroup 6 0x145492e82a3020e0efc604827d0a6a0abc0278d9303650abe01280af0106238c2bc8f9725f61a141798143053a146428e82a3077e131a151c6090032033406d884f0b063bdc25e859306e10a7634280af01063e5c179814311c61824012829d09920edc2c183be853b020c0128e050d0a02bc7cb82f30286238c2bc92fb025a015425540838d5a490432f8e7b00061a8434f86a9015e382c26183a922f2003c041808520ea0b841eb88c5053e09461778e3324b1021605e92070109020e00786ad01ea094405e920701050946007865f0545049e057812704a20ecc1d483af053a1aa432f86a10d82171c8bc800f054741d417087aa853b09443048127015e00944718f970b26160c1b64251815e1a14128829d0282516404b82ff05ea1aa40e188f6853b094426293c1024e09be089812c84a3049c0578685004a1adc356851d0982238c3ec81bf1dea173c3168a2e837f15fc3b981b5803a2742093c0af004a130c3ce84c70d6e1acc356945911c632840df85a8815f198c16180af04de39ec09384c30d66131ca2c812c827b489c451848704a1049e13780af0cc639ec09382c30539049e1518663015e09bc304859b039a049c2d082c1056a198401293b11076131c26191890a3e122409086b30b8a012c59684cd186223d409e864305220abc98c86690cd6332c62b81b51a490abe05082af18ee326464e8f2521810abe78282c68547174c137429d825a131a093c0af05860b04093428193ce0c32138c8f10b2a1fb4206426f815e0b0c16086610d0a00943ce84c70986068435b85a8824f1474305936d04de305409688a4815f049c16082c304e202540198661077e1d941d28025055e02ba138c025024e0b046a69044824f0b040128059024d09be012860b015638c402a934884a30b04161803307aa09bc2bd420d9072098a021cdbf0086020a101c3a3098d06ce178830d2062412c8138e9d209e3cac106843715fd05e6659852d0e52309209ac143058600b4342841d26bd044e03c817902860b0c017801b004e00b434284d9022614c409a829f036504d60bc85310d0a00bc013801b005a044c0a184d90912080c1618135068a1e242de859915b63e5c012925705de1aa4980934084070b0c017868525fe06ce7cb9394826b04d40bc81430d0a136429882031b7e06cc3c485c70619080e0bc81350405083e00d802d2731080e101801b005e050c34284d90a620b0c7d183bb1f2e512401f4203803600b41d981e8838f137c0a84179826a050c017801b004e00b4342920902f20a0c26c81130912071c35586af053e4bfc9e286cd11fa36ca0e3c1430d0a0b0c26c851d0b6a0b520d9c2c3146a02f42dd4179826a006c9048143005e009c01686850982136408982d512f20dba09ac02f004e00b46c7407982861a141fa84d880d714fc14089b6809701ac002869f0083163c95783be800b0014384804110360654934806b026a259c2c885ad00a2012c7b34041826a3bbc2e280eb00f2001430086e10cfe1a7c02086430b22094417684da80831a7c1a2806b000a174409a804112ce4c3433f883901f6480c2de81792762365c1868fdc832b15dc1cb41358ba601ac38480051dde171407580790c02166c2e88135068a1b8433f8ad712ba4c342bb84250cc606940208967032a4ec420e419592ca02840a08143256240c40ca864301ba20e407d843d19850656306863104b613f4813870f19861b0c21e41358cfe18042cd86630ba2069477785c501d649a4908932b0c1a01a427e840307bd03ae1018d7115ad01e603c862f24d101e603580050ba601e40208103020219fc075814102864ac434f86650b2a16446e8809c81d7001433f8079068a0bd42e8830d000a4ec203cc6e10cfe1a7c331862f0a5200f617684d8800b01ac02085c50c024c3437085d30cfe1a7c21c83d90062007c2bb830f0b36078c0128005038e1ad2002c6e100d617142e9930d07b200c400f8601087215dc2cd81e3004a1a7c702867f061e259c41c822f039a17447778203005e1c24217804101d6160432192632756011c0bc829d000a149441d82d905da1e340a588f10a5900166e283d906fa0b3c36984cf098e2c8c0908149000a3bec1f2916919c500160ca82a3000a083c09a918b0e2609c403c803d217a403c87781b321bd09c67688ebd1d2206cc764420f9f923a047e2839f1f8d00160ca800504e2083c73e42719f6e3eec73f8fb9007a0e02002c1350e5e1cdc8c592b50dfe1c4c24f8e9700f22e3c0028ff921a209c485b449f841e1b1c751849f1d3d0a8e4838939041e0a8c36383e91d3d1b1e7668eeb03663a4a151ce8307d23a1a14ec69f0cfe0c3c00f8439059e001c15186d3099e2c8c4838939032a0524134829d0f0a4a2c97981350d8e2d247e183e91f7d0a8e33f869f0a4a20ec16c82ed05461e340a5470980d63bbc4b38df10b8a4c344b191ad10ba1ae49e146fb8bf226a227ec4fd014101ae4c2806a897300949a4406b91d6371c2e989810df617442e2806b0972270c4cc897b1aa615c443881cd07091bee11280251b9a033400c85d3010a0254300802926924c3425e802b004e1b8433f85910b8a165c31887d30a520dc416c8f7c8973260449181a5039a4ca433584b880d72604497893d126a2474335806a8db31a9c8e6874f05720b3456a81d11685))))) (q (q (q (ReplayFast.packedGroup 6 0x9e04091f3009a0094a4780270986131c8c486b70d6604a4057807f131203cc00b8b2701f2027c13181b504ce49bc33e86810865027e04f8ef303420ce4133855281f31acc35b8025021e3bcc0d080f91ff9043e0128263036a49bc07cc67d10d503ce35b8025079e06543b2826304ce03e43ca407f855a523c8f993e9004e130c35b804d004a1b14079807f07a6131c8c480af006a175c07ac305014210f457f841517b103ce1fc807f8c7e523c8f993e90522009c2639189015e130c359804d080e057c03f81110d82102c26a84d90cfa4004507803501424bc421e84ae815f48948ae92271146101c014c4d501aa0442013c0af13ce16e48f991790052009c05783af0732523c040804d004a03cc6b98605118503ce17886770cfa1a0408780a080530e8c1d78025005211bc7ae4029804e523c8f980250d6e230c35b9349045a034c22b402781020ebca4783fd004e04ec094811f0fe213541fb8160804f1a0433e867723e616e48bc940d009a02040578027039a0ebc1cc817d00523b644ca80a1021e03d407985370355043e978830521fa278c7a78909096d03d63408677014247cc76c867d075e0e64026802501e614643e386f1054a0dda079ca1f17ee34746848d350552313a014c9e70069009e1d183af073247cc01480270daa082420580f301ea08e401a40f58cee19f422f899913ae26b447489ec81e70b143b940af875e523c04080af0cfa0ff48f980af0cfa0ebc040804d004a03cc1e8846f01ea034c1a79421067903d62b3877504fe0a1412c40f3815e19f426986d10a8e136496c948f23e601340128ee10412230c35b87c501ea0d3c6aa94a0815f47cc02683f525b203cc48280ae81eb34a41bd40f381e60ffc1fa92d9009a16e44828351271a152a079c3f525b247cc026802509aa03cc1fd920d120a0d4469f856719122aaa079c3af291e47cc02684c5241a34fc2b38ef2815f483469f856719120962040d1f3009a0094355869f0cb2197c33086a10d5a372c65184c327820e8c8bc800f120a483c0578f5d01e649bc461826315a2070404040f38d4245e4007869f066206e469f808181020fdc96c40af809a1a7c8f986a10d5a130c8bc800f120a1964330865f19462ea430c946c809b1a140578083009a01e4079865f0f36328a079c04d015e020c03c80ab01e61a146de40f38986131c356805511c6366c573840a808b16548258e9d1ee2410402280f28157020c140804d0156016402a84c6815702ac041868507fa0132055c079009a020c342865f0d5a02ac07a861f021e4ecc26440f5809a01e43568083289202f407a93b305be4e9c26440f5809a01e435680ab015e020c07a802f289200c4350865f0d3e1aac34280250b8618c493183c504be225c264844f05ee0a8426d40f58d5a432432f80f5021e4bfc9e290750109043e350865f0d0a03546b580bd0c3e0b7c172905c81eb1ab432f86850b42132407a93b30c3d03d6350869f0d0a4bfc9e282ef158a136ca2482a081571ab41ea83d70986013435690c90d56020c01283bb01562f5c31f898881574bfc350869f01560bbc32f8079015e1a143678ca28157013435690c900f209bc44b4079809a020c05793b11076122403c80ab07aa03d4354869f0d421ab414f92ff05de130c92c89f308a6244207ad3b107aa1a148be8d750f12352c00b40ab90764ec424480f507b21ab4380407990764ec42448141009a020c057868523e6102c1e787730d521a7c32f86a10d5a0a7c97f82511945013603c93b101560fd402640ab815601e40a080af0d0a009426384c302561adc3568583118631bc6b98d8e809b02ac03c93b10282020c0b68283117a0e2c6c78033009a0582055c079028247cc305879d0bce0ed40ce4079815601e408784c3278209ba087c0ab00f247cc34280250d6e1ab40da4079a3e6020c0578685004a131410184c71c161adc35683b100f2160c6c581be8157041c09382cf004a02ac35586ad0992050c0fa8263021e4af20fac2cf028636fc95e41438d5608bc1ad82ad04b6098c9aa8dbf08220f3420d81f504d24bb49669266815718140128107015630dc12d80fb0286009431e8f728287159c26340ab804a160c15180af11c616bc2da8ef50286362c055824d269102ae1518025020e225c09382631b7e014c055878305e251ec0bc87ed07bd050e34281430b490a8e0418281824e17620d4c6851c32238a083c605004a041c15180af0352238c04182af050216d42bf4281850202bc0d488e3054615f41c742af85024d82151c0af03520a043428c6e83530a040ce86ad098506760128583010602bc34284d9118a0e2c24492f507760674354869f0d420a7c97f825b050a0bbc0d484a4833b044c0ce405780ae09ba0dac1b50b510a8605e92b1001d0a7650983dd07d627ea140c02515ce041e00e810684fb14748394107809e4d22041c0af0106238c2e982a104fa050c08392b1024e0a0213ec0af01063e5c47185d305420a740128609020e15e40938685061a09f42d2833c853b02bc04188e30b26174c08385771f2e049c186829d0f060a8c4a48c0885471a140788afa853b041c2e980af0106238c1fd8978820f02bc04188e30af21824012810723e6276c2c885a8820f02bc04188e30aee15e47cb8609024e1a1401282f325f6050c14e85190a3a) (q (ReplayFast.packedGroup 6 0x1e8c3d391b50e561dc44de80ad139e383c45341118222039404980911cde04544948e130a22143c48d850300c5045607281111cde024c04880ad00c61dc43a687271d32171c221411181ca024c048811481cb03944e081110ee1008e07d8022829b393c0a5c5d112a1051e04780911fb504ee047809125aa04ec4a389b102872ef4490413ba5aa1f8c047809301221ebc27a8833127d0466984861080230c0400880e5823227ac61780e51029047e046809103a5046605689d48023004408c83011356141c047808d0222062a072c75101c9046e4218e6e82330c044e040118602004208ac7a50e4e040674c85cb088500464e0850f002227d434b808f011a4dcc46b81150d4e1bd439f87450e6206340808ff6822b235c2fc89ea82231d1c96a80e59cde24ea008c08f011a0394180893b1cde1e943d380cb0e461cac287818d002204843c181010a2a464446b41018732024c04680911c9e275424183b3132d0396047808d1382039446381cf134623e44c185111caa1cf443340e581ca023c0488ea900c503960e8889a81930bec2df40bd8d2a3482057c349055a181406440a7a2ca1082040c0ad0b4200cca38855f27b20202019c04d060a00ca040c09f009a00945df907a806702bc053809f0052013405e91230b4200cc0678e1701ca132c2fd8d46806700a489185a101360094088847b097a040413886050b2a020413183911936015410780328223044482840bd814e3cac0578029009a413c05e9051086a0394088c111209a0f8c8294111a0a2040c82583e920a5040e1c59120817b413c0538f2b015e027c014804d004a02f482682d106d2040c94d81010c0a098c8248e9d00aa0fcc8258437170e132c65383ed20a502f682780a71e5602bc014804d004a02f46e180f9804a41ea05ec3bd017a4e1c0ac810118a502f61de80bd0982412c2ca843701cb033c2658ca6817b370c13a40af809a0c142638029009a029c05780bd0052131c1418c3b23fa3f7205ec0e5017a04fc08c830b1fb902f626a8bb909ad02be61d84c7112e029c04f8029009a32b405781a703463f74608830a815f00a444b809f1876131c14180a7009a47f42a58c5d006a0a1a053c339013e00a402680af024249bca2280d101f202f43fe811111e2033c26580a6822344840a7838b1b9214b205ec0af01f2511419c8029009a02f4890838b1b9205ea05ec04d015e03e419c8167025202f404f926f288a013c04a8029004a168426191890d6e32b408884d3160251bc019411189a22a0a07cc09f009a49bc06880290616056c07c85a12312387491a40f9809a0c2c0ad809f24de4a6c06a8029004a44849d3838b20f613540148d83232502be04a809f0052013444b80af061630ec263810f0b4605b40298cad00660e2c7a585d8815f225c19c809f005201340b48339015e03e406784cb0c6503e6478859501fa0da2057c339012a0a0c0b6930100a6159c01980d125360e2c0a3814b0a5a289471a40a798d233447938bca813f19f434f804d004a016418086df00fe1adc770869f032217442a1825a80ff00947b980291c0a38aa02cc04d00b200d404f80ae80b301fc33e869f004a03e402c801d01e62c0202cc09f009a044402c809501f219f434f8029004a161c60a8115098e005ca2281b5014e51bc53c4115812a161c33e869f0402014c6c79304822319f434f80991ae63b8435984c304023d7202cc0f90cfa1a7c014804d004a30dc12f917d0946044426385e700b237642c983051efa4fe416240f98c1603e2088c12b0cfa1a7c8be81e9014f0134094867d0d3e45f416285911ef9027e33e869f0052013401286e51ee63b8407c9191014e30dc9d5917d022204ac09481a10472027a088c4a30cfa1a7c26380591bb2164c7be8c0302c1029e34f80250dca3dcc07c80a705563bc4087cb9b098d03e633e869f0052013435b86092782376426140a78d3e00943728f730672025433e804d1e22096c053917d11fa027c09d812902c1027e16287f51ef901fe02683091b2619f4014804d004a0c2c04f8119021e0d4c30286e101f24ebc08a8bfb293e01fa087c01b01f3009430286e1275e378a04fc04d061619f4909809f01f23dc47188bfb024a01fa07cc01d004a0154027904481eb0094302930d0419027e909804d0cfa00a4012809f01e714747c0409f86162fec03f904f19c648246f089e280531734014809f004e0134057c3091b2502069b1826280530094040907b005101de03b852b271e0882014c09f004e01341858029075e47cc05790e11b8200d44ca8a8d17ee049472e40afa3e6027c05780f900520ebc012846f0c0a009c026830b07620e8c040905301ea1acc2608f7101e619f44e98ee100fe230c0a6917d17023eac08d803281eb009c026830b015e0094302808101ea1af207cc0af004a1814013804d06164ebc07ac6e101e70d4413040af809a132a04fc029004e01341808677246e1acc26283f528d900a62e984c70052009c3cd407f861600d40a2904e8053130c3598027009a027c91b804d004e40cc26186b723e6131c03f8ef1186e127404f91891c5202bc8ae8fbd084600a440840af9de20bc407a81b3020605d204fc2ad00ff009426186b723e6131c359804d004e40cc12d8263093a0ce493780d10ffa0cac03f830106120caa03fd2370615) (ReplayFast.packedGroup 6 0x29cc28686990d4e1d3c2b7803316ca0b346ee87ee801717e49494001800200340058010801b0034000801108ee0192006c001001a30bc407875d0bb62322006c0110002002e9e588d30022008c1ad804d00690006008800b000227bc8fc88270e92273c05687711379002e00080110016203c41491f90d162764335813a80170044000800b088617144ec93330046023c04887a1177a24a2005c011012602443358e990d16276441380ad0e921dc44e3400180020044011835b006a0026056804a8003000441387a102210006008802306b600d4345868f0cd6110c03e80011d6e519c1748f8680030044011835b006a1a2c33584430d0e02dc00680c3017e03040478091005e000427280130012507c0058fff200a0b9418683cb1f4a052422e400b8022008c1ad805d00690026008802306b600d4345866b059e024c048800b1e5e01748cf8fc1001242e2005c01100460d6c01a82cf001603040478093011a024478b90071fe642ec8cf897d03f6400c802900906fe1d8a009c01100460d6c01a868b0cd6110c33f808f0126024407180e70696189c0ff849300fe401a000c01100460d6c01a867f26aa000400980e30696124a009cf2f26aa08b4a29802d21b20be2000d355005e0044011835b006a1a2c3358443059e004c114947b0002467c79f8f48800308bc00580010182023c04989191fe23fec12681fb20221d6c10586f680270044011835b006a1a2c3358443059e02dc06180bf0182023c04980e7069609ec31385dd00fe3fc48088ffb0012082c7d48013099e407a017c01100460d6c01a868b0cd6110c33f8051005e06ec9aa819f24a2498c366824f01c6039c249891900ff467c7ad8f48805f1b84017405d9e5e250c10b402f80221a2c33584430d3e023c049808d012218940178f17200e095c90193c2805f0044011835b006a1a2c33584430c4a19fc34f8f2f1bc6047426c802f07a61ef2028c01100460d6c01a868b0cd6110c33f86b300ba49443e1801100460d6c01a868b0cd6110c33f869f0116023c049808d01223c5c803805108a204f4358407d8022008c1ad8035176a01f4371894d24460afc92a81468047004403f81150046052c08c40238022046c03f8023099601948fc80e513dd046e08a80110236050c0a5c01100fe47e408a802313b20396a4980e48287075c0ec801100fe47e401188af00d221da08ac07f022a004209dc5c50885047e0e68ad28237132c03f811991fe19b43458010822b1714072cfcb088501fe01180e5104e1e8408892290f4230bc03f41119cde24a2080c06705e1039641387e5011e024c07281110dde1804056806302020c74034893f0f5e4ebc4904111904e1e8473740e58fca1e8407281111cde023c049893f015a037c3d79373124104463d08e6f020322d40568063107a24ca072c7a123ce039473788b511c2465443f40e58dca48a43d0808f0126024470380e50ad6196c770807f0bde17c42fb860d0a523d3419084f706320f0c8038451123503963d08e6f23ce00444709035039a07da03fce6f126501962ab89cd185d008e047809100460734032895103ae2212032c06500221474301868715a652242e983b31c3e1ae44a2936b119e0c342ca406580220bc40e6808f0122008e754891280230044011806510b6049401180110222252c07280230022221403f88b9015a04042e589510886047c9268e448223008c008888500ca216c03f88b901ca023c046850f031a1d2c3a6873b0196040408f89510baa13c44a241018046004403f88b901ca17f40a5406580460044442802300220444472807f117203940468091232a1e44065814c8047008c03f80e500ca231c3b8874b0e76040442a812510ee13c42eb88be820301fc011887700fe008c07286e702025164458410180fe008c03288c70ee21d2c8da80e5221e17444654065804601fc07280b7018602fc06080ad1196040442a892d1162172c43b8443221e075c0f986730ada1e4438f87670e4a162410a85a707c20192080c02300fe02b4465808f011a04940c3874b236a392c16640238202023c04680230316061c285812118762252011c74b236a0404011887b01ca40ec2e8889c8203074414a8023011a024412187790efa46d4395877102020b346fa88f8804703942e8802303b2074444e402381ca04542e5807f03ca0394049808d0122110c0118f391e8635f479b82731e8e167c7a085d71935008e03f81e50222004404780930122486408d81191fe242142158d7d1cce41f442980231cb5046603f92190882046208dc5d701c904660468091089e326c14e885f019e049478a411188d20392080c2b7011a024414a81d1285901fe04f80e5023604044e386e9023201fa080c11b020204444cd850b0022252c072808f012602440318329177a13fc3d186490caa1d8452a8677009a147c26b890f11f1040607286e90222023c04980910202205440987510e66053c056813b0a1613cc28f86511c2617dc2af898682770444008808f0122050c4a3410181ca1ba4088813b0202053e0478093134e142c279851f290d04060498091020104ee072809301221fac3a881010022023c0488959177a24ca03fc51900fd046e08880110ee21d1c287813a8223044404f893f22ce046a08ac5d101c90446008808f012204444998959177a))) (q (ReplayFast.packedGroup 6 0x184c82a864101f603fc61a84391936133c072845b05b2030482f871480cb01bc2b68301013e44e403285fd01ce48e415b8bb3291a2ae2073c0e70fae0bfc35f808d07b6172c04f913900de01942fe89b910061d3c16382b501ca49b42c081e506024e0c6058107052a306410c41079406137c58140e7813e44e403780650bfa26e4401874f059a49b42c081e50602424c3eb82ff18160a540928a0280cb019435f809f01ce2a9489c858103ca02341ed87d705fe286403a84031d75039e35f808d0fae0bfc50c84df27062dc2032c6bf013e2a9489c858103ca01bc2b6808d0b960a2c595911b0ce601940f988070b4e0f9c83f40e58dbe19d434f813680df172c180809f0d7e02342c08c7f16ea07640f28b0704320a540379093062e309a071d4410f65030e986869f281e1be496c40c199b226e4060839d19ad03066b189b91a1902fe180846c81271b041808302811b00bc04680930172175c6898d0916160b2c8a48f9c816f1c7c7d78b0a8127174c6698cb2812317e415c8dba811b1a1c046805101221714657866b0126001c7e588250f2e01a45e082b703e61514169409380a21714657866b0d0e2d543458007104e07448f3926d1835024604685d300a3024405c8051099601a49e58809154a3e745bb4051a3e60bc40e689a119aa341c9228050812302b416580b8811b023404880b91836327c0d280ad039a32ac28685710bee32c2048c0910126174c61c409388ee49b43a78831012622643454093a4da1d3c4188091057200d43458f290cd613842e98a770e163412048ccd90379023604682ea811f075c56e408d8ba6306c2e282b9195e19ac1c1408b83ca0bc203fd0350bbd01f6345882723ce0b34254868b104e479c9368c3d27ee30a202ec185048d00be0218d17005e175c65a404380862dec02e93cb1a1501760178cb5067e01740178cb5059a1d3c418868b0cd61724688405d808648745bd40518bee305a021c02f005232d2017c051161a00bc68b868f104e479c02e8d0b03ae010a02ec02f1a2e0144347882723ce01747da805d005e345c028868f104e479c0d288dd0c9a29f202ec02f1a2e0f6c5f385c500ba069430381f7002a19341d5851d0aee041c22c405d805e345c028868f104e479c0e68043a4da3102017c5cb161a00bc03a804314f900be373805d005e17446858d11161a01960f9911b03ae51aa02ec5d11a162c340eb8a7d0ba2342c8c287910e3e155c68a405180a2345c26e8d03112e1684090839900ba132c450804d16f501460288043961a010c5f385d11a1611d40598cdc808726cc33c82ff008501465868a7d00ea138c26f8d171a060c04028805d815a342a028c9dd190a2c34181804d04322dea021c6930d521acc43e402fa8b22f9a016c6eb113e08d48434023a40616f434840139a6a2ed468e400d802629cc0058a85152a008c546856f005a2a640068a7b028a31d428685f70d3220dc46f914d0fc619243d7880b06220eb2006c00b150a2a540118a8d002629cc2868699001a295c28a937324f22882016c02f0a2a3bb4204802c805f004c0a2802d80b200b40098480805b008c02c8a21152a2a345d68776804700b402c800d14ae00b49b98a7b152a004c5398a9906c6008a016ca9514422eb40098a73152a1a6401690128027002c54a800d14ae004c54c86ef005e2a342e28cfd014215cc307853b14422eb437d402f952a17d40068a5708420ae4005869919fa1b7435380cb0e9e1d447558a21063a15c49b982ad039a29ec18d83128027003452b851d1826288454a88710842004c5468b65174e155a009c6b910ba258498693c3096a46b2005c0131442002c017814514e62a5434c83c90b41004e005802f028a29ec009800d14ae18144769309084205cc1c38db1067210a401891dc805f02b4005800d14ae1bc4113400b875a37d40098a95005e28845d68051176a2a64021933d0f221e2c065872725aa002c9e780a1030a52247278a8c80a337d40178a21152a29ec0b9850b279e1e9c395818880872a542fc8d94805f182c0068a57063a37d400986f10f023dcc9d7930914f605cc6bd838704fa010a009c1cd005e200c3a78012805f02b45468a95039a50fc6b140238b8a0282009d26d084100462168032801b00340098a7b0d362a540118a8d0bea142c353874f1bea029a006ca9500462a342fa801314f61a6c28586a70ea60d6c0068011085a0d84135851d15c21a9c39f8635031e075c291402380464eec539402380462a540098a7b081e02b454285070d3617dc01286a70ea610b41ad8011061a0c84827802922f2467c91285650a6a1c3a011ca95002629ec34d8a210bf200bc94e8022805f2a5451085f9002629ec34d802f151a02b4542850700471a9c3a98022805f2a5451085f9002629ec34d856f03b2142c31a855b0fdd004e0098a9903be00bc54680131532014409091650f164b5454a9213013e05ac9e78a2080a32ed454285150f060e641d783b30a5a29cc776809f092e14342048a2111ce17fc3918e50805f00bc53985fb00262a645da8a850a1a30ec0908d95084100be0098a990a2e108434e802f24f2027c510402f80262a645da8cfc805b0744506401380260eb2011d3111419004e506832905723504510835b0d7e01341a8830b209100461af8a56801b2a3454a85f5150a) (q (ReplayFast.packedGroup 6 0x1a8c2a0402d8dd600b41188f508037006c0828044815f181ca4481f70c9a147400a83b30ca501ee34d8d9e8037006c022c045005202f40224053a1ea17aa022d4a900a6011434a82390c3a3b7433d82f10d06494418e8605055a431c7b280ae808b014ca5482390c3a19ec37286250089014ea4994a8808b1b942948335191d008e28a92030b7a008c7698306800b40d49368b9e8003066c0004003817604140228597015a000c0028034800702ec05681050b8a1744022800300f63db405081cd1c7e0c14818805317562f6416b8c00817717440828045039a17140268e3f060a00d481880a100a630145dd896d175501ee2cb80048007013400185d1020a01140e685c51c7e0c1481880350142014c5dd802517560ae438292f10dc23dca029c1f3056e2b8c9ad8ad4808b4eec02685d1020a0c1430480ad0b8a174c03d804500a6500c023827680f735f42d982071c86405c87b40538ba602b40d285d10b8a01140299031048a02ec04f807a817740c405081f3032e2f2c5ec84970c7501ee0d280ad0ba2171412281050c122b0c5718b251bce14845e480250ab209da029c0450ba61714029856726024fa406a8dd10c32372404e40458b8a17440d280a10ba604142c0822f164e2dac1028577060a40c408d8047008a050c05d8c9b01ba1c3c1d3807b17e102ee2e985c5164e08145b585770ba20414182811b008e08bc0d280450286182405d813d0c86094c9d7413d8d661b8431e84fb1ba2147c5618ae31bce2c9205dc5d30b8a2c9c1028b6b0aee174408283050236011c11781a5008a050c81880a1179204f4370863d202e374410d8b2115fe2c943078508808b011c818863f0176511402241438c62122c314413d823618243218ef1098d046e3048b270971041602689e702360a149288105218e04f4593811b015a174c18e8609222e166c32f88d10fda08b209ec5972602445a09dc047222d046e04f82ad063a182419e825f02363ff490689e682371824156831d04be000c4688e2d020b027c2e288f5051a279a078c69b103d03ae0ec853880731b84300801b007225949d74039803602b40258035277617448d4915923da00e448688d9284a22b201cc601007203ac1d484a081d719f4056804b0b8a174c01c85d1261a006c1ec80eb28da363c56b84c112ca35da075c5d30b8a4eec00d80ad009619f418284c701de186c0ea40398cfa1a7c8be85bd027607ac263401b8072006c2c783af0b8a174463681f70dc210e41d983b9016a02b434f80eb0cfa012c986885d01e213144c58e8501de030c63c8b4502ba2afc7108e0d12820f9c04e40eb80360ebc2e280390dc210e4056804b0cfa0f0201cc01b075e0ecc34f80390cfa07b201cc60100360ecc2e8858f075e171463681f709820ea44238e85035e0ee405a91790236028437084390d3e363c01c862f0802389c15381cb0cba14a40d881972062317c7c8833a8073006c1d985d10b1e0ebc2e28c6d03ee13041d488471d0a0ee405a89610dc20ac406281050f7e25a200dc85d015a046c00d86210cfa1064025803912c203442e980eb098e02b402586210c1a171430085d10c5e04ec2cd8ad7034a15dc00b84fd07b2233c432413b80aa04f2075cdf12359006e00d8e2700721744056811b0b8a03ac30086e10cfa4c343ff8961039231e419a85d304aa10147168d3d091e065409e859b034a04ea09ec69f233504ee2bc8591002e0c240bc8dd11f222dba00dce2700721744056811b0b8a03ac30086e1003a006c00f813b0cb614a41a4930d12c2005c63c83350612101469e90310b222ac40d28dd102422f249bf8ad48277389c00e801b026f0b147be411d93e222ac14d411b868e188c3ef410180a2209c3798f1d266102f68f9868280a301444aa80bd00a202b402685a102fe0bc205ec5cd017a0144056868b0cd647e4697868b0cd647e49e5804d172502f69c180518d1e1a2c335864b0c921914323810102360d1445b8e272926012c607851f0c1a047405c8051017a1384064868b0cd6192c5488a89009a468c50e40bd817a34642fa8585234633845bf85c1105a1b7208ec11b12ce0404a4989e90d1619ac34784dd09c626ec57e93de8237040434791f9026e013409d811d02360dd429684e1197d04ee09b868b0cd647e41ed85cd02750406347868b0c8a47e4080804d026e4eec2b481cd027a13745c28ce721ae07841a0413d820204dc345866b23f204ec08081370ad207349dd804d0d1619148fc85c905d232a483181e106822d8209dc5d3199504de026868f0d1619ac8fc813709ba04ec2e68b93279634ba09dc0cf27962d8209bcd1f27962e1208ec9c909ba25fa080c04d00961a7c345866702321b8434f831f0201046e17d81650ad104668be880d237e131a08ac607267104468678878820f305c322864f259500060008d4e81ff000436b40e78002486a072ccf516da087461940c1912e01be9d1826e80cb34d468e816f189d00c62c0809f03ca172c89c8031160e027c0188aa50bfa26e4401874f24da2b2a018c0650d7e0c0404f82b3248e4c740468031078e1b7c33a86370c8203fc536403180ca027c180931d0d7e023403783db0dbe10e41ec8031003e2cc4209907f03de3aea037c0650602027c35f808d07b61b7c33a85810fae172c31886370c7e0794159931d248e) (ReplayFast.packedGroup 6 0x61c0c9817680ff04340bb406f80d21464374814900fe01bc049407f912e01a2037c06f098501a6067802f0d2e024405b807f0ba201a453a8a770a1e03ac0938a1880d3033c017808f024a3da40318091011e033c01781251ed201a40808007159604940eb923f09e104062eb809080d304947b48068819f024403f85d10d7e00c40468cfb14ee2c142aa8068816f017403f80910cee11b203fc08f0122174403f846917be0adc2e88b050b96341433981f30f3e0c8c034407f81221b9ca2c807f23ce1ed40488031005e023c31c802f011e4bbc5d0407f816e033c03f81d71571033e2fd8091221e02cc57a40b78122023c05b87210a1e443c58140b7806200bc34b86a70db61d4c3ae8031005e18e455c85cb1f5e2f82047c05d011e02dc527408f80ba02442e88c7d006200bc34b93ed190217d4092808f0c6902de02e80910ba231f4018802f0d2e4fb464085f50d4e1d3c373945915ba443c5d9409180ba024463d8c8300ba00d46408051104e20f40268b4a812301740488d01006a014406780b7005d033e025805d006a0144412882719fe226467d85f51ace15bc1368062816f52140314091812230fc04880b700ba00d40288827187a20f40418b3a816f017401a8051104e0244a068c3d0ac230e2048c091039a02dc8a485710197344c2fa85f71a124eec66d40b7a4da1d3c418805d00a200d2048c0b724da1d3c418809100a215a40574091816e452404885710196342205bc0b705b602468a485c50142033c01786e11a2615cc33e809100062de2067d45b065219bc42686cb23a6183c77f40b78ad202bc0289485016e137404640b780a220c43a9882f0e6a52148f8835f005e147c23940af80ba02742658bde80fb132c25f805080bb01f405780cf0602017402880b716e2209c8f38b0325b6018a057c0b706020174067801b005e02b40578051104e479c8b78d87187102de02680ce815f2dcc59d912d154901f62a6830100ba006c01780cf015e0404026880900fa45bc51840af8602017400d802f019e014441386a5009a01f40578c3d16ee25dc68340af8d4a1a5c7fa912e80fb0c0402e801b005e19a403e81cd015e0bc2034c5d118710176585805d020a34240eb80cf187e01a418e82ad04f2003409291650f221c7c2ab8d1280d301740678069016e342461f82b923da041c00680cb051d041e02e80cf055a3afc23c40cb8bea344a05bc10500bb01740508b79019e30fc05b8d09001202b4017914905c6344a05bc05d01422de42fe81d924da02dc3c8405d96f230fc08380ad1a1217f40ec926d0f221e2c06592d51a2608749e7805d0ae1041e61f91490b8a14cc68440cf819e041c2658bdf028a33ec00d802f22b647e409e81cd104e0cf43d0821b0235051608380cf099613bc5ef413d96e6006c01786691566456c8fc84b3104e08dc3d0811b862a30e2083c0cf06022f946848b0b27ea344a067c301019e2f9415b8105015a2de48a48039005e30fc4158d12819f006c01786690d2e041405685d3000e051c3908bdd16562f8c26e88cc817b13742e980068173352481085fd16c50276167803480e70fa400340458c723e7c8af400780e60114003809d017a4784632409d813a011405e8c20813b011400385d10172033c04e8e0f23ce1ed497785cb199501ce00385cb008a2f1c0398c65027a033c08d8ccb013a0adc19681d70e09011603980450cde041c0a28007013a174406781d71f3a319c7988c22828b001c2e880cf013a01142ce860f10d2308c0eb896c821716741b94045800e13ac08d8ccf020e21b42fa86dd0e3e3ebc04e400183e6178c92f80450bda272c0fc829305321854085800082870cb43cf413d8ba2001a08dccd3000d041e3528007020e174406785410139041e35280070ba2033c0838b9d013a3ebc0eb88030e9e0b3470d892d04c9041e00385d1019e0ae404e86a51f5e075c6fe40bd8b96001a039c301000f041c003807303fa21b42c084cb0172014441388310de62d6c2fa84b1199e4e34633945b184501ce0838143015a001e0838007019e02f40a38073009a3892039c007019e02f4083807300a2209c8f38e17027a387c090811b059901ce00380cf017a041c01a835b00e619b4345882723ce05120a3d15b06ae44020a2ce172392387a05ec107017a001c067886d028e01440048827104a479c3798b53028a19a40a585f9076614748ce8471166d052e0678b5d013a07447268e1e828f041c067886d006a0d6c039866d26521a2c5a9882723ce40d48e381cd024217920a2cccf0bf22d82003c10710da132c0288829000e1b6c0268952800f001c0834143819e001e9f98006827b143c5ab407380e6006c5d7411b83a2001a083c107017a2d7a083cc25020e32cc08d80ad197a141c0b98f1f1999046e0838cb3019e17f40ec81b6820f041c0568cbd0a1e02f45af809d03a230942b885f91999041e05e8b5f0d4221b406781070a2a49e42878511197a329c376831f00cd041e05e8b5f019e07642fe886d0a2a49e42c5850f0a22203c6128cbd194e107c3068e6b199902f6001804d02f5012e05e804b017503a637986a3020d037678493cb100902f64a7908105e2073405e80ad1712041a05ec01b015a02f44b2846e817b181405d8eef0cfa4ddc371883901d223cc25d93808177006c01a4045931a)))) (q (q (ReplayFast.packedGroup 6 0x49400982b900e234d434b8d9c801708bc0f28c7316320244627800d024a45948da80650a32004c0388d350d2e1b6c2468af919da001c301800b00ea10ec7394091989e02bc000817301222e2c03280a519264f5c3f8938d0a3224c44aa84bb000e33b43d480a31e4202dc1cc83ed122a397c095821f0bb102de9c684911bea1c32057c091171601940528c93271a12440388d350d2e46246528399089221d4676409180ca02946498c4f057201c469a89d7063a1f1c17d8bf7112e0cdc090911f059205cc3c5876b0001004e0528c9300ca1bc462789d70be6004c39c831d00d2322c0574069a71a146418e88ed0f8e20d49c84065989e02946498065001a02443948068812301940068c4f1d8604946ca80910f81019605b8bf700e201940008c4f12ea34d205bc0b70bb202e44eb86a10a2a29fa05cc0a519260bec3428c4f000220fc0b98da900f204646398fee816f02dc0a0840b014a324c05b82fb0282111c05c8001014a324c17d8c4f13ae05cc41f8da92762523c38c88e2817305040528c9305f6111c88c82c1021102de0388c4f1a6a2fdc338833700ca000405b80a1163207cc8b38562816f313c0388d3517ee0cdc15c9057137e102a052cc4f00e2029400081ad1a6901c605b938300e233b468e850d192634c434c809f1c762e2c7a780931bba402a038c071016e25947d64093812609048c3407180020fc403840b79a62313c05b80010a1605cc78f809f171502de4eb896101a24c3433e869f0a7e303c3d9843f1b8a1d046b740a586b63a246278d35014a2e2c05b8d1d249e05ac6fa911e816f4bbc3da883d1a6102966278d35014a3da2005c00b23e6001c58c88cf00ea02dc63981e5017251c400040b989ce313c98f81731d1902de8f988cf0c16020437888ed063a322c6279391015f05cc00040a586b60fc401940938d4a08fc0c7874b0e5646d43dc82cd04760d82009ca8d0026313c39480008027153454681250026313c8b2878b0ed6218c5fb40918572049416487930e5634743948139000205ac28b8e391a6a1eec7b493731925023e1ef8407000d02361ce836680ff18d472e846680e34dfc627405f904e479c029405d803a007c2bf40438d0a0b7433240238042010c300805d00460ecc28e8e1f24fe04547c984608047008402180ad000e06942cb80230002017c26e84c702424dfc031405f804202b40218039034a008c4d09197039a17145ff811c80bb00d43778021008600e42e280d301a20ac49598335034a165c01a83590ede0dda021c003004300d401083430036132c02f802100ba145c02184c5024227845fc8f8f1fce2124440405f8042132c02e800709ba30ec09094712205008602e895500ba147400384c502420004265801b004213740318d1f1dbe05cc88f40218242132c00d89e117f200845d2405d8d06010e26580070086017417881cd00be13748ad8be880bf0bc40e6801b0996017c7088bf880bf0bc40e684cb23be209c8f3903517d22f4c24b937314ba000202ec01b0996147402e912917f10176003805d00be01a69b9800080bf13748ef8825226a297445993ac80bb010c28e84cb22522fa2021c4cb0036010c2778bf8808713bc18e80430c1640fc000851b11aa132c5d28173272223ec0e6813a8087132c00d884905e207348ad8bf51fbe07c460b403787520ee4646403189be001a017c5fd03cd00060348001270600ba000c069015a010c0008d09011a24b403885cb1a0a19cc58281f3056e050c01b400180d200dc000808d00860174585892d00622ae401787571fda02cc7f5405d8002010c02e807f0142150402f8be480ff01fc02fc05d008626b400080691aa2355c02f946880ff01740eb804317ca0004034807f10e6487c017407f808601a402fc9551db101760eb803700020234034892d0062172c017869700ba2f847f692610a9e39b202ec069011a24b400085410aa22e8201bc001011a010c034805d190624b45d980ad0b9631f463f854115b900060348001006e255405c403780021744021806916f217f402f4001808601740008c8300fe01742fa8c808003010c06585d100d20244046892d000200dc2e58d0517c217ec2f6854f19ad00060348091000200de58285f5161100060468069125a00dc0478ba1000230e2048c02f006214bc66a85f71a0d023e034808d125a516c194866f109a474c28f855f011e01c42fd8bce811f19bc19482b9011d00060eb8000811f07cc3cf408d806e010c034858d0015010e046804309960174028882727c601a43438081167502360348043099601be028882723ce4cf2021c069015a01a405780511062017463e899f1872516c6a88042806f01a401b800700de47cc17881cd205e02bc83c805080ff174463e40718ba22f7a037c037000e175c01b808d00ba320c0928f69187d017e0568d08806f01a402e806f010201bc01b805f1a1201746418b79161601d410c405f815a01a201bc12500d2153444c84e300be01c47c581831ebe1a2401b937d26f20734413882f05760af40e2874923ce1c1c88381530eaa066403f818680e301a402e80ad18f9017e27180690a9a226409284cb00a237b4413882f0ff61d248f393e3082e1c1c09193b7039a076c0e2805f02ae054c038808f01fe0e6c352818f031202940c981310e2d023e38d874301da) (q (ReplayFast.packedGroup 6 0xc1400881dd08ca468c012804a806b025434a87b304fe03ec2a4402f892e001a013d1510175005601480ab063a005483d802913ce0ab492c8047026500569b98029055a0414377860513ce005432185d90b6238f47a54015855a00a418e86ef26e6279c04f8001120a483417784bd1ee64c2492c9233008e1dfa008c0270006004405e802f004e020400a804d016d0046013802f0021009e0488023005e02e407480270a3a2554057811b15c2024a013c02f0172024405e8027015e039c01180e927ca01b2013c511005e02e401180e9015a002c6d287450492009a00ac02f0172008c01a8de7002a03c2036c7b52622009a00ac023006a00bc05c8de70a3e35b4036816b0bc1002e00a800a81cb0054072400d802a003209cc0150db1028600a80a0826300546484127802a4b8a091c0151669047e00a8a8e823b005476c411b802a3b1a088c0151b5d043600a8ec4821300547114107802a4472080c0150f7503fe00a87c081f300549ce40f1802a3bfa076c01525ad03a600a921681cf00548d440e1802a456206fc0152291037600a8f6c81a700544cc40d1802a270a067c01517b1032e00a8b6c817b005467a40bb802a31da05cc015193102de00a8c00815f005469340a9802a2c92053c0151159029600a8b82813b00545a84091802a2e52045c0151731020e00a88d880fb00545f7407b802a33e203cc0151a5501be00a8c0480db005462c4069802a30ca032c0151685017e00a8baa80b300545994053802a2b52028c01515fd012e00a8aae806b005469d402f802a00d4000804b1a4e008c0178c591a7605bc0268c0080970054017860518b200d400089ed02e6012c09280690019012e0b98545223d00d69b9802f802a2e5462c802f00161eec0ec80350de2012c4108000809700545ca802f0016076462c926d0e9e1eec01192171b1900d600a8ec70ae100be00a802f015a174c6938007277600545ca8c590046485c67a91a90146125c35388750e7e0e641c684c711820002017c0150a224eec67a4027802a2c82011c015004e008c1178038804f005462c82b91c46002c02c8b9527063b1c017402380b22e52010c01500121eea00dccef185a2d9c0368c70802b00842e280530042020c00d805300a220bc383882723ce009c0108023006a174c00a8ad3000e048405384f10cad00d636a86a100a600842de92030221006e00080530a1600d4010801b2776012a029c07d0041012e0828051104e479c0d281cd24da316c45586f2806b0084013804b00a6008c2e98007006a01444178707104e479c3438e1f0b8a02440908063059a13c40e683850759014e01a8051104e479c00180911155012e01a8051104e009c010804b034a07346da8fd100a203a4413404b803600d402888270096316c379404b8042009c01a8051104e479c70f81210a1e195a013c0ad0043012c045802700a6012c00d91f300ca0082013c05300963c745c4851d004e017c570804b171247e441391e7059a255487a405f80022e248f9800723f220bc39a852109ba47c2013c04b00a63c7402f89af004d014e00d805f0a1e1444285800100de014c870807780ee1682029d1f9104e479c025947100a501be67794711a3d0196028882900be212463586da809701340148020807734cc5c68c5102e23252013cc4d0bf22cfa00dc04b017619fc00d869f004e1464371803b05e203e40f2403ba6ee2ed437086031f0212c41998aad063e02a432040278096009c05d8051104e479c04f8052804f027c05d8051105219fc013800101e200e400d8b890a3a0192013c01b0a2a2adc03282f08047017c0118acf057201bc03c8b1b0cd20384503803b00a2009a01dc05f00462b3c03c8b1b104e52148f38adf24da45940e681210bce00ea03cc06f0046017c2878acf00362b7c04e8abd00a2209c41891e71afe1d4c936916506c2049411e8a0700f22aa2011c5d30046014441391e70ad20734166812100de02444178735000e01ec70f92b91591024693681cd0ad101ee05e806f80de01ec028882723ce024432b8063024a49b408f8060812302b4037c07b00be2c3c0378ace80f701ec00d80a501222a9c55d8063162a119419b878f0f464c8c5884091815a0242052c07b015e02b401084ad014902be03d805f01be2c3a052c03b039a017c8ad8abc81230084256868280f701ec03ec5d3004501ee02f809d1579017e265804d2796160402f84cb0d06014441391e700f64ea41f8916480f7017c2c084cb0d06014441391e724da105c54e855b0ab901c64b7800080bf132c028882723ce01ec936805f0d3a23bc03891f3000e0c7c28e8f81153e143c2658051104e479c93681d709ba20c43a9882f0e6a4f2ca2d835f23e2236c1b0807d064e0c94235849b01cd01ee18f84cb00a2017c2a6882701221a7c370806700f50246265805100be4f2c4138a87102e4f9203dc5812796037403188ef1671017e26580511062017c18f809100f617cc1bc85f50bfa16047c68b9728b62d0203dc091063e132c028882700f61a8489e407b80f60002048c4cb00a2209c8f387fb05e2073403885fb02a901c626582f1039a014441391e70ff605542fe91d880bf1604265805f00a1009e010802723e6022a032c31f1f01004e350922706d5002e0528c93002600049b9800b1715004e0488c4f001a) (ReplayFast.packedGroup 6 0x48401d80671cc6029403280310d9100ee02585f9027100ce1dc85c50c02008c01e80e70066016c0908138807300447818ecd0c1e03b2019c005006500de0068491007a049400c4033a2764c0c044401981ce008c09c400f8036003c00e8019003e0ee49d18017001a00cc0248055009e00e401b8491007a0c3409380671d3900de1dc86010b8a0c3482590511d3a0e4c035904c8067006c00783b90032007400f8017006d003e007800d024a003c0198916806f003409289168067006c342804d0066045c08980370aea16f466f40378066003c09a4033825a003e0198129001d00ce01c801b028225e402684c71c1600dc09188ba801f001401c801b276220ec244804d277602d401d86ad008e0a7c01984c3001e021c1aa9400807700e400d814112f21a1433282b501d2048401193bb009a00ec1df8b6b039a039c31a403b844a473201cc5d300371a1402680570d661ab428285190002147434d807728b2046400d80050bae100c01d803921ea3614a32403b93f216dca3240398d3600c48158ea720de019c290875902a1006e03b80570d665164180851d00021464282804d000a175c5c4869b00be00e400d803b005e14848ea4077809a04c402b851d009a03fc00580010d361414a324057898a01dc2618057012e51649d883f505f901e60a084c327620e2c54b8085158101de262800501d2008c026800b24f2008c09080650202365203ac40f01c901be03785410151017602c80a3019d00ce242805c802b0054019405180a221d4025406d819601ec34b80ea800f0f8c003406b87c2001a034c3ed000d019e03a800680c70fbc003406189ce152a02ec4e71145014e27384288003145400040478d420002021c673238500f628e8114805b1a04a21402b8a02152a011c023005601dc08e402b804651c42858000804700ac06f80dd0022387c09080230d4a17140888cb70142102442090228057002c088811f1abe0042011c0050a1e01e2002c00500450086857801080130e740034005800a0024010802b23c21762015c02b0d3e00b4315809f063d00b601080070056027c004867f000a4e0c370869f1c4e149c18f8f81171200b4021803d00c229bc5b49459008e5034a32403da706001433f809f0012008437085270dfa00ac713831f1f02001c01680431712147c190803d0d32001ca2c87db190e1a640e38052807b1a649c1809f0012008437086fd0056389c18f8f8100862e24190803d1f35010e6c189a0807b43d47ba8b4c805b0284008800b021203740364021813e002400293830dc2175c0508011001604c401086fd1c4e3e6c190810d020e03dc08f4021813e00ac34f862b063e175c04f8009001604c43188005014200844dc88030e9e031401e402b813e0024282802b0bae0044016800a807b0b34092800c805700ac002930d07b2002430c86e10bb25164591402b8d761a7c3708067013e1a7c00280090cfe1b84034806b0002001c01e85290c1a18bc02e802b00861f5a015c011001626d4015405d8d3e198c02e81a900c500f69d8869f000a002401e86631b3606a4263406da30200aa01ec67f0d3e00f2035c67f00d501a600286e1193601a43fb853f27ce13e41ca82e680d3001464d809b261a002433f86e10d1a4f0c213844d003e018e2ec94592412023a030c011189a2c5c68d855528b22a2a02fca070e522b3a029c42100c2286c0b88a528057032c0158068808f14541ae944a8073018c87a8570805b04c47cd4023805a008c33a85d1000a1b8434f85d70fae11b406180b1016600e426384e909b251bc97a40398d3e168c6ec816d00ba04da016c301004500ae0ec926d0f221e2c39392d505721262011c09f000a028400885730072002c09881011b5a008a013c1d1082a0162011c02324da014a011d3f524da017a002d3830dc218743d98695005a009c2e2802b068a173400380470b9603fc00581e502624f9c011800101c2489c2b785570ff2200440187110e621d3c002839d081e13b4046908f088a08cc09384750bd1011e01585cb002900ae01686e10c3a009c2e2802b0c0a172c02386430f664e0c2e692c501fa033400580e300463e6c0e680f4808f4e0c06e402b805a4e0c01589810b9603e40058f9b004500ae01585cb03ca04c4813402b8b960c14015830d0dc2187401386430d6e1a7c43e402b805a172c07f800b026217340038695060a00ac16f8eef03ca009c3d983891d2900ae028893700a5009e2e6861d0dc24f9c986802b0b8a172c005802d2706038434a80010d36001c148832101c620e463c80ff0262460c1ce80268057001c0169383003200ac04d80cd01b612f46e380010b961714068801101a6002c1dd84971ac100b630186e10d3e39c4016403594560042016c695005a09fc01a861d0dc203cc1b2931d20324f9c197402d8c061b8434f87cf0c061b8430e85cb0b8a002c0718643002215bc34c9383005a37c40688d75014e1b5444880010106141c29e402d8c061b8430e85cb01c6190c2538695096a322400885c5001600d42e683471dde0c1402380c7005a09640258d5f00c9011e30186e10c3a172c7778695068e0c1414480e30c86129c25a8c890b8a00d401281e5005a374402540358c061a54071861d0dc21a7c04a85c50b96002c14b8035069a190c6f88455089609d41a38289050a))) (q (ReplayFast.packedGroup 5 0x660b78064801b004400684c500021a6c35d86b30006004c0038e1f002e186c2cb83990b8a02840028897001e058c097801b0032007404580590a4217b4085809c803b1c0c0e8805d1e79006603e87030149003600b83990006004c00380111c3e225c007800d26de0c2426280010d36006c03383a0802f131c008c011002e11f2008c0070022000c00c4011800e17140508601000a008c00b81210026003c1d9864d15ae00341848003002203a421d82050076019c0138eae8033048400c401b824e014200cc00501d2006200bc0070a3a000c000869b0a0a048407381388027174c2e68007000a028400791f3005203fc0058131004601bc34b91831bba01fa003c5d7000e005c2628001098e225c33b85cb01de001409f8013044601847a240138ba2001c28980170b9619dc077813f098a006c00085e7098e0a0c9c9815d01aa043c009401b800e131400085d10bce131c14180170cee172c077813f2726001444b915704963d1423f801c802f006c003c00f0cee02fc00380250256174433b800f0c0a240c05985ab08de1ab42608b0102b6005ca3784d8803b0184000802a800f240c00381210ba2003c28280010a3a1a6c3ac807e800f163400783010ba20484002801f003a001a00fcb4d21ea118c9cf80451bce05ac28f852100e1007600286770602491c98e89030b5600040ad806109ad001e003815f0b55001e2e881e50cee003c1e68007003a007c2e5898a803f00142eb86771ba2056c26b84d90912007c261879d000248bc030401f8bae174400f40078ba207942eb8677000e3744538815b00c601cc26c8eb3003f02cc0814007879a04ac2eb8677001e262c30b81c301b2363c01683d50f96425c0038210803b175c75c90b300d24294260890280370c0400783030a25004e4a08e0d00c60602007c01b0ba2004c41d93b10912003c17d84310192007426186bb00020974030401d8026003c064801b086220ec9d884890fe20bec0a093bb075e0ee41d48163242a130403c80d70055004e007801b009a003400e83af07660ea49b7801f0c3600cc018804726120e1c0298769007e004c6d94033800a026406680db0b8a034406980a7092a12f4050802f00ce00e2018c0410035007e060801d8036180402686850036007400f859b0aea131c00e801b025a174c298401f8b7a078c096917d0d5a132200ec01b0ba64e8c00d83b9003e0074006800f009a00140748037006248640278033099100de026801d000a03a400f800d219251243bd80338a3a000401180110456014c092803b00ce004473a80751cf100c601183b9003a0034008822b006e00cc526863f00b6) (q (ReplayFast.packedGroup 2 0x1c0118001001600d43ce4003800e00040098015000a002c011806d0012001c00080210015000600780130022225c70f85c5098a1acc00680010d76000c003801707320014182801b0116016400c80a480371a6c00d807d019e00bc43a401b8d36006c05081f3232a1e443c587670f2e084c021829114b1) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40696 : (runProg 6 (evenMask 217) (s40696,get4 s40696 0) p40696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h80 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s40696 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,Z7334,(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z4757 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1857,(R Z5504 u117 117),Z1857,Z1857⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6460,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4136 u84 84) u93 93),(R Z7502 u28 28),(R Z188 u84 84)⟩,⟨(R u71 Z1165 71),Z4884,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R Z5628 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6753,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4348,(R (R Z7737 u28 28) u108 108),(R u71 Z367 71)⟩,⟨Z1439,(R Z5147 u84 84),Z1439,Z1439⟩,⟨(R Z2346 u105 105),Z5821,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3326,(R Z6874 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z657 14),Z4524,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1666 1),(R Z5294 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6152,Z2560,Z2560⟩,⟨Z3545,Z7095,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R (R Z7398 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1046,Z4782,Z1046,Z1046⟩,⟨Z1902,(R Z5527 u93 93),Z1902,Z1902⟩,⟨(R u120 Z2859 120),(R Z6536 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4170 u84 84),Z7539,(R u14 Z261 14)⟩,⟨(R Z1207 u56 56),(R Z5061 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2054 u56 56),Z5656,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6786 u16 16) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z440,(R Z4391 u93 93),(R Z7812 u108 108),Z440⟩,⟨Z1553,(R (R Z5188 u84 84) u117 117),Z1553,Z1553⟩,⟨Z2404,(R Z5843 u117 117),Z2404,Z2404⟩,⟨Z3382,(R Z6928 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),Z4630,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R Z5423 u93 93),Z1739,Z1739⟩,⟨Z2633,Z6240,Z2633,Z2633⟩,⟨Z3591,(R (R Z7173 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R (R (R Z7434 u16 16) u28 28) u80 80),(R u1 Z42 1)⟩,⟨Z1095,(R Z4820 u93 93),Z1095,Z1095⟩,⟨Z1945,(R Z5565 u93 93),Z1945,Z1945⟩,⟨(R u120 Z2924 120),Z6628,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4211,Z7582,(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),(R (R Z5098 u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2180 106),Z5693,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3228,Z6810,Z3228,Z3228⟩⟩,⟨⟨(R u107 Z529 107),(R Z4420 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1584,(R (R Z5231 u93 93) u117 117),Z1584,Z1584⟩,⟨(R u107 Z2440 107),Z5964,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3443,Z6952,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),Z4667,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z5446,Z1771,Z1771⟩,⟨Z2659,(R (R (R Z6311 u16 16) u28 28) u80 80),Z2659,Z2659⟩,⟨Z3642,Z7232,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R (R (R Z7464 u16 16) u80 80) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,Z4843,Z1127,Z1127⟩,⟨Z1975,Z5591,Z1975,Z1975⟩,⟨(R u121 Z2960 121),(R (R Z6716 u16 16) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4315 u93 93),Z7637,(R u71 Z329 71)⟩,⟨Z1373,(R (R Z5123 u84 84) u117 117),Z1373,Z1373⟩,⟨Z2261,Z5733,Z2261,Z2261⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6842 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4468,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5257,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6040,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3505,Z7022,Z3505,Z3505⟩⟩,⟨⟨Z909,Z4702,Z909,Z909⟩,⟨Z1822,Z5483,Z1822,Z1822⟩,⟨Z2729,Z6384,Z2729,Z2729⟩,⟨Z3730,(R (R Z7300 u16 16) u80 80),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,Z7338,(R u1 Z12 1)⟩,⟨Z969,(R Z4763 u84 84),Z969,Z969⟩,⟨Z1871,(R Z5510 u93 93),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6476,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4142 u84 84),Z7513,(R Z192 u84 84)⟩,⟨(R u71 Z1172 71),Z4889,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z5633,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6760 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4356 u117 117),(R (R Z7744 u28 28) u108 108),(R u1 Z392 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5168 u84 84) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2356 62),Z5826,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3339,Z6893,Z3339,Z3339⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4532,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u1 Z1678 1),(R Z5299 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6180,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3551,Z7102,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R (R Z7405 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4802,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1922 u117 117),(R Z5534 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2877 u117 117),(R (R Z6556 u28 28) u108 108),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z289,(R (R Z4176 u84 84) u117 117),Z7546,Z289⟩,⟨(R u120 Z1217 120),(R Z5067 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2061,Z5662,Z2061,Z2061⟩,⟨(R u126 Z3195 126),(R (R Z6792 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4399 u93 93),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1557,Z5211,Z1557,Z1557⟩,⟨(R Z2427 u43 43),(R Z5849 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3388,(R (R Z6934 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),(R Z4636 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1746 106),(R (R Z5427 u93 93) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2638 u52 52),(R Z6256 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3596,Z7182,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R (R (R Z7444 u16 16) u28 28) u80 80),(R u65 Z63 65)⟩,⟨(R Z1102 u30 30),(R Z4825 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1951,(R Z5570 u93 93),Z1951,Z1951⟩,⟨(R u57 Z2940 57),Z6652,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4228,(R Z7591 u28 28),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5104 u84 84) u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z5700,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R Z3232 u64 64),Z6818,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z546,Z4440,Z546,Z546⟩,⟨Z1589,Z5236,Z1589,Z1589⟩,⟨(R u107 Z2446 107),Z5980,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3452,(R Z6961 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z856 65),Z4672,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),(R Z5450 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2695 116),(R (R Z6324 u16 16) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3649,Z7243,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4024,(R (R Z7474 u16 16) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z4848,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z5596,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),(R Z6721 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4322,(R Z7691 u28 28),(R u71 Z333 71)⟩,⟨Z1381,(R Z5131 u84 84),Z1381,Z1381⟩,⟨Z2304,Z5738,Z2304,Z2304⟩,⟨(R u126 Z3302 126),Z6850,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4484,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1639,Z5263,Z1639,Z1639⟩,⟨(R (R Z2506 u80 80) u108 108),Z6052,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3515,(R (R Z7068 u16 16) u80 80),Z3515,Z3515⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4707,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,Z5488,Z1829,Z1829⟩,⟨Z2740,Z6408,Z2740,Z2740⟩,⟨Z3739,Z7307,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z7347,(R u1 Z16 1)⟩,⟨Z982,(R Z4770 u93 93),Z982,Z982⟩,⟨Z1885,(R Z5516 u93 93),Z1885,Z1885⟩,⟨Z2837,(R Z6496 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4147 u84 84),Z7517,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z4894 u117 117),Z1182,Z1182⟩,⟨Z2030,(R Z5639 u117 117),Z2030,Z2030⟩,⟨(R u116 Z3106 116),Z6768,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4370 u93 93),(R (R Z7755 u28 28) u108 108),(R u1 Z405 1)⟩,⟨Z1461,(R (R Z5174 u84 84) u117 117),Z1461,Z1461⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5831,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3353,(R (R Z6917 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4539 u117 117),Z705,Z705⟩,⟨(R u65 Z1698 65),Z5305,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2590 116),(R Z6196 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3568,Z7139,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R (R (R Z7413 u16 16) u28 28) u80 80),(R u65 Z33 65)⟩,⟨Z1077,Z4808,Z1077,Z1077⟩,⟨Z1926,(R (R Z5538 u93 93) u117 117),Z1926,Z1926⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6580,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z296,Z4195,Z7556,Z296⟩,⟨(R u120 Z1228 120),(R Z5072 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2070 120),(R Z5683 u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3201 126),Z6797,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z514,(R (R Z4405 u93 93) u117 117),Z514,Z514⟩,⟨Z1563,(R Z5218 u117 117),Z1563,Z1563⟩,⟨Z2431,(R Z5858 u117 117),Z2431,Z2431⟩,⟨Z3425,(R (R Z6940 u16 16) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z817 1),Z4647,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1753 106),Z5432,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 Z2645 116),Z6272,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3613,(R (R (R Z7198 u16 16) u80 80) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R (R (R Z7448 u16 16) u28 28) u80 80),(R u65 Z67 65)⟩,⟨Z1114,Z4831,Z1114,Z1114⟩,⟨Z1959,(R Z5576 u93 93),Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6672,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4238 u117 117),Z7597,(R u71 Z320 71)⟩,⟨Z1358,(R (R Z5110 u84 84) u93 93),Z1358,Z1358⟩,⟨(R u107 Z2235 107),Z5707,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3247,Z6830,Z3247,Z3247⟩⟩,⟨⟨Z561,Z4447,Z561,Z561⟩,⟨(R Z1601 u93 93),Z5245,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2459,Z5996,Z2459,Z2459⟩,⟨Z3458,(R Z6982 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u26 Z875 26),(R Z4680 u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u107 Z1796 107),Z5457,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6340 u16 16) u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3665,Z7278,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z159,Z4044,(R (R (R Z7479 u16 16) u80 80) u108 108),Z159⟩,⟨(R u7 Z1143 7),(R Z4855 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z5602,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R (R Z6733 u16 16) u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4327,Z7707,(R u7 Z338 7)⟩,⟨Z1389,(R Z5136 u84 84),Z1389,Z1389⟩,⟨Z2318,Z5745,Z2318,Z2318⟩,⟨(R u126 Z3306 126),Z6858,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4492,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1653 u80 80),Z5285,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2515 57),Z6076,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3522,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z922,(R Z4720 u117 117),Z922,Z922⟩,⟨(R Z1844 u52 52),Z5493,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2745,Z6424,Z2745,Z2745⟩,⟨Z3759,Z7314,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R (R Z7358 u28 28) u108 108),(R u65 Z20 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4776,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1895,(R Z5521 u93 93),Z1895,Z1895⟩,⟨(R Z2849 u56 56),Z6516,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u84 84),(R Z7525 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1199,Z4903,Z1199,Z1199⟩,⟨Z2045,(R Z5648 u117 117),Z2045,Z2045⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6781 u16 16) u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4377 u93 93),(R Z7799 u108 108),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),(R Z5181 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z5838,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3373,Z6921,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z4548,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5312,Z1712,Z1712⟩,⟨Z2605,Z6216,Z2605,Z2605⟩,⟨Z3574,Z7153,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R (R (R Z7419 u16 16) u80 80) u108 108),(R u1 Z37 1)⟩,⟨Z1086,(R Z4814 u93 93),Z1086,Z1086⟩,⟨Z1934,(R Z5560 u93 93),Z1934,Z1934⟩,⟨(R u120 Z2920 120),Z6600,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4203,Z7572,(R u7 Z304 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5094 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2074,Z5688,Z2074,Z2074⟩,⟨(R u126 Z3208 126),Z6801,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z522,(R Z4414 u93 93),Z522,Z522⟩,⟨Z1574,(R Z5224 u93 93),Z1574,Z1574⟩,⟨Z2435,Z5868,Z2435,Z2435⟩,⟨Z3433,Z6947,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z840 65),Z4655,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1758 106),(R Z5439 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2651,(R (R Z6296 u16 16) u80 80),Z2651,Z2651⟩,⟨Z3618,Z7221,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u93 93),(R (R (R Z7457 u16 16) u80 80) u108 108),(R u65 Z71 65)⟩,⟨Z1123,Z4837,Z1123,Z1123⟩,⟨Z1971,(R (R Z5582 u93 93) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2954 121),(R Z6692 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4248,(R Z7619 u108 108),(R u71 Z325 71)⟩,⟨Z1368,(R Z5115 u84 84),Z1368,Z1368⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R Z5728 u117 117),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨Z3260,(R Z6835 u108 108),Z3260,Z3260⟩⟩,⟨⟨Z574,(R Z4455 u117 117),Z574,Z574⟩,⟨(R Z1605 u93 93),Z5252,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6012,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3498,(R Z6996 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u26 Z882 26),Z4691,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1814,Z5462,Z1814,Z1814⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6364 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3677,(R (R Z7294 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z163,(R Z4124 u84 84),Z7492,Z163⟩,⟨(R u7 Z1149 7),(R Z4879 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z5607,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z6742,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4343,(R Z7723 u108 108),(R u71 Z361 71)⟩,⟨Z1393,(R Z5142 u84 84),Z1393,Z1393⟩,⟨Z2330,Z5752,Z2330,Z2330⟩,⟨Z3321,Z6869,Z3321,Z3321⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4506,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1657 u80 80),Z5290,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2542 121),Z6100,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,(R (R Z7077 u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z942,(R Z4751 u84 84),Z942,Z942⟩,⟨(R u116 Z1850 116),Z5498,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u62 Z2781 62),Z6440,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3775,Z7324,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,Z7335,(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z4760 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1860 116),(R Z5505 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6464,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z189,(R Z4138 u84 84),Z7503,Z189⟩,⟨(R u71 Z1167 71),(R Z4885 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z5630,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),Z6756,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4350,(R Z7741 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5165 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2347 u105 105),Z5822,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3328,Z6877,Z3328,Z3328⟩⟩,⟨⟨(R u14 Z659 14),Z4527,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u1 Z1672 1),Z5296,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,Z6168,Z2570,Z2570⟩,⟨Z3546,Z7096,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R (R Z7399 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1047,(R Z4799 u93 93),Z1047,Z1047⟩,⟨Z1919,(R (R Z5528 u93 93) u117 117),Z1919,Z1919⟩,⟨(R u120 Z2860 120),(R Z6544 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4171 u84 84),Z7540,(R u14 Z267 14)⟩,⟨(R Z1208 u56 56),(R Z5062 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2055 u56 56),Z5657,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z3181 62),(R (R Z6787 u16 16) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4392 u93 93),(R Z7814 u108 108),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1554,(R (R Z5189 u84 84) u117 117),Z1554,Z1554⟩,⟨Z2415,Z5845,Z2415,Z2415⟩,⟨Z3384,Z6931,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),Z4631,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1740 106),(R Z5424 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2634 u52 52),Z6244,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3593,Z7174,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R (R Z7437 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z1097 u30 30),(R Z4821 u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1948,(R Z5566 u93 93),Z1948,Z1948⟩,⟨(R u120 Z2928 120),Z6632,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4212,(R Z7584 u108 108),(R u7 Z310 7)⟩,⟨(R u121 Z1277 121),(R Z5100 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),(R Z5694 u117 117),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122)⟩,⟨Z3229,Z6811,Z3229,Z3229⟩⟩,⟨⟨(R u107 Z535 107),Z4422,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1585,(R Z5233 u93 93),Z1585,Z1585⟩,⟨Z2441,Z5968,Z2441,Z2441⟩,⟨Z3445,Z6953,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),Z4668,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),Z5447,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2665,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2665,Z2665⟩,⟨Z3644,Z7233,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R (R Z7468 u16 16) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,Z4844,Z1128,Z1128⟩,⟨Z1976,Z5592,Z1976,Z1976⟩,⟨(R u121 Z2962 121),Z6717,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4316 u93 93),(R Z7646 u28 28),(R u71 Z330 71)⟩,⟨Z1374,(R Z5125 u84 84),Z1374,Z1374⟩,⟨Z2262,(R Z5734 u117 117),Z2262,Z2262⟩,⟨(R u126 Z3293 126),(R Z6843 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4470,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1633,Z5260,Z1633,Z1633⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z6044 u16 16) u80 80),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3506,Z7026,Z3506,Z3506⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4703,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z5484 u117 117),Z1823,Z1823⟩,⟨Z2731,Z6392,Z2731,Z2731⟩,⟨Z3733,(R (R Z7301 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R Z7339 u108 108),(R u1 Z13 1)⟩,⟨Z971,(R (R Z4764 u84 84) u117 117),Z971,Z971⟩,⟨Z1873,(R Z5513 u93 93),Z1873,Z1873⟩,⟨(R u126 Z2818 126),(R Z6480 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z194,(R Z4143 u84 84),Z7514,Z194⟩,⟨(R u71 Z1174 71),(R Z4890 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z5634 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6764 u16 16) u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4362,(R Z7749 u28 28),(R u1 Z396 1)⟩,⟨(R Z1445 u84 84),(R Z5170 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5827,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3341,Z6901,Z3341,Z3341⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4534,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2585 u58 58),Z6184,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3563,Z7106,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R (R (R Z7407 u16 16) u80 80) u108 108),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4805,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1923 u117 117),(R Z5535 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z292,(R Z4182 u84 84),Z7547,Z292⟩,⟨Z1222,(R Z5068 u84 84),Z1222,Z1222⟩,⟨(R u120 Z2064 120),Z5680,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3197 126),Z6794,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4400 u93 93),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1558,Z5214,Z1558,Z1558⟩,⟨(R u107 Z2428 107),Z5852,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3390,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z754 u80 80),Z4643,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u106 Z1749 106),(R Z5429 u93 93),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u116 Z2640 116),Z6260,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3608,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R (R (R Z7445 u16 16) u28 28) u80 80),(R u65 Z64 65)⟩,⟨Z1103,Z4826,Z1103,Z1103⟩,⟨Z1954,(R Z5571 u93 93),Z1954,Z1954⟩,⟨(R u57 Z2941 57),Z6656,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4231,(R Z7592 u28 28),(R u7 Z317 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5107 u84 84) u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z5701,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R Z3233 u64 64),(R Z6819 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z548,Z4443,Z548,Z548⟩,⟨Z1597,Z5239,Z1597,Z1597⟩,⟨Z2451,Z5984,Z2451,Z2451⟩,⟨Z3454,(R Z6972 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z859,Z4674,Z859,Z859⟩,⟨(R Z1791 u43 43),Z5452,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6328 u16 16) u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3651,(R Z7251 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4026,(R (R (R Z7475 u16 16) u80 80) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z4851,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z5597,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6723,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,Z4324,(R (R Z7693 u28 28) u108 108),Z334⟩,⟨Z1384,(R Z5132 u84 84),Z1384,Z1384⟩,⟨Z2310,(R Z5739 u117 117),Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z6851,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨Z1641,(R Z5264 u117 117),Z1641,Z1641⟩,⟨Z2507,Z6056,Z2507,Z2507⟩,⟨Z3517,(R (R Z7069 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z915 u90 90),(R Z4715 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1831,Z5489,Z1831,Z1831⟩,⟨Z2741,(R Z6412 u28 28),Z2741,Z2741⟩,⟨Z3741,Z7308,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R Z7353 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z4771,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1888,(R (R Z5517 u93 93) u117 117),Z1888,Z1888⟩,⟨Z2839,Z6500,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4148 u84 84),(R Z7518 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,Z4896,Z1187,Z1187⟩,⟨Z2031,Z5641,Z2031,Z2031⟩,⟨(R (R Z3120 u108 108) u122 122),Z6774,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4371 u93 93),(R Z7762 u28 28),(R u65 Z415 65)⟩,⟨Z1464,(R Z5176 u84 84),Z1464,Z1464⟩,⟨(R u126 Z2377 126),(R Z5833 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,Z6918,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4540 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5306,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z6200,Z2596,Z2596⟩,⟨Z3569,Z7146,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R (R Z7414 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1079,(R Z4809 u117 117),Z1079,Z1079⟩,⟨Z1927,(R Z5540 u93 93),Z1927,Z1927⟩,⟨(R u120 Z2914 120),Z6584,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4196,(R Z7557 u108 108),(R Z297 u78 78)⟩,⟨(R Z1229 u84 84),(R (R Z5088 u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2071,Z5685,Z2071,Z2071⟩,⟨(R u126 Z3202 126),Z6798,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4407 u93 93) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1564,Z5220,Z1564,Z1564⟩,⟨(R u107 Z2432 107),(R Z5859 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3427,(R (R Z6941 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),Z4648,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1755 106),Z5435,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u116 Z2646 116),Z6276,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3614,Z7203,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3979 u84 84),(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108),(R u65 Z68 65)⟩,⟨Z1116,Z4832,Z1116,Z1116⟩,⟨Z1963,(R (R Z5577 u93 93) u117 117),Z1963,Z1963⟩,⟨(R u57 Z2946 57),(R Z6676 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4239 u117 117),Z7607,(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),Z5725,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨Z3257,Z6831,Z3257,Z3257⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4448,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1602 u93 93),Z5247,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2475 u64 64),Z6000,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3489,(R Z6993 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z877,Z4686,Z877,Z877⟩,⟨(R u107 Z1799 107),Z5458,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6348 u16 16) u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3668,Z7282,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z160,(R Z4121 u84 84),(R (R (R Z7485 u16 16) u80 80) u108 108),Z160⟩,⟨(R u7 Z1145 7),Z4857,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5603,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z6734,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4328,(R Z7708 u108 108),(R u7 Z340 7)⟩,⟨Z1390,(R Z5137 u84 84),Z1390,Z1390⟩,⟨Z2319,Z5746,Z2319,Z2319⟩,⟨Z3317,(R Z6859 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z609 14),Z4494,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1654,Z5286,Z1654,Z1654⟩,⟨(R u57 Z2518 57),Z6080,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,(R (R Z7073 u16 16) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z926,Z4730,Z926,Z926⟩,⟨Z1845,Z5494,Z1845,Z1845⟩,⟨Z2772,Z6428,Z2772,Z2772⟩,⟨Z3760,Z7320,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7361 u28 28),(R u65 Z21 65)⟩,⟨Z1023,Z4778,Z1023,Z1023⟩,⟨Z1897,(R Z5524 u93 93),Z1897,Z1897⟩,⟨(R Z2850 u56 56),(R Z6520 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4163 u84 84),(R Z7526 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R Z5058 u84 84),Z1203,Z1203⟩,⟨Z2048,(R Z5649 u117 117),Z2048,Z2048⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6782 u16 16) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4379 u93 93),Z7800,(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),(R Z5182 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2388 126),(R Z5839 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,(R Z6922 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),Z4623,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1715,(R Z5418 u93 93),Z1715,Z1715⟩,⟨(R Z2611 u122 122),Z6224,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3575,Z7158,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R (R (R Z7424 u16 16) u28 28) u80 80),(R u1 Z38 1)⟩,⟨Z1088,(R Z4815 u93 93),Z1088,Z1088⟩,⟨Z1936,(R Z5561 u93 93),Z1936,Z1936⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6604,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4204,(R Z7578 u28 28),(R u7 Z305 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5095 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u120 Z2076 120),(R Z5689 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3209 126),(R Z6802 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4415 u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1577,(R Z5227 u93 93),Z1577,Z1577⟩,⟨Z2437,(R Z5871 u117 117),Z2437,Z2437⟩,⟨Z3434,Z6948,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z843 65),Z4656,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z5441,Z1761,Z1761⟩,⟨Z2655,(R (R Z6300 u16 16) u80 80),Z2655,Z2655⟩,⟨Z3619,Z7222,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3999,(R (R Z7458 u16 16) u80 80),Z87⟩,⟨Z1124,Z4838,Z1124,Z1124⟩,⟨Z1972,(R (R Z5583 u93 93) u117 117),Z1972,Z1972⟩,⟨(R u121 Z2955 121),(R Z6700 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4249,(R Z7623 u108 108),(R u71 Z326 71)⟩,⟨Z1369,(R Z5116 u84 84),Z1369,Z1369⟩,⟨(R u107 (R Z2241 u105 105) 107),Z5730,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3261,(R Z6839 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z575,(R Z4456 u117 117),Z575,Z575⟩,⟨Z1606,Z5253,Z1606,Z1606⟩,⟨Z2482,Z6020,Z2482,Z2482⟩,⟨Z3500,Z7003,Z3500,Z3500⟩⟩,⟨⟨(R u26 Z884 26),(R Z4695 u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1818,Z5463,Z1818,Z1818⟩,⟨Z2722,Z6368,Z2722,Z2722⟩,⟨Z3689,(R (R Z7295 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z164,(R Z4131 u84 84),Z7494,Z164⟩,⟨(R u71 Z1158 71),Z4881,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z5625,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3055 121),Z6748,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4344,(R Z7734 u28 28),(R u71 Z363 71)⟩,⟨Z1426,(R Z5143 u84 84),Z1426,Z1426⟩,⟨(R Z2342 u105 105),Z5817,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3322,(R Z6870 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4508,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1658 u80 80),Z5291,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2547 121),Z6108,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,(R (R (R Z7078 u16 16) u80 80) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z943,(R Z4753 u84 84),Z943,Z943⟩,⟨Z1851,(R Z5499 u117 117),Z1851,Z1851⟩,⟨(R u62 Z2789 62),Z6448,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3776,Z7326,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,Z7336,(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z4761 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1863 116),Z5508,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6468,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4139 u84 84),Z7506,(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),Z4887,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z5631,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6758,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4353 u117 117),(R Z7742 u28 28),(R Z386 u80 80)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5166 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2348,Z5823,Z2348,Z2348⟩,⟨Z3333,(R (R Z6886 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z661 14),Z4528,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u1 Z1674 1),Z5297,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6172,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3547,Z7099,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R (R Z7400 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1049,Z4800,Z1049,Z1049⟩,⟨(R Z1920 u117 117),(R Z5530 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2868,(R Z6548 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z270,(R (R Z4174 u84 84) u117 117),Z7541,Z270⟩,⟨Z1210,(R Z5065 u84 84),Z1210,Z1210⟩,⟨Z2058,(R Z5659 u117 117),Z2058,Z2058⟩,⟨(R u62 Z3191 62),(R (R Z6788 u16 16) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4394 u93 93),(R Z7823 u108 108),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1555,(R Z5192 u84 84),Z1555,Z1555⟩,⟨Z2417,Z5846,Z2417,Z2417⟩,⟨Z3385,(R (R Z6932 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),Z4632,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1743 106),(R Z5425 u93 93),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2635 u52 52),Z6248,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3594,Z7176,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R (R Z7438 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z1098 u30 30),(R (R Z4822 u93 93) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1949,(R Z5567 u93 93),Z1949,Z1949⟩,⟨(R u57 Z2938 57),Z6636,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4224,(R Z7588 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5101 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),Z5696,(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122)⟩,⟨Z3230,Z6813,Z3230,Z3230⟩⟩,⟨⟨(R u107 Z538 107),Z4423,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1586,(R Z5234 u93 93),Z1586,Z1586⟩,⟨Z2443,(R (R Z5972 u16 16) u80 80),Z2443,Z2443⟩,⟨Z3446,Z6954,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),Z4670,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z5448,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6316 u16 16) u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3645,Z7240,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,(R (R Z7469 u16 16) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R Z4845 u117 117),Z1129,Z1129⟩,⟨Z1977,Z5593,Z1977,Z1977⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u122 122),Z6719,(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R u121 (R Z2964 u105 105) 121) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z4319,(R (R Z7648 u28 28) u108 108),(R u71 Z331 71)⟩,⟨Z1375,(R Z5127 u84 84),Z1375,Z1375⟩,⟨(R (R Z2265 u42 42) u43 43),Z5736,(R (R Z2265 u42 42) u43 43),(R (R Z2265 u42 42) u43 43)⟩,⟨(R u126 Z3294 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4472,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1634,Z5261,Z1634,Z1634⟩,⟨(R Z2504 u80 80),Z6047,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3509,Z7040,Z3509,Z3509⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4704,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,Z5486,Z1825,Z1825⟩,⟨Z2735,Z6400,Z2735,Z2735⟩,⟨Z3735,(R (R Z7302 u16 16) u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,Z7340,(R u1 Z14 1)⟩,⟨Z973,(R Z4766 u84 84),Z973,Z973⟩,⟨Z1876,(R Z5514 u93 93),Z1876,Z1876⟩,⟨Z2825,Z6484,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4144 u84 84),Z7515,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z4892,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6765,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4364,(R (R Z7750 u28 28) u108 108),(R u1 Z398 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5171 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),(R Z5828 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,Z6903,Z3351,Z3351⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4535,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1692 65),Z5302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6188,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3564,Z7110,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R (R Z7411 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4806,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1924,(R Z5536 u93 93),Z1924,Z1924⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6572,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4184 u84 84),(R Z7548 u108 108),(R Z294 u78 78)⟩,⟨(R u120 Z1223 120),(R (R Z5069 u84 84) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2067,Z5681,Z2067,Z2067⟩,⟨(R u126 Z3198 126),Z6795,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4403 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1560,Z5215,Z1560,Z1560⟩,⟨Z2429,Z5855,Z2429,Z2429⟩,⟨Z3422,(R (R Z6937 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z811,Z4644,Z811,Z811⟩,⟨Z1750,(R Z5430 u93 93),Z1750,Z1750⟩,⟨(R u116 Z2642 116),Z6264,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3609,(R (R Z7193 u16 16) u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R (R (R Z7446 u16 16) u28 28) u80 80),(R u65 Z65 65)⟩,⟨Z1105,Z4827,Z1105,Z1105⟩,⟨Z1955,(R (R Z5573 u93 93) u117 117),Z1955,Z1955⟩,⟨(R u57 Z2942 57),(R Z6660 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4234,(R (R Z7593 u28 28) u108 108),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5108 u84 84) u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),(R Z5703 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3234 u64 64),Z6824,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z550,Z4444,Z550,Z550⟩,⟨Z1598,Z5241,Z1598,Z1598⟩,⟨Z2454,Z5988,Z2454,Z2454⟩,⟨Z3455,Z6975,Z3455,Z3455⟩⟩,⟨⟨Z864,Z4675,Z864,Z864⟩,⟨Z1792,Z5453,Z1792,Z1792⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6332 u16 16) u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3656,(R Z7268 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4030,(R (R Z7476 u16 16) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z4852,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z5600,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6725,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4325,(R Z7696 u28 28),(R u7 Z335 7)⟩,⟨Z1386,(R Z5133 u84 84),Z1386,Z1386⟩,⟨Z2313,Z5741,Z2313,Z2313⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6856,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u14 Z602 14),Z4488,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1643,Z5266,Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z6068,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R (R Z7070 u16 16) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4716 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R Z5490 u117 117),Z1833,Z1833⟩,⟨Z2743,Z6416,Z2743,Z2743⟩,⟨Z3754,Z7309,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z7356 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z4772,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1893,(R Z5519 u93 93),Z1893,Z1893⟩,⟨Z2842,Z6508,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4159 u84 84),(R Z7522 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R Z4899 u117 117),Z1193,Z1193⟩,⟨Z2032,Z5642,Z2032,Z2032⟩,⟨Z3124,(R (R Z6779 u16 16) u80 80),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z418 65),(R Z4372 u93 93),(R (R Z7765 u28 28) u108 108),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R Z5177 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z5834 u117 117),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3357,Z6919,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),Z4546,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5308 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),Z6208,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3570,Z7147,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R (R Z7417 u16 16) u80 80),Z35⟩,⟨Z1082,Z4812,Z1082,Z1082⟩,⟨Z1928,(R Z5541 u93 93),Z1928,Z1928⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6588 u108 108),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4199 u93 93),(R Z7568 u28 28),(R Z298 u78 78)⟩,⟨Z1235,(R Z5090 u84 84),Z1235,Z1235⟩,⟨(R u120 Z2072 120),Z5686,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3203 126),Z6799,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4408 u93 93) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1565,Z5221,Z1565,Z1565⟩,⟨(R u107 Z2433 107),Z5862,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3428,(R (R (R Z6942 u16 16) u80 80) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z828 1),Z4650,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u106 Z1756 106),Z5436,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u116 Z2647 116),Z6284,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3615,(R Z7205 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R (R (R Z7450 u16 16) u28 28) u80 80),(R u65 Z69 65)⟩,⟨Z1119,(R Z4834 u117 117),Z1119,Z1119⟩,⟨Z1965,(R Z5579 u93 93),Z1965,Z1965⟩,⟨(R u57 Z2947 57),Z6680,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4240 u117 117),(R Z7608 u108 108),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R (R Z5113 u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),Z5726,(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨Z3258,Z6833,Z3258,Z3258⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4450,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1603 u93 93),Z5250,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6004,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3491,(R Z6994 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u26 Z878 26),Z4687,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u107 Z1805 107),Z5459,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2706 116),Z6352,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3672,(R Z7283 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z161,(R Z4122 u84 84),Z7489,Z161⟩,⟨(R u7 Z1146 7),Z4876,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z5604 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),Z6736,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4340,(R Z7714 u108 108),(R u7 Z341 7)⟩,⟨Z1391,(R Z5140 u84 84),Z1391,Z1391⟩,⟨Z2320,(R Z5748 u117 117),Z2320,Z2320⟩,⟨Z3318,Z6864,Z3318,Z3318⟩⟩,⟨⟨Z615,Z4495,Z615,Z615⟩,⟨(R Z1655 u80 80),Z5287,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2535 121),Z6084,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,(R (R Z7075 u16 16) u80 80),Z3525,Z3525⟩⟩,⟨⟨Z938,Z4731,Z938,Z938⟩,⟨(R u116 Z1847 116),(R Z5495 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2777 62),Z6432,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3762,Z7321,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7364,(R u65 Z22 65)⟩,⟨Z1032,Z4779,Z1032,Z1032⟩,⟨Z1898,(R Z5525 u93 93),Z1898,Z1898⟩,⟨(R u120 Z2856 120),Z6524,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z247,(R Z4167 u84 84),(R (R Z7527 u28 28) u108 108),Z247⟩,⟨(R Z1205 u56 56),(R (R Z5059 u84 84) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2052,Z5652,Z2052,Z2052⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4380 u93 93),Z7803,(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R (R Z5183 u84 84) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z5841,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3378,Z6923,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),Z4624,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R Z5419 u93 93),Z1724,Z1724⟩,⟨Z2613,Z6232,Z2613,Z2613⟩,⟨Z3579,Z7160,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R (R Z7428 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1089,(R Z4818 u93 93),Z1089,Z1089⟩,⟨Z1937,(R (R Z5562 u93 93) u117 117),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6612,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4206,Z7580,(R u7 Z306 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5096 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2078,Z5691,Z2078,Z2078⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6807,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z525,(R Z4416 u93 93),Z525,Z525⟩,⟨Z1578,(R Z5228 u93 93),Z1578,Z1578⟩,⟨(R u107 Z2438 107),Z5956,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3437,(R Z6949 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z845 65),(R Z4659 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨Z2656,(R (R Z6304 u16 16) u80 80),Z2656,Z2656⟩,⟨Z3620,(R Z7228 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z4002,(R (R Z7461 u16 16) u80 80),Z88⟩,⟨Z1125,Z4841,Z1125,Z1125⟩,⟨Z1973,(R Z5586 u93 93),Z1973,Z1973⟩,⟨(R u121 Z2957 121),Z6708,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4252,(R Z7633 u28 28),(R u71 Z327 71)⟩,⟨Z1370,(R Z5119 u84 84),Z1370,Z1370⟩,⟨Z2259,Z5731,Z2259,Z2259⟩,⟨Z3263,(R Z6840 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z580,Z4462,Z580,Z580⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5254 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6028,Z2488,Z2488⟩,⟨Z3501,Z7010,Z3501,Z3501⟩⟩,⟨⟨Z887,(R Z4696 u117 117),Z887,Z887⟩,⟨Z1819,Z5481,Z1819,Z1819⟩,⟨Z2723,Z6376,Z2723,Z2723⟩,⟨Z3690,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4134 u84 84) u93 93),Z7495,Z166⟩,⟨(R u71 Z1161 71),Z4882,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z5626,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z6749 u16 16) u80 80),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4346,(R Z7735 u28 28),(R u71 Z364 71)⟩,⟨Z1427,(R (R Z5144 u84 84) u117 117),Z1427,Z1427⟩,⟨(R Z2344 u105 105),Z5818,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3323,Z6871,Z3323,Z3323⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4510,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1659,Z5292,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R (R Z6112 u16 16) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3533,(R (R Z7081 u16 16) u80 80),Z3533,Z3533⟩⟩,⟨⟨Z958,(R (R Z4754 u84 84) u93 93),Z958,Z958⟩,⟨(R u116 Z1854 116),Z5501,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2790 62),Z6452,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3778,Z7332,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,Z7337,(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z4762 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1866 u108 108),(R Z5509 u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2815 126),Z6472,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4141 u84 84),(R Z7512 u28 28),(R Z191 u84 84)⟩,⟨(R u71 Z1171 71),Z4888,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z5632,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z6759,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4355 u117 117),(R Z7743 u28 28),Z387⟩,⟨(R Z1443 u90 90),(R Z5167 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 Z2351 62),(R Z5824 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,Z6888,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4531,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u1 Z1677 1),Z5298,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z6176 u16 16) u80 80),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3550,Z7101,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R (R (R Z7401 u16 16) u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),Z4801,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),(R Z5531 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2869,(R Z6552 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z285,(R (R Z4175 u84 84) u117 117),(R Z7542 u108 108),Z285⟩,⟨(R u120 Z1212 120),(R Z5066 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2059 120),Z5661,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R (R Z6789 u16 16) u80 80) u108 108),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4396 u93 93),(R Z7827 u108 108),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1556,Z5210,Z1556,Z1556⟩,⟨Z2425,(R Z5848 u117 117),Z2425,Z2425⟩,⟨Z3386,(R (R Z6933 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),(R Z4635 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5426 u93 93),Z1744,Z1744⟩,⟨(R Z2637 u52 52),Z6252,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3595,(R Z7178 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R (R Z7440 u16 16) u80 80) u108 108),(R u65 Z62 65)⟩,⟨(R Z1101 u30 30),(R Z4824 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1950,(R (R Z5568 u93 93) u117 117),Z1950,Z1950⟩,⟨(R u57 Z2939 57),Z6644,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R Z7589 u28 28),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5103 u84 84) u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),Z5697,(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122)⟩,⟨Z3231,(R Z6814 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z540,Z4439,Z540,Z540⟩,⟨Z1588,Z5235,Z1588,Z1588⟩,⟨(R u107 Z2444 107),Z5976,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3451,Z6958,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),Z4671,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u43 43),Z5449,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2694 116),(R (R Z6320 u16 16) u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3647,Z7242,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4023,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),Z4847,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5594 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6720,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),Z4320,(R Z7690 u28 28),(R u71 Z332 71)⟩,⟨Z1379,(R Z5130 u84 84),Z1379,Z1379⟩,⟨Z2295,Z5737,Z2295,Z2295⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6847 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4482,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1637,Z5262,Z1637,Z1637⟩,⟨(R (R Z2505 u80 80) u108 108),Z6048,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3512,(R (R Z7053 u16 16) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R Z913 u84 84),Z4706,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,Z5487,Z1827,Z1827⟩,⟨Z2738,Z6404,Z2738,Z2738⟩,⟨Z3738,(R (R (R Z7303 u16 16) u80 80) u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z7345,(R u1 Z15 1)⟩,⟨Z976,(R Z4767 u84 84),Z976,Z976⟩,⟨Z1879,(R Z5515 u93 93),Z1879,Z1879⟩,⟨Z2836,Z6492,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4146 u84 84),Z7516,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1177,Z4893,Z1177,Z1177⟩,⟨Z2024,Z5637,Z2024,Z2024⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6766,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4368,(R Z7754 u28 28),(R u1 Z404 1)⟩,⟨Z1459,(R Z5172 u84 84),Z1459,Z1459⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5830,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4536,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u65 Z1695 65),(R Z5303 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2589 116),Z6192,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3566,Z7120,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R (R Z7412 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1076,Z4807,Z1076,Z1076⟩,⟨Z1925,(R Z5537 u93 93),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6576,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4187 u84 84),Z7552,(R Z295 u78 78)⟩,⟨(R u120 Z1224 120),(R Z5071 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2068 120),Z5682,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3199 126),(R Z6796 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z493,(R Z4404 u93 93),Z493,Z493⟩,⟨Z1562,Z5216,Z1562,Z1562⟩,⟨Z2430,Z5856,Z2430,Z2430⟩,⟨Z3424,(R (R Z6939 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),Z4646,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1752 106),Z5431,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 Z2643 116),Z6268,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3610,(R (R Z7196 u16 16) u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3918 u93 93),(R (R (R Z7447 u16 16) u28 28) u80 80),(R u65 Z66 65)⟩,⟨Z1108,Z4830,Z1108,Z1108⟩,⟨Z1957,(R Z5575 u93 93),Z1957,Z1957⟩,⟨(R u57 Z2944 57),Z6664,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4236,(R Z7596 u28 28),(R u71 Z319 71)⟩,⟨Z1341,(R (R Z5109 u84 84) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2233 107),(R Z5704 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3235 u64 64),(R Z6829 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z555,Z4446,Z555,Z555⟩,⟨(R Z1600 u93 93),(R Z5243 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2455,(R Z5992 u28 28),Z2455,Z2455⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩,⟨⟨(R u26 Z866 26),(R Z4679 u117 117),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u107 Z1793 107),Z5456,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2700 116),(R (R (R Z6336 u16 16) u80 80) u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3663,Z7272,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z4042,(R (R Z7478 u16 16) u80 80),Z141⟩,⟨(R u7 Z1141 7),Z4853,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z5601,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z6726,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4326,Z7697,(R u7 Z337 7)⟩,⟨Z1388,(R (R Z5134 u84 84) u117 117),Z1388,Z1388⟩,⟨Z2316,Z5742,Z2316,Z2316⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6857,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u14 Z603 14),Z4490,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1650,Z5267,Z1650,Z1650⟩,⟨(R u57 Z2512 57),Z6072,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R (R Z7071 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z917,(R Z4719 u117 117),Z917,Z917⟩,⟨Z1836,Z5492,Z1836,Z1836⟩,⟨Z2744,Z6420,Z2744,Z2744⟩,⟨Z3756,(R Z7310 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R Z7357 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4773,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1894,(R Z5520 u93 93),Z1894,Z1894⟩,⟨(R Z2848 u56 56),Z6512,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4160 u84 84),(R Z7524 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1196,(R Z4900 u117 117),Z1196,Z1196⟩,⟨Z2041,Z5645,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6780 u16 16) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4376 u93 93),Z7798,(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R (R Z5179 u84 84) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2382 126),Z5837,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),Z4547,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1706 u105 105),(R Z5309 u117 117),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u116 Z2602 116),Z6212,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3572,Z7151,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R (R Z7418 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1083,(R Z4813 u93 93),Z1083,Z1083⟩,⟨Z1931,(R Z5559 u93 93),Z1931,Z1931⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6592,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4200 u93 93),Z7570,(R u7 Z302 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5091 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u120 Z2073 120),Z5687,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3207 126),Z6800,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4413 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1566,(R Z5223 u93 93),Z1566,Z1566⟩,⟨(R u107 Z2434 107),(R Z5864 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3430,Z6946,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z830 1),Z4654,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1757,Z5437,Z1757,Z1757⟩,⟨(R u116 Z2649 116),Z6292,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3616,Z7219,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R (R Z7455 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1121,Z4836,Z1121,Z1121⟩,⟨Z1968,(R Z5580 u93 93),Z1968,Z1968⟩,⟨(R (R u57 Z2948 57) u58 58),Z6688,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z4247,(R Z7614 u108 108),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z5114 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),Z5727,(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨Z3259,Z6834,Z3259,Z3259⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4452,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1604,Z5251,Z1604,Z1604⟩,⟨(R (R Z2478 u16 16) u64 64),Z6008,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3495,(R Z6995 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u26 Z879 26),Z4688,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u107 Z1808 107),(R Z5460 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6360,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3675,(R (R Z7293 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z162,(R Z4123 u84 84),(R Z7491 u28 28),Z162⟩,⟨(R u7 Z1148 7),Z4877,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z5606,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4342,(R Z7719 u108 108),(R u7 Z344 7)⟩,⟨Z1392,(R Z5141 u84 84),Z1392,Z1392⟩,⟨Z2325,(R Z5749 u117 117),Z2325,Z2325⟩,⟨Z3319,(R Z6865 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4500 u117 117),Z625,Z625⟩,⟨(R Z1656 u80 80),(R Z5288 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2541 121),Z6092,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,(R (R Z7076 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z940,Z4732,Z940,Z940⟩,⟨Z1848,Z5497,Z1848,Z1848⟩,⟨(R u62 Z2780 62),(R Z6436 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3763,(R Z7322 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,Z7377,(R u65 Z23 65)⟩,⟨Z1044,(R Z4780 u117 117),Z1044,Z1044⟩,⟨Z1899,(R Z5526 u93 93),Z1899,Z1899⟩,⟨(R u120 Z2857 120),Z6532,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z259,(R Z4168 u84 84),(R Z7530 u28 28),Z259⟩,⟨(R Z1206 u56 56),(R Z5060 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2053 u56 56),Z5655,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6785 u16 16) u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4390 u93 93),(R Z7808 u108 108),(R Z436 u105 105)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5185 u84 84),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2401,Z5842,Z2401,Z2401⟩,⟨Z3380,Z6926,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),Z4628,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R Z5420 u93 93),Z1735,Z1735⟩,⟨Z2632,(R (R Z6236 u16 16) u80 80),Z2632,Z2632⟩,⟨Z3589,Z7162,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R (R (R Z7430 u16 16) u80 80) u108 108),(R u1 Z41 1)⟩,⟨Z1092,(R Z4819 u93 93),Z1092,Z1092⟩,⟨Z1940,(R Z5564 u93 93),Z1940,Z1940⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6620,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4207,Z7581,(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),(R Z5097 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z5692,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3211,(R Z6808 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z526 107),(R Z4419 u93 93),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1579,(R Z5229 u93 93),Z1579,Z1579⟩,⟨(R u107 Z2439 107),Z5960,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3441,Z6950,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z847 65),Z4666,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z5443,Z1768,Z1768⟩,⟨Z2658,(R (R Z6308 u16 16) u80 80),Z2658,Z2658⟩,⟨Z3633,Z7230,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R (R Z7462 u16 16) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,Z4842,Z1126,Z1126⟩,⟨Z1974,Z5587,Z1974,Z1974⟩,⟨(R u121 Z2958 121),Z6715,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4313 u93 93),Z7635,(R u71 Z328 71)⟩,⟨Z1372,(R Z5121 u84 84),Z1372,Z1372⟩,⟨Z2260,Z5732,Z2260,Z2260⟩,⟨(R u126 Z3291 126),(R Z6841 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z586,Z4464,Z586,Z586⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5256,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),Z6036,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3503,Z7016,Z3503,Z3503⟩⟩,⟨⟨Z897,Z4701,Z897,Z897⟩,⟨Z1820,Z5482,Z1820,Z1820⟩,⟨Z2725,Z6380,Z2725,Z2725⟩,⟨Z3696,(R (R Z7298 u16 16) u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4135 u84 84) u93 93),(R Z7497 u108 108),Z185⟩,⟨(R u71 Z1163 71),Z4883,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z5627,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3057 121),Z6751,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4347,(R Z7736 u28 28),(R u71 Z366 71)⟩,⟨Z1430,(R Z5146 u84 84),Z1430,Z1430⟩,⟨Z2345,(R Z5819 u117 117),Z2345,Z2345⟩,⟨Z3325,Z6873,Z3325,Z3325⟩⟩,⟨⟨(R Z651 u93 93),Z4512,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),Z5293,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),Z6140,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3534,Z7090,Z3534,Z3534⟩⟩,⟨⟨Z961,(R Z4756 u84 84),Z961,Z961⟩,⟨(R u116 Z1856 116),Z5502,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u62 Z2792 62),(R Z6456 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3780,(R Z7333 u28 28),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40696 ok40696)
