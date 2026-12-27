import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28205 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119855827943514) (lf 90117) (lf 90117)) (node (lf 3288719403) (lf 981901273039798312) (lf 3288719403) (lf 3288719403)) (node (lf 48933972287513) (lf 1053958868151484500) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 1044942876830105638) (lf 3383707) (lf 3383707))) (node (node (lf 1302673) (lf 1053942375476805656) (lf 1302673) (lf 1302673)) (node (lf 7010591510958326464662) (lf 128654404042828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 16443375696) (lf 15504007363) (lf 15504007363)) (lf 3473749)) (node (node (lf 100065692762246) (lf 131951865233448) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161600707) (lf 1116992771199893558) (lf 14161600707) (lf 14161600707)) (node (lf 131957302050988) (lf 12349341728) (lf 131957302050988) (lf 131957302050988)) (lf 9059893259)) (node (node (lf 3422871587) (lf 131951865233494) (lf 3422871587) (lf 3422871587)) (node (lf 14027448523) (lf 6711509064) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 15570960464) (lf 2023603) (lf 2023603)) (lf 100062269456395))) (node (node (node (lf 1597579) (lf 1080992560946429963) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 1117012562409111592) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 119853479051350) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522841) (lf 972888582535184458) (lf 3522841) (lf 3522841))) (node (node (lf 5435957261) (lf 119852807815192) (lf 5435957261) (lf 5435957261)) (node (lf 12013887643) (lf 139649520484438) (lf 12013887643) (lf 12013887643)) (node (lf 13208400242012121219110) (lf 134702523777060) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795)) (node (node (lf 14698143899) (lf 105565331357750) (lf 14698143899) (lf 14698143899)) (node (lf 1630279) (lf 128655746220104) (lf 1630279) (lf 1630279)) (node (lf 140203907735759) (lf 108862791794726) (lf 140203907735759) (lf 140203907735759)) (lf 136348770959384)) (node (node (lf 11544076450) (lf 1144046257217454192) (lf 11544076450) (lf 11544076450)) (node (lf 131955422773392) (lf 126450683002952) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986798647) (lf 936849886958714892) (lf 7986798647) (lf 7986798647)) (lf 116561118584916))) (node (node (node (lf 13221798021) (lf 126454307012632) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475564880044) (lf 981884785868357686) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12913148743045081579550) (lf 1144046255204073558) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326251)) (node (node (lf 10134659219) (lf 1117009263874179096) (lf 10134659219) (lf 10134659219)) (node (lf 106115691372719) (lf 105565330669622) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076843046387410583718) (lf 90169885884436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211631)) (node (node (lf 6375612447) (lf 131954281513072) (lf 6375612447) (lf 6375612447)) (node (lf 1477229061658452038) (lf 1053958873923010644) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 62129856716849) (lf 12752191550) (lf 62129856716849) (lf 62129856716849)) (lf 9060286504)) (node (node (lf 8486322024707295297670) (lf 100060390408232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531272257522515988) (lf 1144040757645852744) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136904835801273) (lf 7674737328758622568468) (lf 136904835801273) (lf 136904835801273)) (lf 9060401224))) (node (node (node (lf 1400971) (lf 100067101294616) (lf 1400971) (lf 1400971)) (node (lf 169328146415636) (lf 139650863038590) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832836769) (lf 1144042956669141092) (lf 14832836769) (lf 14832836769)) (lf 3547567)) (node (node (lf 117108525670547) (lf 1117019159478976536) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288670369) (lf 1116992771199664182) (lf 106115288670369) (lf 106115288670369)) (node (lf 13355938164155175485482) (lf 96767089967126) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3375481)) (node (node (lf 1318945) (lf 126454307012684) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 1144034165005467738) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919390896) (lf 114362363281476) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 119858310889483)) (node (node (lf 8633859947400709554314) (lf 116553870278696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232775720983) (lf 131948912230476) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388927) (lf 1044942876024799258) (lf 140204310388927) (lf 140204310388927)) (lf 128649974611979)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450683117579) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 1117009263874179112) (lf 3154468903) (lf 3154468903)) (node (lf 16644776148) (lf 8486484175180238897236) (lf 16644776148) (lf 16644776148)) (node (lf 3211535) (lf 882809992917844030) (lf 3211535) (lf 3211535))) (node (node (lf 1433739) (lf 116561118134296) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651826838) (lf 981901278542774356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 55531981545509) (lf 1103466580496564236) (lf 55531981545509) (lf 55531981545509)) (lf 3408215)) (node (node (lf 48929945346069) (lf 12886311068) (lf 48929945346069) (lf 48929945346069)) (node (lf 8338874188302428700867) (lf 8855491097756464660534) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826572574823) (lf 118757993938976) (lf 69826572574823) (lf 69826572574823)) (lf 10470121496)) (node (node (lf 12013838499) (lf 1053962170041974874) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 136347495530568) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 130856380121176) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1053942375476805643))) (node (node (node (lf 7158066364012550996100) (lf 1144046255808168048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 136347495727144) (lf 1450033) (lf 1450033)) (node (lf 999920078253801626) (lf 1117012562409111638) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211553) (lf 7969885260326791331908) (lf 3211553) (lf 3211553))) (node (node (lf 10805715085) (lf 139646433034264) (lf 10805715085) (lf 10805715085)) (node (lf 11946770586) (lf 1117012565899018330) (lf 11946770586) (lf 11946770586)) (node (lf 128108608643239) (lf 81373255860236) (lf 128108608643239) (lf 128108608643239)) (lf 3457381)) (node (node (lf 88521223397517) (lf 100066027814966) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 116561118134348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411994799) (lf 12349423658) (lf 131407411994799) (lf 131407411994799)) (lf 12886179851)) (node (node (lf 1368103) (lf 11543314472) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 139646433149000) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 828752501322055700) (lf 16712130743) (lf 16712130743)) (lf 12885721099))) (node (node (node (lf 319495) (lf 139648446742552) (lf 319495) (lf 319495)) (node (lf 1080969475564863632) (lf 1116992774689718326) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14967070879) (lf 1117012562409193562) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 10403111059) (lf 126450683002904) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117023) (lf 105565330898998) (lf 140200686117023) (lf 140200686117023)) (node (lf 136355549880550) (lf 104463537258516) (lf 136355549880550) (lf 136355549880550)) (lf 3375473)) (node (node (lf 6375858207) (lf 116558702215240) (lf 6375858207) (lf 6375858207)) (node (lf 50032947060803) (lf 119859653066838) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192107241) (lf 13960151120) (lf 132507192107241) (lf 132507192107241)) (lf 119856096297000)) (node (node (lf 1400875) (lf 12885491752) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 1117024657037197384) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121530463204868280) (lf 7674755343157132083220) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 6711476235))) (node (node (node (lf 9887797105876965343236) (lf 116559775957016) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424633159703) (lf 119858310889544) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060556402848) (lf 9150639029324633423974) (lf 122060556402848) (lf 122060556402848)) (lf 3408201)) (node (node (lf 116558702747794) (lf 1144050653250650136) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115221553312) (lf 1116992771199696950) (lf 106115221553312) (lf 106115221553312)) (node (lf 130307900137643) (lf 114359276273686) (lf 130307900137643) (lf 130307900137643)) (lf 3473785)) (node (node (lf 106113677910173) (lf 139648446742604) (lf 106113677910173) (lf 106113677910173)) (node (lf 1495239061920104460) (lf 139650862661732) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 130855037943876) (lf 974931) (lf 974931)) (lf 131952938975243)) (node (node (lf 95119232770189) (lf 128649974579240) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 128649974808652) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271870) (lf 882806693040783396) (lf 140204243271870) (lf 140204243271870)) (lf 981901276328181844)))) (node (node (node (node (lf 1335429) (lf 136347495727115) (lf 1335429) (lf 1335429)) (node (lf 7449600047) (lf 126450683002920) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275530) (lf 1053958868151599188) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326223) (lf 972885284000301124) (lf 3326223) (lf 3326223))) (node (node (lf 1695879) (lf 126456722931736) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 1080980470345105492) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603336999258325028) (lf 1103486372243030036) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359067)) (node (node (lf 1269787) (lf 11544002646) (lf 1269787) (lf 1269787)) (node (lf 42336097181701) (lf 9372026953419035902006) (lf 42336097181701) (lf 42336097181701)) (node (lf 110621361578709332299202606) (lf 107763145932836) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 116557292929048)) (node (node (lf 15235080355) (lf 131951865233508) (lf 15235080355) (lf 15235080355)) (node (lf 16040714439) (lf 116554944118856) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079)) (lf 1116992771199516683))) (node (node (node (lf 4630618117) (lf 100066027552792) (lf 4630618117) (lf 4630618117)) (node (lf 106114751783085) (lf 1144042956669141032) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853149) (lf 131948912345174) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 1044953873959813188) (lf 3211559) (lf 3211559))) (node (node (lf 14027071633) (lf 6711509016) (lf 14027071633) (lf 14027071633)) (node (lf 1432179319744348190) (lf 131952938975332) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 135805324288167) (lf 107761535320076) (lf 135805324288167) (lf 135805324288167)) (lf 3408231)) (node (node (lf 88521223348365) (lf 12886179912) (lf 88521223348365) (lf 88521223348365)) (node (lf 126457663250566) (lf 128655746220108) (lf 126457663250566) (lf 126457663250566)) (node (lf 140203773452463) (lf 12349472816) (lf 140203773452463) (lf 140203773452463)) (lf 116558702215179)) (node (node (lf 88859811120685952352403462) (lf 119858310889512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916691) (lf 1144034160575987784) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 936849887495585812) (lf 2039929) (lf 2039929)) (lf 131954281152523))) (node (node (node (lf 1630343) (lf 5100601368) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 116561118855252) (lf 12282388643) (lf 12282388643)) (node (lf 1144036915530023070) (lf 9371999951612480929882) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3359031)) (node (node (lf 14161240211) (lf 119853479051288) (lf 14161240211) (lf 14161240211)) (node (lf 17114325167) (lf 100060658991158) (lf 17114325167) (lf 17114325167)) (node (lf 136355549880550) (lf 114359142055956) (lf 136355549880550) (lf 136355549880550)) (lf 3482023)) (node (node (lf 14966595743) (lf 126454307012680) (lf 14966595743) (lf 14966595743)) (node (lf 981897982089117834) (lf 131954281152598) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192074417) (lf 15973417070) (lf 132507192074417) (lf 132507192074417)) (lf 12886310923)) (node (node (lf 11745468587) (lf 119859653066792) (lf 11745468587) (lf 11745468587)) (node (lf 119311307415701) (lf 1053958868151468108) (lf 119311307415701) (lf 119311307415701)) (node (lf 16376496348) (lf 882806692101259286) (lf 16376496348) (lf 16376496348)) (lf 131948912115723))) (node (node (node (lf 6346382602072256233604) (lf 126455380754456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091763) (lf 131952938975304) (lf 105015777091763) (lf 105015777091763)) (node (lf 1859683) (lf 9372063010803357253738) (lf 1859683) (lf 1859683)) (lf 3391821)) (node (node (lf 1237015) (lf 10469572648) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 100062269718582) (lf 5033746499) (lf 5033746499)) (node (lf 1071986469458690250) (lf 107762474844186) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3219847)) (node (node (lf 10805813393) (lf 1035944472997576788) (lf 10805813393) (lf 10805813393)) (node (lf 5436465223) (lf 1144040762075234406) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 122059079008326) (lf 679987) (lf 679987)) (lf 139649520484363)) (node (node (lf 130304007577765) (lf 116553870311464) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 1117019159478976588) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 1071957877390688292) (lf 3195139) (lf 3195139)) (lf 119855827861590)))) (node (node (node (node (lf 1335431) (lf 1080990361923141643) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 139646433148968) (lf 16040468655) (lf 16040468655)) (node (lf 12765570287405265141786) (lf 9150639019429028773972) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 972886383511928902) (lf 3211543) (lf 3211543))) (node (node (lf 7600842271574581133446) (lf 139650862661656) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 11543543894) (lf 16644571321) (lf 16644571321)) (node (lf 56631493189671) (lf 1103512760522489876) (lf 56631493189671) (lf 56631493189671)) (lf 3490139)) (node (node (lf 120407194837147) (lf 128654404452458) (lf 120407194837147) (lf 120407194837147)) (node (lf 116561454579844) (lf 12885606472) (lf 116561454579844) (lf 116561454579844)) (node (lf 132507192090831) (lf 122056797306916) (lf 132507192090831) (lf 132507192090831)) (lf 126452897726488)) (node (node (lf 1351717) (lf 1080992563899269226) (lf 1351717) (lf 1351717)) (node (lf 62127843418185) (lf 1117009263874179144) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 828752500785184780) (lf 8523800679) (lf 8523800679)) (lf 12886040648))) (node (node (node (lf 11074117765) (lf 116558702215192) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 100067101442102) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826911) (lf 1117019159478976598) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 1044953874094030918) (lf 3457321) (lf 3457321))) (node (node (lf 1812111379) (lf 116554004594712) (lf 1812111379) (lf 1812111379)) (node (lf 12953575607) (lf 1117021361992040554) (lf 12953575607) (lf 12953575607)) (node (lf 131407143297191) (lf 15570403340) (lf 131407143297191) (lf 131407143297191)) (lf 3391851)) (node (node (lf 990878240020267148) (lf 119859653607514) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852103) (lf 116561118150740) (lf 48933703852103) (lf 48933703852103)) (node (lf 9372026984762365821102) (lf 114361021104176) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 10469801995)) (node (node (lf 819750800901554310) (lf 131952938975272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1744981) (lf 136347495727176) (lf 1744981) (lf 1744981)) (node (lf 25233924184) (lf 7453367392674450538516) (lf 25233924184) (lf 25233924184)) (lf 5100863495))) (node (node (node (lf 352267) (lf 128649974317080) (lf 352267) (lf 352267)) (node (lf 417829) (lf 126456723505254) (lf 417829) (lf 417829)) (node (lf 14967054545) (lf 1080990361923141732) (lf 14967054545) (lf 14967054545)) (lf 3211583)) (node (node (lf 1677893637) (lf 128649974808600) (lf 1677893637) (lf 1677893637)) (node (lf 9371810785588483047582) (lf 100062269603894) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1630363545429098570) (lf 130851816718356) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473779)) (node (node (lf 12819095703) (lf 139648446742600) (lf 12819095703) (lf 12819095703)) (node (lf 8634058124478159274122) (lf 1035947773948379226) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057660081) (lf 15570812990) (lf 132507057660081) (lf 132507057660081)) (lf 11543347211)) (node (node (lf 15772000427) (lf 131954281152552) (lf 15772000427) (lf 15772000427)) (node (lf 9002984002601856041108) (lf 119852807929932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884563640382) (lf 7969876227838769135638) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 139646433034251))) (node (node (node (lf 774704907278172292) (lf 139649520484376) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091735) (lf 11543429196) (lf 105015777091735) (lf 105015777091735)) (node (lf 6778806307) (lf 16443031590) (lf 6778806307) (lf 6778806307)) (lf 3342673)) (node (node (lf 84023517438318590189256710) (lf 119857237147688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624713411) (lf 981884781036519478) (lf 13624713411) (lf 13624713411)) (node (lf 1071985919098699946) (lf 15570518042) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408255)) (node (node (lf 1335331) (lf 1144030864054665300) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 1144046259633373296) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 118760812511306) (lf 2007251) (lf 2007251)) (lf 100060390408203)) (node (node (lf 1062946280693907620) (lf 131948912148520) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882121) (lf 1117024657037197388) (lf 66526426882121) (lf 66526426882121)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251)) (lf 131950455947350))))) (node (node (node (node (node (lf 155659) (lf 119853479051275) (lf 155659) (lf 155659)) (node (lf 3288719399) (lf 116554944118824) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865689) (lf 1117009263874195540) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 1071984265803972646) (lf 3178765) (lf 3178765))) (node (node (lf 1433745) (lf 1116992771199516696) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925158) (lf 136350985551948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 16443441240) (lf 15504007331) (lf 15504007331)) (lf 3490133)) (node (node (lf 100066162565254) (lf 136349911810088) (lf 100066162565254) (lf 100066162565254)) (node (lf 15235342531) (lf 1144014369366769718) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 107762877497376) (lf 1957999) (lf 1957999)) (lf 9060401163)) (node (node (lf 6644097059) (lf 136349911810134) (lf 6644097059) (lf 6644097059)) (node (lf 14027448519) (lf 126450682921032) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 130855843250256) (lf 1859795) (lf 1859795)) (lf 1035927978913873974))) (node (node (node (lf 1335443) (lf 1117021358502264843) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 1144034160575987752) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 1035947767908483158) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 999917876880851032) (lf 3244315) (lf 3244315))) (node (node (lf 3288604689) (lf 6711476248) (lf 3288604689) (lf 3288604689)) (node (lf 12752142506) (lf 119858310971482) (lf 12752142506) (lf 12752142506)) (node (lf 13208400238163494748198) (lf 134705745002532) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375461)) (node (node (lf 14698111123) (lf 100066027700278) (lf 14698111123) (lf 14698111123)) (node (lf 47833655337027) (lf 131954281152584) (lf 47833655337027) (lf 47833655337027)) (node (lf 140203907735727) (lf 114360350015526) (lf 140203907735727) (lf 140203907735727)) (lf 139647037456408)) (node (node (lf 94569074278532) (lf 1144050655263965304) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 128649974693960) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 828744804740546580) (lf 7986667575) (lf 7986667575)) (lf 12885606411))) (node (node (node (lf 882795696851353733) (lf 128653330300952) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1080961229026328720) (lf 100067101671478) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12913288357382309134366) (lf 1144050653250650198) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3178801)) (node (node (lf 10403094675) (lf 1144030862041055256) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372703) (lf 954868686333313078) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266164902) (lf 91269397528596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391)) (node (node (lf 2080595991) (lf 136352328024184) (lf 2080595991) (lf 2080595991)) (node (lf 1477229061658452036) (lf 1080980471687282772) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 202317723713616) (lf 13154844740) (lf 202317723713616) (lf 202317723713616)) (lf 5100601351)) (node (node (lf 26940786663461) (lf 100061329932328) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544182333624451366932) (lf 1080992560946430024) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1121531563521933528) (lf 7969885233938512265236) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 5771952139))) (node (node (node (lf 1663115) (lf 12886310936) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 11543347272) (lf 1499191) (lf 1499191)) (node (lf 14832771233) (lf 1117024657037197412) (lf 14832771233) (lf 14832771233)) (lf 3227975)) (node (node (lf 117108525670533) (lf 1117021358502264856) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624272048) (lf 1144014369366540342) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407546245347) (lf 12349259798) (lf 131407546245347) (lf 131407546245347)) (lf 3408249)) (node (node (lf 1297054836638023696) (lf 128653330301004) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1495239061920104516) (lf 128655746220132) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1085498367650955440) (lf 118760409858116) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 11543543819)) (node (node (lf 97318390292645) (lf 5771952168) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 136347495612492) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310257855) (lf 1044943975536443418) (lf 140204310257855) (lf 140204310257855)) (lf 136348502523980)))) (node (node (node (node (lf 1106053) (lf 128649974808587) (lf 1106053) (lf 1106053)) (node (lf 7449468971) (lf 1144030862041055272) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 8634058127770183745620) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 127556101013566) (lf 3244303) (lf 3244303))) (node (node (lf 1695883) (lf 12885606424) (lf 1695883) (lf 1695883)) (node (lf 9076653868811560468630) (lf 116559776088148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 195719848542276) (lf 1103492968776024076) (lf 195719848542276) (lf 195719848542276)) (lf 3424599)) (node (node (lf 48930482233367) (lf 11544002632) (lf 48930482233367) (lf 48930482233367)) (node (lf 1613893) (lf 9150639002936354357302) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 122056528871456) (lf 69826438324327) (lf 69826438324327)) (lf 100064618266648)) (node (node (lf 15235063971) (lf 1117012564825276506) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 139646433067080) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 15571075166) (lf 2040053) (lf 2040053)) (lf 1053942377691824182))) (node (node (node (lf 1089541) (lf 1144050653250650123) (lf 1089541) (lf 1089541)) (node (lf 62125695688745) (lf 139646433263656) (lf 62125695688745) (lf 62125695688745)) (node (lf 990912328639266970) (lf 1144034160575987798) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244321) (lf 8191246189211708604484) (lf 3244321) (lf 3244321))) (node (node (lf 11879456909) (lf 116553870311448) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 1144034163663290458) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 82472767504396) (lf 131407277777095) (lf 131407277777095)) (lf 3506533)) (node (node (lf 121506840682651) (lf 100066027929654) (lf 121506840682651) (lf 121506840682651)) (node (lf 127007486173379) (lf 12885606476) (lf 127007486173379) (lf 127007486173379)) (node (lf 140203773485263) (lf 107763548586026) (lf 140203773485263) (lf 140203773485263)) (lf 10470088776)) (node (node (lf 56628540153895) (lf 11543347240) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839151123) (lf 119853479051336) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 828755799856988180) (lf 17114783975) (lf 17114783975)) (lf 126456722931723))) (node (node (node (lf 581639) (lf 11543052312) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1144014372453990454) (lf 1466419) (lf 1466419)) (node (lf 17114587343) (lf 1144034160576069722) (lf 17114587343) (lf 17114587343)) (lf 3473717)) (node (node (lf 12013723795) (lf 128649974693912) (lf 12013723795) (lf 12013723795)) (node (lf 12819292335) (lf 1053947878135644214) (lf 12819292335) (lf 12819292335)) (node (lf 136355549880550) (lf 107762072190996) (lf 136355549880550) (lf 136355549880550)) (lf 3408241)) (node (node (lf 10805829787) (lf 10469687368) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 12885721174) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192107217) (lf 14497022040) (lf 132507192107217) (lf 132507192107217)) (lf 131950724382760)) (node (node (lf 1342097980609806346) (lf 12885524520) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 119311307530389) (lf 1144046255204073544) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 7969930269934786052116) (lf 2007277) (lf 2007277)) (lf 9328951368))) (node (node (node (lf 86321394720901) (lf 11543429144) (lf 86321394720901) (lf 86321394720901)) (node (lf 11437512784544503578662) (lf 11543543880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060556337312) (lf 9150666050922397696102) (lf 122060556337312) (lf 122060556337312)) (lf 3457353)) (node (node (lf 116558232961156) (lf 11544002600) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 8043735279319965663286) (lf 1597507) (lf 1597507)) (node (lf 131407411962059) (lf 118757322850326) (lf 131407411962059) (lf 131407411962059)) (lf 3506553)) (node (node (lf 10805829789) (lf 116558702231636) (lf 10805829789) (lf 10805829789)) (node (lf 1495237412451287052) (lf 1053968769527660646) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 111063962566726) (lf 974899) (lf 974899)) (lf 136350985674872)) (node (node (lf 130303739125925) (lf 131948912115752) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426780905495) (lf 131948912345164) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204243140798) (lf 891813892295540772) (lf 140204243140798) (lf 140204243140798)) (lf 116554944118795)))) (node (node (node (node (lf 1597573) (lf 136348770959460) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 128649974693928) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275482) (lf 1080980466318475348) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178773) (lf 999906881764573252) (lf 3178773) (lf 3178773))) (node (node (lf 1433759) (lf 128655746220056) (lf 1433759) (lf 1433759)) (node (lf 136352328261814) (lf 1117009267364134996) (lf 136352328261814) (lf 136352328261814)) (node (lf 195719848296484) (lf 1103490770289606676) (lf 195719848296484) (lf 195719848296484)) (lf 3391835)) (node (node (lf 1270031589404983306) (lf 119858311430234) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 55531042054213) (lf 9372062982216054931510) (lf 55531042054213) (lf 55531042054213)) (node (lf 110621361574202983892762670) (lf 108862657576996) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060401176)) (node (node (lf 12013887651) (lf 136349911810148) (lf 12013887651) (lf 12013887651)) (node (lf 16040845519) (lf 1035944469373550664) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495)) (lf 12885491719))) (node (node (node (lf 4630683653) (lf 12886179864) (lf 4630683653) (lf 4630683653)) (node (lf 132503030849709) (lf 1117024657037197352) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810645) (lf 136347495727190) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 1044957172494745668) (lf 3227943) (lf 3227943))) (node (node (lf 14027202705) (lf 128649974611992) (lf 14027202705) (lf 14027202705)) (node (lf 1432213954964602910) (lf 136350985551972) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 128108608413863) (lf 108861046964236) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)) (node (node (lf 720662262378037388) (lf 12886179916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035941177349128326) (lf 131954281152588) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372026984762366017742) (lf 104465416306736) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 116558702665812)) (node (node (lf 100617059360931) (lf 11543543848) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698569923) (lf 126450683117640) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 972878684514615316) (lf 206716307161176) (lf 206716307161176)) (lf 136352327729163))) (node (node (node (lf 1138699) (lf 116553870016536) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 12886310998) (lf 12282388627) (lf 12282388627)) (node (lf 14967087321) (lf 9150666044325327929434) (lf 14967087321) (lf 14967087321)) (lf 3408183)) (node (node (lf 1220629) (lf 1053962166686400536) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 954863182198407222) (lf 17114325151) (lf 17114325151)) (node (lf 16644964585) (lf 118757188632596) (lf 16644964585) (lf 16644964585)) (lf 3359091)) (node (node (lf 10671579287) (lf 128653330301000) (lf 10671579287) (lf 10671579287)) (node (lf 1053955576127045770) (lf 136352327729238) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507191877809) (lf 107764890763326) (lf 132507191877809) (lf 132507191877809)) (lf 11543830600)) (node (node (lf 129204361732267) (lf 12885721128) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330671253) (lf 1080980466318344268) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 891813891356016662) (lf 2089087) (lf 2089087)) (lf 131950724382792))) (node (node (node (lf 702640716170477700) (lf 128654404042776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957927) (lf 136350985551944) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 9372063014101892137072) (lf 6913040483) (lf 6913040483)) (lf 3440973)) (node (node (lf 47830836387863) (lf 10469605416) (lf 47830836387863) (lf 47830836387863)) (node (lf 5570617411) (lf 1053942375477067830) (lf 5570617411) (lf 5570617411)) (node (lf 1071986469458690218) (lf 108861986488346) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3416479)) (node (node (lf 12953329821) (lf 1053958871507091540) (lf 12953329821) (lf 12953329821)) (node (lf 6376005711) (lf 1117021363334217834) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 15570878534) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105565330522123)) (node (node (lf 130304007577741) (lf 5771984936) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106603593) (lf 1080992560946430028) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 7674728330355460833316) (lf 3260675) (lf 3260675)) (lf 6711590923)))) (node (node (node (node (lf 1597575) (lf 1117019159478976523) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 119853479051304) (lf 11745452199) (lf 11745452199)) (node (lf 121510733373595) (lf 9371999948313946046548) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 999907981276201030) (lf 3227927) (lf 3227927))) (node (node (lf 1187857) (lf 5100863512) (lf 1187857) (lf 1187857)) (node (lf 12819259563) (lf 126455380754518) (lf 12819259563) (lf 12819259563)) (node (lf 61029808136231) (lf 1103475377529241626) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)) (node (node (lf 10537361555) (lf 131952939335792) (lf 10537361555) (lf 10537361555)) (node (lf 13222035588) (lf 119859653066824) (lf 13222035588) (lf 13222035588)) (node (lf 132507192090799) (lf 15570599972) (lf 132507192090799) (lf 132507192090799)) (lf 128649974185995)) (node (node (lf 2751766563) (lf 1117021360918298730) (lf 2751766563) (lf 2751766563)) (node (lf 12396716465226540220432) (lf 1144030862041055304) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523800663) (lf 7453250294686092181516) (lf 8523800663) (lf 8523800663)) (lf 12885524491))) (node (node (node (lf 13221601413) (lf 10469687320) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833297) (lf 100067101474870) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364451415) (lf 1080992560946430038) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522857) (lf 1044957172628963398) (lf 3522857) (lf 3522857))) (node (node (lf 1812127763) (lf 981901273039798296) (lf 1812127763) (lf 1812127763)) (node (lf 12953575599) (lf 1144042959756312682) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394310) (lf 82473304375316) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441003)) (node (node (lf 990879889489035404) (lf 12886179940) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933703852101) (lf 981901279884951636) (lf 48933703852101) (lf 48933703852101)) (node (lf 9372026984762097385646) (lf 118759067680816) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 126454307012619)) (node (node (lf 1035923583015338118) (lf 136350985551912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972369477) (lf 139646433263688) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775456473) (lf 7674728321559367811092) (lf 136905775456473) (lf 136905775456473)) (lf 116557292929096))) (node (node (node (lf 614411) (lf 131948911853592) (lf 614411) (lf 614411)) (node (lf 417813) (lf 128655746760810) (lf 417813) (lf 417813)) (node (lf 14967054497) (lf 1117019159478976612) (lf 14967054497) (lf 14967054497)) (lf 3277119)) (node (node (lf 5704458261) (lf 131948912345112) (lf 5704458261) (lf 5704458261)) (node (lf 106115691389105) (lf 1035927976699035702) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545429098538) (lf 87970996813846) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506547)) (node (node (lf 14966579351) (lf 116558702215244) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921925) (lf 1053962172457893978) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789224625) (lf 130854635290686) (lf 132506789224625) (lf 132506789224625)) (lf 116559775956999)) (node (node (lf 11745452195) (lf 136352327729192) (lf 11745452195) (lf 11745452195)) (node (lf 9003002017000365523092) (lf 6711590988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563509310) (lf 1044942875756363798) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 9060401228))) (node (node (node (lf 81605370723245044590002182) (lf 100060390408216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505339063) (lf 119858310889548) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181492323) (lf 2007224) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 84023517546408279781031942) (lf 10469802024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 8634058111277509328950) (lf 14161584323) (lf 14161584323)) (node (lf 16175177963) (lf 90170691190816) (lf 16175177963) (lf 16175177963)) (lf 3441023)) (node (node (lf 2617548835) (lf 10469802070) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 1144050657679884408) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 15570911306) (lf 2007219) (lf 2007219)) (lf 100064618446902)) (node (node (lf 1062946280693907596) (lf 136347495530536) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106505241) (lf 1144050653250650188) (lf 48934106505241) (lf 48934106505241)) (node (lf 3482023) (lf 1071984265669754916) (lf 3482023) (lf 3482023)) (lf 136348502523990))))) (node (node (node (node (node (lf 286739) (lf 1035947767908483083) (lf 286739) (lf 286739)) (node (lf 4228259887) (lf 1053958868151468072) (lf 4228259887) (lf 4228259887)) (node (lf 66526426767385) (lf 1144030862041071700) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 972878685991010346) (lf 3195149) (lf 3195149))) (node (node (lf 1695889) (lf 12885491736) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 139649520484428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772442819) (lf 16443490398) (lf 15772442819) (lf 15772442819)) (lf 3539285)) (node (node (lf 819742003734659206) (lf 139648446742568) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 8634112154473037873206) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 108862389141536) (lf 62129856929895) (lf 62129856929895)) (lf 126452897726475)) (node (node (lf 11208532131) (lf 139648446742614) (lf 11208532131) (lf 11208532131)) (node (lf 14966989007) (lf 128649974612040) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 122060286967896) (lf 1859763) (lf 1859763)) (lf 1053942375476805639))) (node (node (node (lf 1597587) (lf 1144042956669141003) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 128649974808616) (lf 16040583343) (lf 16040583343)) (node (lf 999920078253867210) (lf 1053962166686400598) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 1071975470918910040) (lf 3277083) (lf 3277083))) (node (node (lf 5436088337) (lf 128649974579224) (lf 5436088337) (lf 5436088337)) (node (lf 12752142490) (lf 1053962171115716698) (lf 12752142490) (lf 12752142490)) (node (lf 131407277777123) (lf 16443572408) (lf 131407277777123) (lf 131407277777123)) (lf 3391845)) (node (node (lf 8043492070650799079562) (lf 100066027733046) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 47834058006599) (lf 136352327729224) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203773485287) (lf 118758396592166) (lf 140203773485287) (lf 140203773485287)) (lf 11544002571)) (node (node (lf 11074289796) (lf 100067101294632) (lf 11074289796) (lf 11074289796)) (node (lf 5839167571) (lf 131948912230472) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 7969669061156398088212) (lf 17114800375) (lf 17114800375)) (lf 119859653066763))) (node (node (node (lf 1105927) (lf 131951865233432) (lf 1105927) (lf 1105927)) (node (lf 8855301943827497320592) (lf 1053942379906416694) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070927) (lf 1053962166686482522) (lf 14967070927) (lf 14967070927)) (lf 3375413)) (node (node (lf 12013707411) (lf 119852807929880) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117047) (lf 105565330784310) (lf 140200686117047) (lf 140200686117047)) (node (lf 9076870067985174806694) (lf 96766955749396) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935)) (node (node (lf 4228112407) (lf 139650862907518) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 1117009268706312276) (lf 1663051) (lf 1663051)) (node (lf 202317723713584) (lf 13289062470) (lf 202317723713584) (lf 202317723713584)) (lf 5100601355)) (node (node (lf 162730472685604) (lf 981884780365135912) (lf 162730472685604) (lf 162730472685604)) (node (lf 1531270608053633044) (lf 1117021358502264904) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521933496) (lf 8191246162823429537812) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 9328836680))) (node (node (node (lf 1155085) (lf 11543314456) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 116559775957064) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564335777) (lf 1144046255204073572) (lf 14564335777) (lf 14564335777)) (lf 3260743)) (node (node (lf 85771907383428) (lf 1144042956669141016) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115624272032) (lf 981884780365316150) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407546245323) (lf 107762206408726) (lf 131407546245323) (lf 131407546245323)) (lf 3424633)) (node (node (lf 158331889238032) (lf 131951865233484) (lf 158331889238032) (lf 158331889238032)) (node (lf 12248998395249496195084) (lf 131954281152612) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1085497268139327664) (lf 122058944790596) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 126455380754443)) (node (node (lf 97318390292621) (lf 119852807815208) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470487) (lf 1053962166686400588) (lf 52232641470487) (lf 52232641470487)) (node (lf 140203773386943) (lf 828753601907441700) (lf 140203773386943) (lf 140203773386943)) (lf 139647037456460)))) (node (node (node (node (lf 1138821) (lf 131948912345099) (lf 1138821) (lf 1138821)) (node (lf 4228243495) (lf 119852807929896) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905995) (lf 9150566961834990714964) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260687) (lf 909834889216999492) (lf 3260687) (lf 3260687))) (node (node (lf 1302663) (lf 119859653066776) (lf 1302663) (lf 1302663)) (node (lf 136902151184567) (lf 1035944474071318612) (lf 136902151184567) (lf 136902151184567)) (node (lf 195719848542244) (lf 1103472078591655956) (lf 195719848542244) (lf 195719848542244)) (lf 3473751)) (node (node (lf 48930482233365) (lf 11544002636) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734412161093) (lf 9371999931821271629878) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324303) (lf 15570567200) (lf 69826438324303) (lf 69826438324303)) (lf 9060286488)) (node (node (lf 11476983971) (lf 126454307012708) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 116554004594760) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 15973810286) (lf 2007253) (lf 2007253)) (lf 1080963975456096310))) (node (node (node (lf 1409392645) (lf 10469310488) (lf 1409392645) (lf 1409392645)) (node (lf 62125695639569) (lf 1117019159478976552) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810651) (lf 126450683117654) (lf 1810651) (lf 1810651)) (node (lf 3277089) (lf 1044943978355015748) (lf 3277089) (lf 3277089))) (node (node (lf 14026940557) (lf 5771984920) (lf 14026940557) (lf 14026940557)) (node (lf 69823216672815) (lf 126455380754532) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777063) (lf 87970325725196) (lf 131407277777063) (lf 131407277777063)) (lf 3539301)) (node (node (lf 86322065875085) (lf 1053942378832674870) (lf 86322065875085) (lf 86322065875085)) (node (lf 113263053914246) (lf 119859653066828) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203773485231) (lf 108863060230186) (lf 140203773485231) (lf 140203773485231)) (lf 10470088780)) (node (node (lf 88858040197222780681601030) (lf 116559775957032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698586323) (lf 1053962166686400584) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 828759098391920660) (lf 17114783927) (lf 17114783927)) (lf 128655746220039))) (node (node (node (lf 1237127) (lf 12885229592) (lf 1237127) (lf 1237127)) (node (lf 450611) (lf 12886310984) (lf 450611) (lf 450611)) (node (lf 17114587295) (lf 9150621008329054142554) (lf 17114587295) (lf 17114587295)) (lf 3506485)) (node (node (lf 14161207443) (lf 136347495612440) (lf 14161207443) (lf 14161207443)) (node (lf 12819292319) (lf 1116998272918945846) (lf 12819292319) (lf 12819292319)) (node (lf 16108036326) (lf 108861583835156) (lf 16108036326) (lf 16108036326)) (lf 3441009)) (node (node (lf 10805829783) (lf 119857237147720) (lf 10805829783) (lf 10805829783)) (node (lf 120410416439491) (lf 126456722931798) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192107185) (lf 14899675230) (lf 132507192107185) (lf 132507192107185)) (lf 136347495235595)) (node (node (lf 10994736874783047434250) (lf 116561118134312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 117112149942421) (lf 1144050653250650184) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 1071984264596013076) (lf 2007261) (lf 2007261)) (lf 126450682888203))) (node (node (node (lf 95118293082253) (lf 119858310889496) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578646) (lf 126455380754504) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060287901856) (lf 9372063008604333998182) (lf 122060287901856) (lf 122060287901856)) (lf 3490121)) (node (node (lf 954848892909928580) (lf 100066027552808) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 8634031089679745056822) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 15570485270) (lf 131407411962027) (lf 131407411962027)) (lf 3539321)) (node (node (lf 12953329823) (lf 981901277469032532) (lf 12953329823) (lf 12953329823)) (node (lf 1495239061920055308) (lf 1080990367291932774) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 114362497499206) (lf 811091) (lf 811091)) (lf 136350985551883)) (node (node (lf 130303739125901) (lf 136347495497768) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 136347495727180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203706269886) (lf 972878685588357156) (lf 140203706269886) (lf 140203706269886)) (lf 1035944469373550603)))) (node (node (node (node (lf 1138823) (lf 139646433263627) (lf 1138823) (lf 1138823)) (node (lf 11879702695) (lf 131948912230440) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224209946) (lf 1117009263874310228) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195157) (lf 127556503666756) (lf 3195157) (lf 3195157))) (node (node (lf 1695903) (lf 131954281152536) (lf 1695903) (lf 1695903)) (node (lf 16644513974) (lf 1144030865128407124) (lf 16644513974) (lf 16644513974)) (node (lf 1892455) (lf 1103503964429336596) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 10404368998033136959498) (lf 11544002660) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042086981) (lf 12885524552) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192090855) (lf 114360215797796) (lf 132507192090855) (lf 132507192090855)) (lf 119855827861528)) (node (node (lf 15235113123) (lf 139648446742628) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 1053958868151468104) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479)) (lf 12886007880))) (node (node (node (lf 4630814725) (lf 10469572632) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607919) (lf 1144050653250650152) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810589) (lf 1053968763756265558) (lf 1810589) (lf 1810589)) (node (lf 3309863) (lf 1071984267817238596) (lf 3309863) (lf 3309863))) (node (node (lf 936845490254913676) (lf 136347495530520) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11732696719070564040734) (lf 139649520484452) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 131407143526567) (lf 114358605185036) (lf 131407143526567) (lf 131407143526567)) (lf 3457383)) (node (node (lf 990879889489084564) (lf 116561118724180) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535120453701) (lf 136352327729228) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762366017710) (lf 107763951239216) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 119857237147659)) (node (node (lf 127005875298467) (lf 126455380754472) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569875) (lf 128649974808648) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 999900282278887444) (lf 25233924214) (lf 25233924214)) (lf 136352327884920))) (node (node (node (lf 106507) (lf 119852807553048) (lf 106507) (lf 106507)) (node (lf 1466531) (lf 119859653738586) (lf 1466531) (lf 1466531)) (node (lf 14967087313) (lf 9372063002007264231514) (lf 14967087313) (lf 14967087313)) (lf 3424567)) (node (node (lf 1677893651) (lf 1117012562409111576) (lf 1677893651) (lf 1677893651)) (node (lf 140200551833775) (lf 100061330079798) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925227) (lf 122055723565076) (lf 1925227) (lf 1925227)) (lf 3391859)) (node (node (lf 12819095707) (lf 131951865233480) (lf 12819095707) (lf 12819095707)) (node (lf 1053962173398212746) (lf 139650862661718) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507057856721) (lf 108864402407486) (lf 132507057856721) (lf 132507057856721)) (lf 11543314443)) (node (node (lf 11611234467) (lf 126456722931752) (lf 11611234467) (lf 11611234467)) (node (lf 9003002018649834406084) (lf 1117009263874179148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 972878684648833046) (lf 69826438225983) (lf 69826438225983)) (lf 136348502523976))) (node (node (node (lf 774698310208405636) (lf 131952938975256) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107957911) (lf 139649520484424) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181475939) (lf 16442884116) (lf 7181475939) (lf 7181475939)) (lf 3457357)) (node (node (lf 47832447000599) (lf 116558702215208) (lf 47832447000599) (lf 47832447000599)) (node (lf 6644359235) (lf 1080963973643943990) (lf 6644359235) (lf 6644359235)) (node (lf 1071986469458493610) (lf 114359544709146) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359103)) (node (node (lf 12953329809) (lf 1080980469271363668) (lf 12953329809) (lf 12953329809)) (node (lf 7449747535) (lf 1144042961098489962) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 130855172161606) (lf 2023669) (lf 2023669)) (lf 100060390408199)) (node (node (lf 130303739076749) (lf 6711509032) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882133) (lf 1117021358502264908) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 7969876235535350530084) (lf 3318163) (lf 3318163)) (lf 126450683002891)))) (node (node (node (node (lf 1204363) (lf 1117019160754192486) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 1053962166686400552) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066955) (lf 9150666041026793046100) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 127556637884486) (lf 3277079) (lf 3277079))) (node (node (lf 2214731789) (lf 116553870278680) (lf 2214731789) (lf 2214731789)) (node (lf 12819259547) (lf 128654404042838) (lf 12819259547) (lf 12819259547)) (node (lf 65427854647335) (lf 1103486372645683226) (lf 65427854647335) (lf 65427854647335)) (lf 3318163)) (node (node (lf 120407060603027) (lf 136350985846904) (lf 120407060603027) (lf 120407060603027)) (node (lf 116561454579844) (lf 12885721160) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203907735783) (lf 12349390886) (lf 140203907735783) (lf 140203907735783)) (lf 131950455947288)) (node (node (lf 6778331173) (lf 1144042958682570858) (lf 6778331173) (lf 6778331173)) (node (lf 16174948559) (lf 119852807929928) (lf 16174948559) (lf 16174948559)) (node (lf 8523800631) (lf 882806691430170636) (lf 8523800631) (lf 8523800631)) (lf 116561118134279))) (node (node (node (lf 11074183301) (lf 119857237147672) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607889) (lf 954863188104085558) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825364451407) (lf 1117021358502264918) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 1071984267951456326) (lf 3195179) (lf 3195179))) (node (node (lf 3422740499) (lf 116554944118808) (lf 3422740499) (lf 3422740499)) (node (lf 12953575583) (lf 1117024660526923888) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 84672327663636) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457387)) (node (node (lf 2214846487) (lf 126456723374182) (lf 2214846487) (lf 2214846487)) (node (lf 12101460473106039095364) (lf 116561118265428) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9372022478413690945710) (lf 15570698288) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 128653330300939)) (node (node (lf 1035927981061849222) (lf 139649520484392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734814781461) (lf 1053968763756265544) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 7969876226739257507860) (lf 136905775456441) (lf 136905775456441)) (lf 116553870278667))) (node (node (node (lf 1155211) (lf 136347495235608) (lf 1155211) (lf 1155211)) (node (lf 3422855189) (lf 131954281644144) (lf 3422855189) (lf 3422855189)) (node (lf 14966988961) (lf 1080992560946430052) (lf 14966988961) (lf 14966988961)) (lf 3309887)) (node (node (lf 5704425477) (lf 136347495727128) (lf 5704425477) (lf 5704425477)) (node (lf 106115691389089) (lf 1053942375476953142) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630363545428901930) (lf 90170020102166) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539315)) (node (node (lf 14966841503) (lf 10469687372) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921869) (lf 1080983770222166106) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085498367919587536) (lf 108864805060676) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 116559775957003)) (node (node (lf 15772016811) (lf 139650862661672) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834291348) (lf 126450683002956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720444884026638398) (lf 882806692369694746) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 6711509003))) (node (node (node (lf 1187979) (lf 100061329932312) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 11543543884) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181459491) (lf 16443277380) (lf 7181459491) (lf 7181459491)) (lf 3391829)) (node (node (lf 819742003734659206) (lf 126454307012648) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 1053942375477182518) (lf 15235326147) (lf 15235326147)) (node (lf 15906726061) (lf 91270202834976) (lf 15906726061) (lf 15906726061)) (lf 3473791)) (node (node (lf 2885984291) (lf 126454307012694) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 5771984968) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 118761215164496) (lf 2023651) (lf 2023651)) (lf 100064618528822)) (node (node (lf 1062944631225090188) (lf 139646433067048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882073) (lf 981901273039814740) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 127555698212902) (lf 3514795) (lf 3514795)) (lf 136347495612427))))) (node (node (node (node (node (lf 548883) (lf 1053962166686400523) (lf 548883) (lf 548883)) (node (lf 7449485359) (lf 1080980466318344232) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 981901273710936148) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 7305766433879904206896) (lf 3162383) (lf 3162383))) (node (node (lf 1302667) (lf 12885524504) (lf 1302667) (lf 1302667)) (node (lf 9076626847213796245654) (lf 116559775973460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442787) (lf 2007272) (lf 15772442787) (lf 15772442787)) (lf 3359063)) (node (node (lf 18143619768341) (lf 100067102130230) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235375299) (lf 9150620988537844842550) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574827) (lf 114359947362336) (lf 69826572574827) (lf 69826572574827)) (lf 10469179403)) (node (node (lf 11476967587) (lf 119857237229658) (lf 11476967587) (lf 11476967587)) (node (lf 16040730831) (lf 131948912148552) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 15571026008) (lf 1728691) (lf 1728691)) (lf 1053942377423388726))) (node (node (node (lf 1597603) (lf 1117024657037197323) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651750) (lf 131948912345128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999920078253867162) (lf 1080983764853276758) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178785) (lf 130857454469230) (lf 3178785) (lf 3178785))) (node (node (lf 5436219409) (lf 136347495497752) (lf 5436219409) (lf 5436219409)) (node (lf 12752076954) (lf 1080983768879988826) (lf 12752076954) (lf 12752076954)) (node (lf 128108608643271) (lf 134706148212846) (lf 128108608643271) (lf 128108608643271)) (lf 3424613)) (node (node (lf 88521223397525) (lf 954863187030343734) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687899719) (lf 139650862661704) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411994831) (lf 15570616358) (lf 131407411994831) (lf 131407411994831)) (lf 100066027552779)) (node (node (lf 11544076420) (lf 12886310952) (lf 11544076420) (lf 11544076420)) (node (lf 6107603027) (lf 136347495612488) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 1044917586854330388) (lf 16712130791) (lf 16712130791)) (lf 12885721095))) (node (node (node (lf 188423) (lf 136349911810072) (lf 188423) (lf 188423)) (node (lf 1080969475564880016) (lf 1080963977670688822) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 17114587355) (lf 1080983764853358682) (lf 17114587355) (lf 17114587355)) (lf 3391797)) (node (node (lf 14161191059) (lf 6711590936) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117039) (lf 981890284097585206) (lf 140200686117039) (lf 140200686117039)) (node (lf 136905372803303) (lf 12349243412) (lf 136905372803303) (lf 136905372803303)) (lf 3342703)) (node (node (lf 6375596055) (lf 10469605448) (lf 6375596055) (lf 6375596055)) (node (lf 50033081294923) (lf 1144030866470584404) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317723467824) (lf 13557497930) (lf 202317723467824) (lf 202317723467824)) (lf 119852807553035)) (node (node (lf 162730942472228) (lf 1080963973643681832) (lf 162730942472228) (lf 162730942472228)) (node (lf 1531272257522401300) (lf 1144042956669141064) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 1044943975133790228) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 9060515912))) (node (node (node (lf 1206973497100812292) (lf 11543347224) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638307581975) (lf 11543429192) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060556402896) (lf 1144050653250650212) (lf 122060556402896) (lf 122060556402896)) (lf 3342663)) (node (node (lf 954848892909928580) (lf 1117024657037197336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624206496) (lf 1053942375476985910) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407546245291) (lf 108861718052886) (lf 131407546245291) (lf 131407546245291)) (lf 3449251)) (node (node (lf 1297054836638023696) (lf 136349911810124) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12248998395249496195084) (lf 136352327729252) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 15570862148) (lf 974947) (lf 974947)) (lf 128654404042763)) (node (node (lf 130304007577771) (lf 6711476264) (lf 130304007577771) (lf 130304007577771)) (node (lf 47834326425623) (lf 1117012562409111628) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271902) (lf 7305703376888051138596) (lf 140204243271902) (lf 140204243271902)) (lf 116557292945492)))) (node (node (node (node (lf 1204357) (lf 136348502524004) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 6711590952) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 9371927890719907987540) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 936856486981271620) (lf 3293455) (lf 3293455))) (node (node (lf 1433735) (lf 12885721112) (lf 1433735) (lf 1433735)) (node (lf 12886417590) (lf 1053958872580833364) (lf 12886417590) (lf 12886417590)) (node (lf 1603336999258325028) (lf 134702523645972) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490135)) (node (node (lf 1261056275853262868) (lf 116559776546900) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 55530505183301) (lf 9150666024534118629430) (lf 55530505183301) (lf 55530505183301)) (node (lf 110620845065368920025317422) (lf 12349374500) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9060319256)) (node (node (lf 12013854883) (lf 128653330301028) (lf 12013854883) (lf 12013854883)) (node (lf 14966972615) (lf 981901273039798344) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543)) (lf 1116992772206690358))) (node (node (node (lf 2483134469) (lf 11544002584) (lf 2483134469) (lf 2483134469)) (node (lf 1369121227842846736) (lf 1080992560946429992) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14832853205) (lf 128649974808662) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 8781541999571487998020) (lf 3162407) (lf 3162407))) (node (node (lf 11879587985) (lf 119852807847960) (lf 11879587985) (lf 11879587985)) (node (lf 69823216672799) (lf 128654404042852) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805324288199) (lf 12349177868) (lf 135805324288199) (lf 135805324288199)) (lf 3359079)) (node (node (lf 121506572230797) (lf 1116992773615976502) (lf 121506572230797) (lf 121506572230797)) (node (lf 126457193447558) (lf 12885721164) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203773452495) (lf 118758665027626) (lf 140203773452495) (lf 140203773452495)) (lf 10469605387)) (node (node (lf 88859811084653856798556166) (lf 11543429160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916739) (lf 1117012562409111624) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 891813891221798932) (lf 16577781943) (lf 16577781943)) (lf 128655746220043))) (node (node (node (lf 1368199) (lf 4832165912) (lf 1368199) (lf 1368199)) (node (lf 1499315) (lf 12886310988) (lf 1499315) (lf 1499315)) (node (lf 140202699612319) (lf 9150639022727563657306) (lf 140202699612319) (lf 140202699612319)) (lf 3522869)) (node (node (lf 12013756563) (lf 139646433148952) (lf 12013756563) (lf 12013756563)) (node (lf 17114325175) (lf 1144019870683217974) (lf 17114325175) (lf 17114325175)) (node (lf 16644907238) (lf 111060607123476) (lf 16644907238) (lf 16644907238)) (lf 3457393)) (node (node (lf 12819112095) (lf 10469802056) (lf 12819112095) (lf 12819112095)) (node (lf 129207314768067) (lf 128655746220118) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192074449) (lf 1900728) (lf 132507192074449) (lf 132507192074449)) (lf 100067101294603)) (node (node (lf 10994736874783047434250) (lf 12885606440) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510599237781) (lf 981901273039798348) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 828752501456273430) (lf 1941725) (lf 1941725)) (lf 128649974579211))) (node (node (node (lf 95118293049477) (lf 11543543832) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512780695877238806) (lf 128654404042824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120960776274080) (lf 9150666053121420951658) (lf 120960776274080) (lf 120960776274080)) (lf 3375437)) (node (node (lf 116558702747780) (lf 12886179880) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 12349292570) (lf 131407411765419) (lf 131407411765419)) (lf 3187075)) (node (node (lf 106113677893777) (lf 116558702346324) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695823) (lf 1117019164310962278) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 118760544075846) (lf 811059) (lf 811059)) (lf 136350985707640)) (node (node (lf 97318390243469) (lf 139646433034280) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 139646433263692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1148553160883421374) (lf 127555698196516) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 1053958868151468043)))) (node (node (node (node (lf 1204359) (lf 1053968763756265483) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 136347495612456) (lf 12819243183) (lf 12819243183)) (node (lf 1558295504352788506) (lf 1144030862041186388) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 1071964475802632260) (lf 3162391) (lf 3162391))) (node (node (lf 1695919) (lf 136352327729176) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 119858310889558) (lf 136352328261814) (lf 136352328261814)) (node (lf 61029808365607) (lf 134705744871444) (lf 61029808365607) (lf 61029808365607)) (lf 3473755)) (node (node (lf 10671595675) (lf 126455381196902) (lf 10671595675) (lf 10671595675)) (node (lf 14228693186) (lf 116561118134344) (lf 14228693186) (lf 14228693186)) (node (lf 140203907735787) (lf 118758262374436) (lf 140203907735787) (lf 140203907735787)) (lf 6711083019)) (node (node (lf 8338730055520019054755) (lf 1117019161895043174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843434569) (lf 1080980466318344264) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447)) (lf 12885491723))) (node (node (node (lf 10000375941) (lf 10469605400) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766673) (lf 105565331488822) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832803997) (lf 1080990361923141718) (lf 14832803997) (lf 14832803997)) (node (lf 3408169) (lf 1044946177512521798) (lf 3408169) (lf 3408169))) (node (node (lf 1543675923) (lf 139646433067032) (lf 1543675923) (lf 1543675923)) (node (lf 11732696719070564040734) (lf 1117019162968784998) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 135805726941351) (lf 118756651761676) (lf 135805726941351) (lf 135805726941351)) (lf 3359083)) (node (node (lf 990879889489084556) (lf 12886179926) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964805) (lf 139650862661708) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855513644349823500462) (lf 108863462883376) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 10469801991)) (node (node (lf 127005875364007) (lf 128654404042792) (lf 127005875364007) (lf 127005875364007)) (node (lf 981901281160872082) (lf 131948912345160) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161176) (lf 1071957876316946452) (lf 206716307161176) (lf 206716307161176)) (lf 139650862661643))) (node (node (node (lf 221195) (lf 6711214104) (lf 221195) (lf 221195)) (node (lf 1466515) (lf 12886311012) (lf 1466515) (lf 1466515)) (node (lf 14967087265) (lf 1053968763756265572) (lf 14967087265) (lf 14967087265)) (lf 3522871)) (node (node (lf 5704425491) (lf 1144034160575987736) (lf 5704425491) (lf 5704425491)) (node (lf 140200551833759) (lf 981884780365283382) (lf 140200551833759) (lf 140200551833759)) (node (lf 61030076604459) (lf 15570468884) (lf 61030076604459) (lf 61030076604459)) (lf 3424627)) (node (node (lf 14966579355) (lf 136349911810120) (lf 14966579355) (lf 14966579355)) (node (lf 1053962173196812426) (lf 119859653148762) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507057856689) (lf 118760007204926) (lf 132507057856689) (lf 132507057856689)) (lf 11543863368)) (node (node (lf 129204227498147) (lf 128655746220072) (lf 129204227498147) (lf 129204227498147)) (node (lf 9003002018649834406036) (lf 1144030862041055308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563640414) (lf 127555698081814) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 136348770959432))) (node (node (node (lf 774704907479523466) (lf 136350985551896) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105015777091751) (lf 116559775957068) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778806339) (lf 16442900502) (lf 6778806339) (lf 6778806339)) (lf 3490125)) (node (node (lf 84022336846697872777953286) (lf 10469687336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13356277955) (lf 1116992771199778870) (lf 13356277955) (lf 13356277955)) (node (lf 1062978719843958954) (lf 118757591285786) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3383707)) (node (node (lf 864779649745649808) (lf 1117009266290393172) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5302214727) (lf 1117024661869101168) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 114362765934666) (lf 2007267) (lf 2007267)) (lf 100064618414134)) (node (node (lf 792728653582860428) (lf 128649974612008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603545) (lf 1144042956669141068) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 1044942876695887908) (lf 3350935) (lf 3350935)) (lf 128649974693899)))) (node (node (node (node (lf 1335435) (lf 1144040757645852683) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 1080983764853276712) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066907) (lf 9372062998708729348180) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 936859785516154954) (lf 3408153) (lf 3408153))) (node (node (lf 3288473613) (lf 5771952152) (lf 3288473613) (lf 3288473613)) (node (lf 12819194011) (lf 136350985551958) (lf 12819194011) (lf 12819194011)) (node (lf 13208400242012121219142) (lf 1103492969715548186) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342687)) (node (node (lf 14698127515) (lf 139649520730238) (lf 14698127515) (lf 14698127515)) (node (lf 14228693124) (lf 126456722931784) (lf 14228693124) (lf 14228693124)) (node (lf 132507192058063) (lf 107763280150566) (lf 132507192058063) (lf 132507192058063)) (lf 136348502523928)) (node (node (lf 94569074278532) (lf 1117024659453182064) (lf 94569074278532) (lf 94569074278532)) (node (lf 16174948497) (lf 6711590984) (lf 16174948497) (lf 16174948497)) (node (lf 7986798679) (lf 909828289194442764) (lf 7986798679) (lf 7986798679)) (lf 116561118134283))) (node (node (node (lf 13221666949) (lf 10469802008) (lf 13221666949) (lf 13221666949)) (node (lf 864788446912544912) (lf 100067101556790) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825364451359) (lf 1117024657037197398) (lf 69825364451359) (lf 69825364451359)) (lf 3309867)) (node (node (lf 5570224147) (lf 1053958868151468056) (lf 5570224147) (lf 5570224147)) (node (lf 17114341567) (lf 1144050656337707128) (lf 17114341567) (lf 17114341567)) (node (lf 8781695141208057757862) (lf 87970862596116) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506539)) (node (node (lf 4228128799) (lf 128655746629738) (lf 4228128799) (lf 4228128799)) (node (lf 1477224663142154308) (lf 1035944475413495892) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1974385) (lf 130853695766576) (lf 1974385) (lf 1974385)) (lf 136349911810059)) (node (node (lf 1035927981531652230) (lf 105565330522152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1531272257522516036) (lf 1117019159478976584) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905775325369) (lf 8191237155624174780436) (lf 136905775325369) (lf 136905775325369)) (lf 5771952135))) (node (node (node (lf 1269899) (lf 139646432772120) (lf 1269899) (lf 1269899)) (node (lf 303125) (lf 136352328155256) (lf 303125) (lf 303125)) (node (lf 14832836817) (lf 1117021358502264932) (lf 14832836817) (lf 14832836817)) (lf 3350935)) (node (node (lf 10182981044251920580612) (lf 139646433263640) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691323553) (lf 1080963973643829302) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630361895557480490) (lf 91269531746326) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 10469802060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336231399437) (lf 1117012567241195610) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919587504) (lf 111063828348996) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 11543863382)) (node (node (lf 15771984035) (lf 5100863528) (lf 15771984035) (lf 15771984035)) (node (lf 52232775721031) (lf 128649974693964) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388959) (lf 972878684917268506) (lf 140204310388959) (lf 140204310388959)) (lf 126450682920971))) (node (node (node (lf 1187975) (lf 981884780365135896) (lf 1187975) (lf 1187975)) (node (lf 105015642841255) (lf 126455380754508) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772475619) (lf 16443293766) (lf 15772475619) (lf 15772475619)) (lf 3424597)) (node (node (lf 86871553228934) (lf 128653330300968) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624729795) (lf 1080963973644058678) (lf 13624729795) (lf 13624729795)) (node (lf 16175177901) (lf 96767761055776) (lf 16175177901) (lf 16175177901)) (lf 3506559)) (node (node (lf 2886000675) (lf 128653330301014) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 119852807848008) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 122059750096976) (lf 2023635) (lf 2023635)) (lf 981884783385329718)) (node (node (lf 1062946280693858444) (lf 116554004594728) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426865737) (lf 1035944469373567060) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 7305793449980110340134) (lf 3547567) (lf 3547567)) (lf 139647037456470))))))
set_option maxRecDepth 524288 in
private def p28205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c6e29d85391e3311fc27b4f178a32026278ac04106313c4e07f8025065918a630286289e231b1c18e4e69844a39a2787c38f06613c3627d84f69e070e3c1964ef18a7e133275dc027034939ce2aa85d08def009c18d46178b161742309c6170c251bce0d78eba8de3089429d46ef8c4e0592373c1f50ba11b762f2822505b11b6e34884108daf0bdc18d46d1815a01d2363c2fd05f61622362c0eb086e04da144c3a7061a0efa098c03702623bc2140c2810b020a22301c0550c05069e02481a68d8700f473946b3827a3c0a0e6c2090399044e02b8112835b01240d6411580ae0452033c05500cd0ca60258328836301240d840fb808e03ea07cc04701f103de02380f680d3015403441cf80b2073a353c6e70dad1a8637386b28d171b9c34546558dce1952338c6e70d4d19863798670835f1bbc0d7464f8cc2193a31dc6610c75188633086208d331a8434c46838d421a0a33bc6a10ced19b6350866c8d7b1b4435e46b58da21ad233ac6d10ce919ae368866a8d531b4435445f38dee17ca35bc6f70d6d1abe37b86ae8cbf197c363469f8cbe1a7a34ec69d0d891a6e361869a8c5b1b0c31645f18de217c22b9c6dd0ae51b6636d85728da71b642b945f38da615ca004c5f3001117c62f880089d7f02ec0238ebe9db3013c76c4e8580c23a12740c0611d01395e0288e5686a3018c1a8407980ba01e203ac05d00e906e602781b886a7018c1a9435780c60d5a0e0c04f038106f602781bc8377013c0dd41bf809e06fa0f0c06103c1170e2c585c287af16341eb4103809a040a082c04d020901de02e80768203013408040ff809a03fa1eec58d07b90f662c683d887ab16341ea43db8b1a0f6a2e2c58b0b89171e2c585c681a3017c068412580be0492197c051065d0cc602883309d27169c7494e6b85fe39aa721c04f1c853c2e24280289de302a4039c05d00e503f6026814d01f90ade77882b6866701441994f0989fa07ea783c5170bd93c1605883a08cbb1a7432e402f80aa027c01780669e0702dc08380f69e03017c0ab8efa9dff0674729460d843e14f203dc60d00f53bf6170828e9df702cc1c280989df30184109809886ab018c1aa423b84760262761c07b1d8603e21acc06306b13bde1c284509deb021412346118a9e1302303c61100f506be303807a834f069c0d74ef19de201ea36ac6f30daa15ca779c55b048d0ad62ea82b49de3183432dc6c30cb5188e30d86229d7b002403d8ebd0be118fe34e863e9ddf0b6c14c4eed809a056c07f4eeb830e07ea774c5511cc53b9e06086ce8ccf197c3334ee585b615441234ee3807207a40c3819e8c13182403d4ee184ee0b9a317c1850c5d3b7e2d882949dbb0e9c1df41cb80b2072a33cc239033d17de2fb86789db7210c06d89729db308540dc46398da218e276bc3a708063aca2fec5fd0d053b562c885b49da71be4349c6f30d251b9637386e48c1f183c03d468f8d1e1a8437f467d8de619f2768c17305cd01c605480708deb1bdc37a8eae9d9f0e1c04c46cf809a056436746df89a612f2319c6df0c653b36023807b1d8603ea302c6f10c093b2e72586a29d8f123431ac5730c6a1a8a0e6c059009205fc76381cd0c6318c431ec6f10c793b260b982e88c0701ec03486070dde180a2fbc07b0bee1842305c60b00f5198e36f86629d8f05fc0d74ec580c60e0404c4ec19d8201ea30dc6df0c35217e42d850710bd3b0e30d86df0c153b06306861d01ed01c602e813100e1185e37786168c5f08840278277037118963618624845f18bc1174ebf828603da75ec6f10c113aee31381628c2b1bc430a46358dee1b4a2fac5f50c693ae637c86b98de61ae2367c27901f9069e31a807b0bea183a0d0c1a10022069a321c22f00f6190c377860680e300dc03845fb8bf61b3a75bc43908d53ad62c886010bb139362c88e4c8caf14742f445ff8bfe195a0c8c18f03221622759c3c11d631a0c2db85fd8bfa1baa300c6010de93abe2c885da9d5b1b8c323c6f30c8d180630086e10b6d3aae2cf832707d93aa62d4858b051a171a749c58b1d253a9e2c885b69d4b19fc1e04ea38b3a176a328c6f70ca13a861d383c09d3f03d41364e9d849a06ac13546d78dae15ca33fc6e70cfd3a6e2d285e89d33112c7444e9787f633aa2b1c2db05ba15842b185cf0b8211ba74ac67b0d231bdc3484e93898e170a748c17308dd17e62fc865504d93a3e33d86878dee1a1a746c2a5054e09540f046498dce1922745c2e71d1308f411a80989d0f15242e84e85832a087c0f04e8381ea0fba740c21b03c139fe1f98e7d874a0efa73dc00f004a0c620c4c189030e0aa273cc2a5055201840c3821d03c139de15f82a49cbb0bfc72e4e7580c60e2417f83589ce7039401181a48c5f18bc37786429ce30ce46b9432d80a20cb230ec6c30c3912be25384af0b1139be0458091005139b60c4818b0b1139ae0288389065939a61c980989ccf031c1db45c98b161722732c58b0b4a171a731c0af05c2091a730c5a50b56132272fc2190a753976031838906a1396e23185d09cb3018c17c838106a1395e1c1832c9cab0d2c26e4e538b6a1234728c6e30d4b1bcc3524e4f8696105a726c5b50bb21b84725c6f70de939262ca83fd0b6d034606881249c8f165c2db4e45875e0ec40144e43831a086c0e04e418752104271fc3270679) (q (ReplayFast.packedGroup 6 0x10a27fbc43502e604da7fac34b08211cce031805f085e3fb2384c70901b61cca74fc5a31d3d3fce1d283f707813fc61a584de9fdf193c34246c580ba0074006805f0d8a04ca7f6c3ad08553fae2e781369fd306940fe4fe789fe07ea7f2c08900fa091a7f1c00d003e0692376c6ed0b693ca603180611e5117e62fc86fa8ddb17fc3764fe1811201f41214a03843606340dd49f1807601d20caca0313e20c3c4f04193832606542c44fdf8b1206541544fdd80b208043074cad813e028c6564fdb806e3f6605581e500e93f5e2cc85d89fab02bc7e9c14f01313f460578fcf82a202627e6c39106613f2e1c183a09c0f0b8416e8e068deb1bd43704fc988ea394a7e3c3a708253f162498fc39ca216d27e0c47509213efe7d5809900be0aa26c7c35d06b6363a7dec5451f7717ec3744fb988e611ec57e4ed39da6104a7dbc28f0b8d01a61ae80689f6b00f40754fb1828602ec0894fab80c2087404c4fa5844206e2761c0471d853e6602081a49f2312042d785889f17054c06481048ecb0e243b24f8989b63dfe15581c905451bfe34c86ff0d2e1af428384d90ace175a7bec29d1e493dd60f980ab00e909262e7813508b6109a120c249010609027b3c2b90a1b093c151443d887a14342eb4ec785d23c742374eb388e612326cdc4a10d5e1a8a64ec4731d8d207e21985d081df10cc1ea40e981de003c074481b8a0e176240cc21d05b1205e222835290130eb41ea47df880e10623e6c4fb0ba11d9617f833286cf13fc26643658eca20243e68f9906ce206c2c5805b00aa174427f84fd0fbe206440b830f06c9201624586710d750d961cc83648fdb13f42e8431f807e0c6a18bc31700260c7a1b2c3651f4a3dca382c67506d5106621783ad07ad0d9e1b386e308310d9e35c83671ece1a4c02b805b1f1617442bc858d0e0a3e221b3c6931f160d9a39dc67d0d4a1986245856d077d0d9e40488190cc21cec02d80550fbe0d9c3f6831506d50d9e349866100b601546cd83db06163e441b347f5875a0f6a3d5c11f0271106620c881f0b221f342db83f90fe91cee39d8c9d0f56201406984350ba216343f68ea507fe1f3264ec7ab100a3df440c87650b9e106440f859100ae016c02c84fd102e141c7d686bb0d7e1ae437286990d963ec420a47ab8f563dd47bf47ab9d6610b42e88705885a1c14029805700aa1eac39d87651f56047c64e842719120af415d844500da02627d9c1d905513dd62168419103e164402d80591eea205c2838fad0d761af435c86e50dfa1b2c2eb8fb18872150c2d983951f5f0fc42334eb381a6106440f859107460eb43f687f507ea3aca7d6c50709b93eae155842d023e0a947d4c57b0ba13e9e0b982e49f4b1adc3374d9b80ae016c1d183ad1b353a9602b805b1ec60e9c75286949f471b8c2db4fa188623dee08f84269ef30eb42124f778afe109220cc4190d2e1af47cc8f771ef23dec40b4f7788321a5c35e8f769f3310d439d4f8f80b6016426e423b846608ea7c6c5750ba1106602b805b1f1e0e8c20c8d9b882e201220ccf8d08323e3c2bf85e70a2e14847c5870500a6016c02a80590766366c1a984289b3715fc2f385210a4617ac211815501320e7c14f846b1ec2366a7c7c05700b63e643f68f63100a1cec7c684191f161c14029842702323e7c2f385751f1d3e7e291852101323e4c7cec39f08d53e6e29180989f3316347c74f9382e205ac04c4f8f9f1a3e2c7be85d08833015c02d8439088e20143fa83a908313e3640c8f8b00b6015402c8f8d100a111c3ef8f8f085210942bf85eb0bce140c7cc881709ba1afc33b8f929f330554112870500a6016c02a80590a5602647bc84e71b3602b47cacf6108d53e3e3ef8f8f0fda111c7ca8f990bce13947bc4f9980b601542c785a50fea206c1fa85b70dc619841b5831510113e5602d8059102e3e54281838d09ba14dc35d82250dca17ac2c785a50fea206c7cbc3f50b6d3e562f3858f0b4a1fd440d83f50b6e1b8c35c8f7a9f1f20647c7858f0b4a206c2da86e30cc21f7c02d80551f270da47c8c3990f993e3e22383ad084a16342f585e7044a0e3429b84e50ba13e3602b805b082e0ea43fa4f8b80ae016c21684331f1320147b187ec9f0f08e41734f8583b213ca7bccf790ba215ec3b28f8383b20a8a7c0c2390ac13dfe40c8f7d89fe1d927bdcf7310113dde7bb88089ef30afc3d54f779ee6205c7bac4fd0ec93dce02d80591ec93dc637286ba9edf178c1524f6d8dca16da7b5c2bf0bd13da61c2839f01313d9e02d805909f6202440b8f6588ea137a7b1c3a7082d3d8602e80a901313d7e007819e9ab70bdc1964d3f807a0692699cd5b1a66084469f4f5d88fe13c27adc60f0cbb19741584f59813e0d7c01886029ab7081c1028d5a9eaf10d409d4f55842e0b6c7794f53885a049400780729ea308642a98f4f870e14da20fc41f01a118a6033862902c53d3617b8f029e97090c7a4c09707413d1e22f85d09e17121c7854f458aa6091a7a1c54d04893d062c685d09e7f017409c4f3d886e174279dc14f02ed3ce618183010b113cde353869508213cd629085e69e6706240d24ef381663bca798c38f06653cbe17b8e569e5b00e403a4f2b89f63ca628b84f49e4f15642e84f2585b23c8e12782a89e4313fc0fe4f1f857a026278ec21702ba3bea734c15d1cd1) (ReplayFast.packedGroup 6 0x5c0058f4101d50ade2c680ea817b114c64085d1030235246c0906107a235841e585c108a6116c05e8447009a33a400b800b01ca0adc1888421025a35dc1af8cb48623024403f801b0856405c27e8352856f1c3c3f187db0fca03d476a877b0dc2392c75782ab02cb047c82540bd830241841e88d6108b6341c0268ce90122023400d845106a235dc05e82b70e1e1f6c0b280f50b5a1dea15bc09100360d446bb805b009a33a409e804f1a4601fc022800b061e0c441af8cb5025a3dd403a8cf51a7207d405d820301463454400817b0691059638787db01ea414c3bd40bd80fe002c0398cb506be1cb2002c0511ada02f400280511a8a35cc2e08d71009a339c1f88091011a11440b2871f01ea02fc3c741658b2a16cc370868707da0ea438a80f5017e1dfa05ec00500a235146b985c11ae2013c690804d19ce024404680bd04c6099c6aa8451057e0a4a05ec0bd0efa02fe2d69052817b02440468450800b01446a28d730b8235c422d8d05014a0134673813d009e3484022844707ce05943fd87ff0b223b5437186e11c96176c2eb820d04ce0dd4766860b000a02f405f86330daa125c0d8416587e201440268ce7009e34840c08d451ae2116c682813d014a35cc2e084470756114c07a81650f1e0a640288c7f002e002c07285d109860ae4768416580a2013467383f1009e34846a28d7108b6341409e80a51ae6170422383ab08a616542d986e11c9601440278d211a8a059410682031aaa3bbc69b416580a201346738d7107ce111c052813d008a05942ed8397035e1bba0b2c051009a339c07a8d7107ce111c052813d008a059415b839780a235cc63f8375072e35d4743882882cb01446b883e7014a175c1ba816487cf014402d80571ad61084679416580a20134673813d008a06bc3138051009a339c09e816487570114380871f0e261c8c2ca8ed50dc2392c34385db0bae0fb4106826706ea0eac76042f5812201fc2aa83a085e70f448444181830201441798dc1210a41da179c0510302324c6e2809100fe0bcc22a818285e701446e34269812201fc0c1ce730741060666a804f1986013465d8cc7012201143328cbf027a4244669845919a241dc66b8371066a02942e08269064e0f9c1f5818105e6060c02d8057199e32f4210904285e7013c661808f00fe083c106820319b233247728cc4830704f403d860f0c5a17d4179418199a6331c2e0804f198605ec0c181810d461b8424785b3101d0bce09e81b101ea059a0c0c183030217ca134c04f1986013465d80450e061fec1328269041a099c3058ecd0cc6001c05e80bf0652127424c909284d3187466c42658936083c30586630652001c17a82f31d9a09a413290938b6617cc37050918216423e1f187128ccb116c22e8cd30672334230eccc91c9a17943ff40038cca198c30e860b000603e2846c64b0c72071269ecd3d1a4d1bae33686eaa1171744261c55709a512fe261857d097d422600d800b0639420e2dc85fd1cfd41ae2c885d68f07024400d90828bbf013c692804d19d616b42ef85ab0bc641ac3c18d56a10f10bc2e850858036002c18d508389f60d4a840c20f040635442a88d30a0ff01441938d72a0fb16942e2507b88e6122a83cc23905d141de0289075999a0cd4665478384ce1e0a839c5a9051a1712838c0db078d41be19a831b1ac541a61269068a0db070c69d506b80a2362424d8d6ea0d311cc75985a10c69419e6a5810b19c541966808cc7009a418e0838ce2a0c3005c00580eaa0bf036c3f3505d8b52171269ec1c31a79416e218811f026941661558e9a9e8b023c03f8f44a0af0afc173505588621742829c04f009a0b3c828c24f05151c6638c870d064e1c4a827c00b00320692826c41b06a1069e10181a6a097093c152504982a603fa823c43707a941161c88332a0870be41a84c378b5a17a2613c191037104562078114856b052410882b48c830c1c2c4463d80fe01f417c803f0051143e10481b0839b012c24d805b09ae05fc0e681cf0c8218f432f8609045a143a275c38d09d60c1c1a94af58b2a165c2c78af5186e309c22382cf0bd530de2ca859715ea0b3c61b4c3b9f26409a61bc5950ad2163c2cb8593186e2bd42f485030a4a093c61d82a3054a07240888be11c9e3954820c6bd0d2d40fe07f828aa07b20fc06d896ea077013c0dd801f013140e637186a5091540de2d28e9b0a92170a81ac51d206716ac2f3503187ae0f741d7831aa05f0c4c1e386810d0a1aa43278491205b15bc130502b862640a623a848aa04f10d423550258b5a0b142f55023861e122a756d0230d5212342b3856f0b6a3ab413050238c961ba4130856b0b6940860a78faaa03f136475c85d6a03b0674130864b0c9a1aa4341848d0ada0f0280dc3130e750ef62b683bd092140663658546a02f173c09b8135006e01d280ac6770d55201623a880509b1404e23a86a30d6e1362808c50508f6136278cc06300c23c62807c2290a8940360cc848c8d9b19c436646578b56195a75ec3990a850bc61788ebca01715641214f2989f63ca2804c315200f1b6434183bea00b03ac09c50038a0617627fcc42d1ff1400602e800d00c2007c7f44fff8d52192a7f3c05d00c208e47f34ffd8b9e07ea7fbc05d00be3fda34ec5110d3a183a1a4c34706923af27fdc47509193fe6031805f088e))) (q (q (ReplayFast.packedGroup 6 0x83c69d8ee91b110e5e0278d25008a0b8416e8d3b1aae080c0538267028a1c0476041cd86f6045422e81cd1b090dee08a800301a6041c68490851ac60cd46be846308ba0f746c283e920bd0bd62bf85870515099600182f504ca0dec0848d4a86f701346714265a10a000c06982f520ca04541328d4285eb0bd46a48115066a0e5a17ac11505ea119422e8d4b1a9a0f7c38942f5809a338c08a8d0121221c4c6a583e908b235320e6c3e90e25058e21a85d081bf037c1dc9088822b0144001804d18fe351467380b7022a07346b7837b1a0a041c09e80f90c3618ac1e98d6d08be058c04e82f482c701440268ce7027a041c0b143d380a20134673813d016e041c07c861b0c5602940b143cf80b205fc2f8437b80a207346b78465009a339c1e780b706f605cc14c437b809e0144690804d19ce023403f845b02ee35c417082dd08ca051c69b8d551ada080c053826706e61c0c76641cd80a2013467381090e250456001805106f635b408a8d6f067607346ae42b5805a037a0e6c1b101a6002c81890888363006c005843306310456028837b1ada000c0268ce7016e351463f801b00160f4c07a810701e63414230845b1ae20f3c2e8811509fe0c6c26981cc822b0dcc02780511a42023c03f8443022a080c106820f1a6e381c7a18d74822b126402780511a42023c022801900f6182c312865b0c6606c469681e109d2139c6b58d75022a0ad4679829f1aa9126604780510032016402d8d2d1ad613a40f0444380fe014400580a100ea32ca0d8c17f041206c424a84cf20fd0f3e2e08407079d0f4e1e9843300a20dec6b68c7f0ba21c3c1cc871d210a1e0c6ae835b1ad50f3e84481cc86f70dec1e743d38e22014400d800b0e1e0c641868d5c879f01446b9437b812201fc1d0800300a20134673837b1a0a041c63f80d3079e117c73943cf80a20134673800b1ade0f841f98d710e221154818437b80a20134673845d08ca35c41f08d6e865301446818d07066a34120e6c05102c335cc04fcd67066a3602018c3351a45001665a83351961000e84280050006023c028804d008a12640b083d3079e198c04f8d5d1a0a339c66684650ba2051c6b6813106e632cc6b9803101420d842618d370406180a04fc663079e013404f8ce51a06051c1f484650ba235842fa81cd1acd027e04f84651a1a198c1e78268813f0bb419a837b0cc60f3c048808f008a18743148d071b02051c1f485d1026232d42618d39013e199c34f83290886125424d85d31b06152429d44c38aae398a04fc0550406027c30343d382c2421400280511a8a350c6808265866a11946a4416189324214002800300a205040b08c7b1a8a350c1bd8d4f066a0bb46a4845f04ca130c1e98cae8987024403f804500aa02743039081074109960288d45009a338c1f4837b0122023c333869f0652110c24a849b0ba6130c6a84161a10a00140018051079e198c1328d7302c209a621c826908d50bd61e98cb284cb00141e790850cc6000c21c816108d60f4c0a0804d05ea33b465c809d04c90f4e048807f07a60e8217ac005000610e40b090850cc60bd43164663802e002c22f8433086a039c30e462d879e1742314c04d19ca0cd4674461da0ee33421e7c017001616340758c7485eb173c17a846a84cb0154002908500060fa42fa837b09320fc40228c8719ae359c1e783351b0217443fd82651b1a152c3fc85b90bef3eec2a145f58b82101c6b387e7061a1f6a261c54f0a7512760268c7719ca0cd46748ced08be09a224cd085000a01440278d211a3e0cd46918d2708be013c63c8268879f005c00583cf086a039a247c6e90b710e6e2fb839a835b05ec0d643e7825201ca188c55106210cf6284849e83071bac19e4005800a006c00b800b086a10cc18c818301da334a15bc5950b6d060e00b800b01da014466683371995001600180050872119a002c09100fe001464181831b0e00161f38005210a1262002c005056e39ca1f3c051199a334c19b908519950e5e8428d428303361c19c8d80800b024403f83a0800700140288003030235bc6b6833b072d060600d800b030241bc6be418186720cdc8428d60817b1bd476a40038302001400180bc872f42146ae400387ce01fc04883a108aa01440019085072e0f4c65983371961000e1f38051009e006c00580031a420cdc18d8d1e80070f9c03f80910742421422e80510932156c2a78003091e357424d8d68891f014419b848f1a6d126602880079ae60cdc6b3400388ba01442ad854f000634d419b8d368007019402a8051009a01141018cad091e35746728d031ad20f8c085813d06fa3b0c00180070651123e0328cad00a2013419b803119ce3414085813d0c510f9e03f8091074211546418e731b0d0f4e00586d1075713fc2e8439780a2320c63f833718f9069e0e181a6869316942e142f38a4a17a205ec0511b0a35c419b8d65017a006c00583d3063102f60288d711b0a362c19c80bd1afd0016002845908be362c05ecc8504d100160c08005017a35fc19a82f31ac90c46047807f048d02f60c0800508b6114c05e833506920c441798d428693013c1798d1e8623013418882f31ace3394681813d0b8207361b883491a56082426985490f06155c6b48d5f039a34d21a4c08f00320d240f084fb09a50d2627f84d2856f005c00582b68623) (ReplayFast.packedGroup 6 0x13fc27d81af06aa0d4c30e801300f106be301866300e901c603881af09f613f43b4467386aa0d4c1d6866785f20f6a332c35506a60c147bd46638022004c319c1e1012e0d4a315c5cf0bce17b42bf829f084d18a602b805b00b21a4435b8f7309be200c2b684168c4f047c214461d8b9e186608f84270b0e0aa2301c083010a07840138352835f01c40d744dd87260da610f8098835f06bc301805b00aa0da43b18f730d7e19dc1b5830f0ea90da6301805b00aa13fc4068f730d7e19dc1b5830f0fa106be41084ff0ecd01c602b805b09ba187421c866300e20da420a8807035e19bc72586290ece047c21c85cf088e05cc41287f7026e166c0f985db05563b420d7c4dd00b6198c30185cf00aa06ba1b4c4dd0c06173c02d80550d2e19d40d7c369072a18ac319846e80e3187427e8663087213742e7805700b618a4038866f1c961a4420a8761023e06bc3ae83ad085613a47b382a70e9e0aac15f8ea30ee106be26e86150c4e173c0b9846f026e02b480b407189ba185427e860300b601541b58071062a1d72038c05b00aa180c1b4839506d60c2c27e85cf00ae016430c846f07ba03bc0a88071075a06bc6cb84e91b29187630e86628c57137430186190c561fba331c66309fa1d42331c4dd0f5d19862c082a28cab08a4173461d89ba173c30e84690c6705cc314c73d09fa1c9230ec4dd0c06186430e86270c5118ae31587ce8c5b17d42fe8e488c570fc402d805507320c341b486730cfe0f1c06d871a8c530fc402d80550f920e6418683690ce619fc1e380db0e2d185630a87628c4f0fc4301805b00aa0c541b586730ce219fc330461d8fde13f43ae461987e21374301805b00aa101c30e861909fa1d541cc830f06d219cc37286710916159c2d9876c8c33016c02a87c910221fcc1cc859506d218642d9461d80b601543e7882307320da42dc86198dca19ca30ac4fd10151376301805b00aa137430e86bb0d7e1b9433b836b06d20e5430c83990f2e173c3ec846b08ce05cc1f886151d4e1cfa30cc4dd0c3a1af437e84390c321edc28385d70b361e8a30ec05b00b23dcc7d688148c33180c26e805b00aa1afc35e86770dfa0dac1b483950732186428387d88c3310e42e787d90bae41ac2ce859b0ffa1854754846f02e61c9a305c6e50b691376301805b00aa016426e84df0d761afc37286710cee1a641b58369072a0e6430586188c3705cc813426b823e09aa30cc5cf08d6119c1f886150f2e05cc2dc873e8c17015c02d8439082a182c2ef84470e8d137602b805b00b215b423d847506ca1ea42d582bf0bd217ac28184dd0d7e1a6420b860a830b06140dc4615880e1f2418a87bc8c07180c3ee460b888e200a301c75909fa1f847b984750d7619c42ef87448c03093c14145f581b63fca2efc19d091914d620385c68a6716ac7b5450f8a06130e1628c36893b08540df44998046003c0d24443801e009418d442184e606f21f5c0ad00ed0f4e1c6821f09de14da1e7c17f0a1d0e5e01e80ec86f70c547e0432988660f5a192c5090a0e2ef2188cd811ce2361a176c3150626277a13dc42d04d70eb421342698b121b1c132c483005102962c880a4839b12ac82241cb89de0d4a0d8c18d1d0106be09380d0834f0324367418191d6067448a4167815e05dc11f8247022b10d41d5409f8a66025c29a404583b207e2018c5090bb21bec32a86a104d615bc250400588e63acc2848d9a8007164c23990390b6900060018001022a01346758337210a3392001c001022a421424e40018006034c08a8265000242140188107008a10242c6843307b60eb404f832908b6059c19a8d6507d21fc419a809100fe006c00587db06a2357c1ae840f000a0f9c678416788b60244046801b002e35fc6b083e90fe21f6c1a88d77081e0d7c67a80050252049204fc39508ca11646858269030101162e08167013d00c6842800104ca0454018871f0b82027c389845907d2362a018c701210a00041f881150006034c028804f0b621c4c38c840907d20fac21983db0b6615fc2c186e90dc213142fd8e4b0a06175c391851d0e3a150c2a28395066a00c46b2804508b6340a0c0cd8102cf1194686413d85b61592052c6010bad011608382030089028e0bd81a6808b029409e80b7008a028c0b340f98276049207bc4210249037e0e5863f1fb9028e31586270c3606bc19280f88063013c0188d1e8003000c00081150212423a000c11506f60004192871280030dec00180010e0234240278d2504ca045406f82671aae03dc0518d8681ef04546be83351ac606c423740a3827a013c69280451eaa34ec10180a30de5037e380813d009e349405b808f00fe0114359861901be3b04052809d014635f465b8d3b210a358c1768033079e361c697855b03ca090a06fc04f1a4a080c106820f1a76355c6c482db1e8a0c440c0400186f6099408a8003039a06046be833506e2358c1e981b1072e110c000814504f6355a000c0b7008a03dc76086190002185406f44439906023c0538d3b0986174213dc265088609ec8298115039a35f419a8d630006034c048808d028e3614844841908a1110e1cb837b0e150e5e046826304ca000c05b837b039a35f408a8371072e023c0278d2504ce355c16c83351ac606c423385df0dba034c0288719098a42242c183d687a7013c692808f0406)) (q (ReplayFast.packedGroup 6 0x18ae5258aa101ea21e2275c11104960aa20c9c125197a0a9a00dc01b09fe18cc0c984ff121d064e00d81930b9e3aec30182bf0b9613ac682461d8b9e1874332838d0c55341627f8a5f206a13fc7778a4f1a0a2962777c4ff14ad180e3c184ff00c617b4330838d0a46180c04c44eb8b4a1c043c785e706a613ac1828427053a1622766c1c91ec93b0e15f86608327006c27f8633032624626bbc401205d198e0e48f668327006c27f86330cc63b0c7668193123d341e68386aa8327006c27f85cb0f06173c37a89090326241c2ce824d08ea35dc35185f3074a24426bbc01b09fe35da766c01b09fe18cc4864ec3803613fc31989148cc713fc1a28ec31d9a245c331891e9dd3093c7b382b90b520a340d882829dcb06744de4ecd89fe2432761c4ff1229198e6c286bb0ce235da0c9c5af00c61ff47b384230cc6064c66780288c67173c319861c9d77048416984271d6b15fc2f54e858d5e1b82740c4730b26394a738c24d0b4217ca703c47b0a16127a6e3c19d1359371612785af050d370621185889b37024c0bb4d9581b620d238cc21f054518662d285e68037006c30c8719121210c43be86649aff1aa481446199afe186400d890f1afe186400d8d9512311dee48f877b122d365e4b48d8512c1365600d8d7f0c32365c1c4890d122a247448f86171212106c7b38d9505520a9c48386f90b0a0aac2ce85d90a06142c66c89169b2f18644868915123e16446ca86e30b6e0fd44884d958d4a35da30cc4310c31190618286409a5b025c0428d2c9b0b11ec28584d89b0719c424546338c66198c0d78d829aff006c6bf8cc5121d360e08f90049aff006c0e48345198a246466289151eca1aec338890d1aef06041bd4d758af2109a696c23f0e2518ce01180250c650ef601c80728037018c66283bd1a5a185c20d82a7055209541278d7f1aea1e3c1a9801b002608ec0d281f89aeb35dc6ba82d89aff020404a8353002601cc7f44d2d9a5a33141de8d75126934b61de8cc51aee34b433082d300c610b43be83530036026411d839f1f2a07ea696cd2d198a0ef46ba893e9a5b33141de8d75128a250c499893b08ea0c5469683f5126d35de041809704660d4c0fd801300e535d611c871303f207ec1a980391d7535c62b883c49aab0c54696c48b1ca23a9a683c683078d33d62ca8b548eab10b42e8471387021d5237ac3b50246109a306c19d1d650ef666283bd0c1a25cc0e48cc5068a11d47b286bb12b619c48118948877b0ef42168616877b183467a87190472072466283450dea258c18a899b133a164438985b70dc619f41e3825f07791c4e1fa897e877b16dc37186a50cfa0ef41df46f59eca1aec35f86710cee341c372896712d216442db8403106d1836662898f198a25bc67a8719047207540e881c9198a0d14389861708361ff430689951256263412686f5074a25ea306c3890c191c4e67a8719039233141a2895f132626542c88d2d0b6e1b8c389830d129d34b61ff894e8e330afc38c85eb08361f462c08e768c1b131c2d3860d0fa1342e1c083529a0f0c541bd836b033201940ff460d8aca0e3427581b90c19000e0018b6a9a0b0c540014d03859e16b42f54cf5998a24d40e48cc5068a24fc678c93b12663d9435d867106f606744774cd9898e1f2266ac3151cf9333e1278f9087130bfc1c483529993161c15244df89be24ea662c4310e8f047c3a34cbd824a3c92330c6610bd532d61518155024932b62a785e69933169c2624c9580c639141ea83d705f203840144c9388761042333c063005203943334c91812a0b62642c6bb190319c48144c7f818603923eac0010fa91e56000879498fb0934130435980360d6263cc58309752ef61d38bbc98ef036c76b46c98d6e1b2263ac025002603aa5dec5b70dc619f434983c11ec6034c088813886b302441ac4849816204da414c23b0ac11bd623d85990de9209634186aa901f410420b47258e4a1bea0a9c15301920492400c57107811c2e15f870a8fff04443fec2b920951fee1c685388ff31b8c2da460b8c161aea3fbc6e50b711fc637185b88fcf0aac08882a48fcb1b2c2a147e38b8234023f0c5990a12175a3e8d0730fa11f6e23a85de8fb33acc2a281c309411f460dc84be8f9f02cc12347c98b4e12ea3decdb70a8236c23ddc0db1091137e23a84df0d761c944a1478f8b4a3cd23bfc3a71ec63a541df477d9f1a3cd23bdc50b1c991dc639d86e28ed3036c419476188ea3bfa3aec01303491d660a582e68eab0e342b0471f846e07fa37ac71f09c1184637a85b6893f0c9c24f44e188f6142c27040a58a0e0292306c6110c191d3e1898e7e8e8f109c2bc85d08e5b141c75a472b9f5a141c393c6bd0dfa1762392c6e51da91c8e64a8c910baa326238fc6a70d751c762848fd68e37052c04c47199f1a17aa38bc5911ca51c5610982468e2719f435c83bf0ada137a388cf711f591c3e00087ba8e1717b42f585ab07a51c0e14a82e48e0316942f546f3843e14e2377c0010e550cf6020831a83970e340e542b58b320cf2022c4fd008902e605c82b48dd7085c7ea4627886a3d4a210c4310c4d09ae217826a831f063c21040f782ae03da36ec2191dd11b3e06490488d67057436e441f82ae107a34fc4ed1d0901e627481ed035d01de27f84fb035e01e4042807700ea1874009835680f3) (ReplayFast.packedGroup 6 0xa9415380611fe540c602f8061054d401608d8bbc98532a3408d8a8d1852045c07f4ff384aa095c0144f3f80be3cfa7f4c5970b2a2b127cac2a7054a01842c08f949fbb025c04282428fa31f447c04fd5857e0b927e1c2bf0e053ebe10981e09f2f16947c04f95857e3a341538f89843e17a2614c24f059e16b4614828a8d3f0a8c34f85889f030afc2f54f7b85f20d4a7b8c50720d53d5623d850b1f123f5a7a9c16f05cd3d1608b811b036239d2761c57f0792170a73ac2b9049e40fa715c1111c9d36fe21d906a9b2f3ef476a4d858a12150a682c391065933c6049815d1d1911f61d4843b0dfe104221ec5070b3a3b5472686e30dd21b8415682af0d7217ec7258fad09b215142a1843d08fa029c06f4cd98876175a649c3a9192532f62d4824f161b0a8c15281b1022e046c81f4a8d849e0b3c152470b849e0b3c151468b864e0ad2333c2f906ad180e345869486b31c2c761423f8b22165c586400380c6000c2c68359000608fc2c6842f0ba213fc1358918847f000c3018433080e119c1c0823f06a60eb417c80ee8c07000c2c680630c060d661ac8433047e11ac1aa8357012e0254013802500260c1417c8a8d0cce0f6c09385d109fe07845de8e8d1e4a160479a4c578b5e120c2c44c2f833a26ea614c1b1054526362c1857f13192ef615482a5043a0782546c4330c36199a4c6c1b509891dee2c282a28c07180c001842f0b1a174427f826b1239180e3bd80030b1a10bc2e884ff04d6180c2c8891508ea3bfc4754603875a10bc21381210b1a174430184ff04d6247a48bce510b65244e77f89a48fcf0be418f4603857e180a3bdc77b000609ac484478f849e0b2c151477b800617fe2c684ff210d01de020803d07b5006e3f38eae8007000c03b8a8f0036000c03b8355071a0e0427f8f81168101de03b800300361dec73a835506ae0e341838cd9070215cc3c78345152a2a346c286bb0ce217fa3fcc50b1b0a3ae47eb477b80ee000c332ca510b1613fc2e88435126918ce2c5824f0b5216222ffca8b0fb626b203bc0770c66000c00d8e7506aa0d5c04b8381071a009c183857303c217fc2b98a928bff0e041c68f670ae628f42cb8381071a15cc7b38097068a17fc0898581055204443fc86931512105c305c3a9150d17fe2b98a950c162a322b9c4ff1f0101de0018077168a000c6818ac3049a40d459f847b0036165c59d834506aa0e342f682ab16720ea436c85730be61a642ff86e1082209b41f085b280ef000c03b8b47168a164423a8eff1399182e2c8860b1b0903767e1902880ef2cf4001c0770036199406e8077206a18cc5b98b6316620c5400140dd80ee18cc06e801b0cc9037600d823f00ee0d541ab8097010a009c01280130ef601d40f080dc8efb0e9c21fc3a51851037679a858f0b0202541a2877d0b9e119c15483f10222049421f80dc8efb242421a877c8ef701dc00d835506ae3cd42c785750b02009404a834509fe174421a81250552072449d8f650d76250c49b86e51f2d19963c783548c67006c15f85ed071a0d52270c19d134d10fe21f86e30b662a0c55484df862a1dfa21fc6931ec6295206ecab3177a2a8a03bc01b1cea037427f835506ae0e340128013060e0be43328cd901d601dc55d843f09d62a944398a9d01b610ec6df443f988a2fa46178c57176a0c3421d83271c5501de1a2801b1cea03742e784ff00ee0d5404b809507020d5c0128013004e0c1c1c6866519b210fc23383f103c2138426f8633062a186c81486a30d6e361448b44df89be2a8a332c01b01ba173c1aa83810812119a319c19301d604e40888a550efe0c5452742eb98ee21ba089c1b90989037600d823f01ba0bac00d823f0226162c06e85d1086a18cc1aa44eb862a0c4c5c2411381ba006c08984ea8c53036c1e044eb847e0bae332861b1231044e00d80dd047e044c175801b047e13ac4cd861b16e513ae00d859118ee08fc1aa838d1f02224a175c9890c362d6a089c99d0c362dd206ec0dd003639d40318345022608fc332861b06aa0d5c04b8095071a009c012830719b2078409281811d1a0aa42b185810b8e0fc41758475091a1a8c35b8d971aaa0e9c48942eb932a261c175898c89c329ec1758a7e89bf2ab4175c3a708f6142c2cc8d8509c21aec37c86a71a0a1762089c0dd0b16006c1a285d106aa0d5c04b809507020e340128f81086a064c0e48cf081bb006c11f811301b908fe1c0835481bb39d41a2835506ae025c0428095071a1c4c013802505d60c1c0f0843f01ba297c30d891c81bb08fc06e8f671db2186c09282a9054e160415584c50ef5037606e83f108ce10d40c9423f847e186c489443f923e409c0b98a608227006c275834506aa0d5c04b809507020e3401282eb1f02044c5af83a716ce2cd44a18d55086a3eba089ccbd01ba0fc423384350326072426f40dd874e16447538f6d0dc61b8434a867d0c5210447b183c1087e037406b825b02261b54312847d08ea1e9c0044cbd997a0fc42338435127113ae00d835507020e347c08b7b16c20e9c59b8b69164e0ffc6aa44e188f60e9c34986b90daa3d8c27584e09e87142c2cc85d69ddf09348494ebb8b6e1b8c352902b14d135fe18a873a9aab0c54696cd7f0d020efa682c2ab04960a8a65ecb5708ea355459646659a5a0d52319c38d1f0224fa275c1c909d5)))) (q (q (q (ReplayFast.packedGroup 6 0x8d479381e10c36006474c472d954e2aac3968a9305561952305ca510c16093c45f8ecd2219182e30588bf14a243045308a550b224252865c21705b1182e45f860b214e1874886460b9682187445f84750c162a22853c5ad059e2c327decf7f21c1182e3058eef185228f2741c2cf186d34b62d784bc9527141c7de8ea6950f0ea474148bf886a2a1c125857b0b02095c12788bf1a5a174452f81731aaa2a4c7ec8ab908ea2aa41d390a5200e2afc2ce8a48a14b0c5489c4fd982e610d46edc11f217d355615f82e70a9a17a2696ca870af610d488e4b7f810601d245fc4350c2e140418b824f04ae15ec6ed8d2d02e642fc0d08111053a047c5bf82e71e4e22fc30d83a70872104c34a867f1dba0f0418a831301b6226a696ca5b1d9a295452883a71aaa34b41898a629bef0a3c2e24ddb886a185c280913d086a185c280824f04ae376c85f829d21da3a6a6edc24f0b023edc21a82571bb6160422d8df70e02002c14e90a49d9b095c2c38435023e3e842158445214d3ae614e90be9bef05ac22d91349bb700340758f3e97eb111c7d04a9581b640ba3f2c6a50fc92a1e7ec8a87152a43046ed8c3d17ea31c462783a5062a10ec1df867b0d22104c0888eb89bb7376c75c81111bee3b345544df797ce2f8c7c4843b08261a5433f85f51169376e62a8ecd17f52a567ec8a93150f43d47748eb90222047c0d0831716fe22fc1d38a8709d62aec76e867b0d22104c21d8a9c950f3b345428a79074e10ec6ed48bf917e2a1c54a843b0752104c89b869496ff2a245bf90cb143a06746f48df50b8237da865ca9716fe432a87aceb90222047c87a8aa516822aec5a783a70876104c34a867f1dba440e18a8a80917f22fc60d50f59d72047c52a90f516723b3459550f59d7204441d49141087643d476684130d2a19fc76e8313162943d688190f51979440e1d49102a2832d1c7668b369d7310d475c4cf1822e33c2347c59b0d1e175a86ac111228217d2600c59b0b3a2bda45fcc0115da22fc21d83a921a9450674a8412a15f42bc5a74ed38b3610ec1d48ed30bad44fe0428450a27b05cc15f82e70a9a3a6a89dc2d3022e0a9289cc313171144de23a90eb1479440e5948b4115862ce472784752205376e20986950cfe3b741898ad121aa226a5bfc31516fd37466e885c11bb5402616885230bd13f668028435201205cc15f82e70546084c0f080111fb203ac09d50a3889617b2804d00914b629447668a4ea013297c30e90a3154a29045448a9714f611d412685a3074a40225bfc31316fd44d621a8f9f0bcd3f0e0b98fc28c170e9c3054f89874e0ea4601474785a23e24151461d886a111c210861d0e8d443e21b83d6a0834104727443d857e3e542f48117221d029623a8eef014a103421e51339dfe26b2898ca41147a31dc430512f9d120ba2525caa10752292a896d1151529424e1d39092a2571364820841484cb12041325129823e0a9200dc43b00351a3e34783eea24f1c947b8512588ea448c6148a60a247294c1d48eef146d44861d3801b8dc61b843498e4b0036104a88fc58d223b14042e846118b221842247c48f0919446e10280a70c8544661d28eeea22f0ea4888511595560e9c525ceef1495444e1c484c4a22309342ce86a6a183047c8608bbca21f148487f510d94b6295451b910b88ea0e9c77751098a3a40d42af8f1d0ab93f1e0888fc6891f1aa42475107990a4382728ce510b71037e10080de9ddf165c77751058392140c26d5103a1d61a52880c25f0b6639467288ffaa1ab168c86a50c78b4e131c2e24fc1a18e3f021bdc63506f5435607a90d48db3168c12686d8a1ff148c74490fd9ea6026287dc31506262e1a87cc321097543de1878d5ea1ab435420946db8db61a8a87ac2ab21e51a6e1d4843b0825110603d869b088135de06d8d76a1e7166c1d4843b1da6176a878c34b192540160119004a1df0c4c80350ed8a920a3c83e49b1833a26c2860c431218143ae12685a30d4d43a67c581010046095c5de50e78a0e175c872cecb1ff53ae68608bbc8bbb438475c85dca1c70c4c5eb47278e4e438623a84da9fbf3f7c5de50df8d9a151a86ec21f1d35436e23d85a10a0a43660d584a0a1af3a6c1c98700a1ab180c1f750d3a0821362868c027076d433e1e2882520513fb621b811f1fd943361a58362a1970e946964ecd86960c5476e877f0d02044435e8ecd055143262d28fb6a18f1a4435150c5862a3b74861c82509254306008802321491c161cc83628d2f1c1434b50bf826a04dc85ec03701d542ee1118c26a1730e9480350b78a0610e430c50b5819a0402859c5ab0bd141662819058a163141c6cb50af88761a4420950ad8022008c07550ab807604e2854c2770545429e1a98013214b03ac84748198552206415250a3859e32f2850c5070b3a175a7cac2bf1f29427e16c8e8ca13b0e2c1a9509b861a39fa84cc083202d425e0c38faea12b31dc43150918b0217a2758c6750d0118961ff830d1d623b72004c6250011423e09a8139015201d2844c3a71c9d42062838542a0ff095415140318b3a00c2678c08719e141de000870c802b017c00a9038a0df3fcc151401f80be007c5de506587163dea830c35507160e3430c505f88f6141426d45f7873217da23ec34b08f9414e0a78134a0930a8c1739043842640fe0558242a073) (ReplayFast.packedGroup 6 0x3bbe1938c429dd314542794ecd80be01841544e099c12384c2ea8e169cf3018c73c4a4582ba0a9208ec11d14893b0e109821909e53aee1558e4c9d33008c7af4e8d85720a5273cc2f9005138967128cd29ceb08e40ff4e2599d638860838d089c0b0a5483c4ded89ae073a6efc30506a10c262c3858506113756040913e951f08840dd43b5844a14f2177c431076a04741778431151e109c1a9811d1cdd10fe7c4843f1819046608c84269aab00045de8740992b16bc64a8588977b2ef46874d2f850e33c60668588992b094464a4cbd8106021429e4bbd977a34c264ac2530051310667683e91ae5300e11181ba980315a41df4bbd83863472301c2490c052dfe01f80ea961b16a45484abb886a185a555c0c5018e1622552c4fd0c2d2a4e2c88c009523094c1414a8f88621092543c0c3026d292e0368136948b0ed421348b98752105a392c72520d5222615d8f1e8f07045c153476b89fa058a31ec06d046e07ea31cc63d0c7210041f9888a8c7b2ce458b83fb1111180e3018b44849309241fa82490806222a31cc88507ee2c62315cfa1084218761d98352814b3ef440d401f814a007c20083f7174d180e5a983f7112d10f61ff84051171095612a8a67080a21aa12ac3f907fa2192124cb1707f22ce211fc11708a1029660188c107f62e6200fc8a707e62332004c435014a163400481730ba20924280843d003e093c7b387fd057240140d8811705ce39d41148f270aae163c2d781a10c3610e411f85b70dc61ba437086a50c72392c12a89b7033a071a12ac4751e861daa11fcee51a35007e00f843d04aa16442db86e10d0e08fc5528a450b22292a11fc5910b6e1b8c3528a911472298c4328a69047e299a12acabb08ea180a00fc43d086a16342e88173075a047c135861d006a04d480b843919e2095412b87830c7a038c07f8c95003e0aac3088a850c5629d41878ce494972a743ad88728c07292c5554249886a02942c680090ba205cc2808249049e3d9c15c8ee90c3a0b9c11a81e10022009c18d835715522a0c53990f706962ae2124c009086a02942c685d10a0210f40b9824908de0e7c80b811f150d092621e8407151e161c301840721d210d42c685d104920f4454f8a8310ee29cc1878ce501ea2922547c61d0c072ae45548abf153e2a0c5248877047f168c1d4834b08761d6c30184108013029421a8009047e161c1278a8f07ae0f54071831b05f200d45494a8f847e093c2c38009014a163421a85d11526047c399826b17ea33c422d9099213d29ee565889301ea2d3a11fc0a500122a3c30e8a9314b616e43708e4b0dc61ae43528475047e16447aa876b0b5e2c3415585db149a408c53d843b14f12a4e5498a69164211d48914a8f80120294853861d151e2a4e2dc86e30d4a296c548c475204629ec53c8a3b07523bba547c5d3014a18740048a69224a296a53fc475204528f62c8859518811dae536902314fd08fe542902314e900260528435047e00242c3858104aa093c1eb80e31f6e0a4c3b58a83192a388401a8ab906962aa201ac11f0855002652f8009047e28f4052858d0c3a10d42e88a8f06520f7401a857f075e3b0c7db83570a9232f414f8a5b1af2362426b8d2e951f187454381271cf2138468b4a87886a11a42378cf1073a114251eca3d14bd18761d6811f177a009c30e439b8a820e6a51ec4350a02185a40bcfc11c9d187621a826b05df205c2154249823e092200fc11f0e6609ac22d8435026e2dfc74640198106020416c4009814a163421a85d1047e2a1c00480190b0e160412a83d7201217a40f0854b147a0a9a00cc4350b1a17440049037214e0a4c6a540098b1a10d42e882cf05a6432400485870b02095c14d8bf5151e041422586b306aa0bba004c2d305a210d42c6801f001218741eb8019024e11a423790851ed1006616982d1086a2ef47ef80190bc61c0c233461d801210d416782d3200a041430e858d219217442bf83af079a2a3c1ab86b3006a0a7c177c2931baa38947108e0509ae2c2c61e80f511c500d621a8bbd0022423a004c435059e0b4c80281050c3a007c168858d0ba20f541ee857f075e0d5c5478fb7052637547108e1100b60bbc004812708de1f547b44009808e39e45de8ddf1bda05e47d880bb006a0022547c4670a96179a543c435223e029251ec12708dd22fe233846f08963e4a184c3091fe51cb617b832e8e070e741cf8fbe8c1711d426c423f814a101c52f40a58c1608fc052824f0e0508fe305872d014b029445f8a3d151e08fc2d986e322061cea51ec8bf0c16244e2d88fc28eb710ec543443d82e610d421e857b0b0235542e8472d849e3a62052c4750c1605cc45f8435014a092c2bd858104ae093c2e8872d1aaa3f643ad912d0b22424c75d475b849e11d451e859722651cb621a80a50af64472052c4750c1622fc86080a5087a1c0c89685910e5a3aec88589128e5b164423a91328e0740140b984351ece0ae41738235047a078400880eb00ea04ea21ecff702e60afc54982a305ce15d411a843d00320782052c60b218211d40b988bf0e063a6405291150e5a16441d38eef2261029623a8a8915221d6c51e80a522593a6680281731ece0ae4173821303c24124614c01101d63d5a381c60b02e622fc2d882bf18521c0a553c3a514192a4e7fb8173086a44ec15f82a305ce)) (q (ReplayFast.packedGroup 6 0x9dc61351558a4a130a7e8c3931fa1454e2928618a1bf437c249515187260e2c7ae4a4582ae291269ecd3d1a35453e023804b19cd421e2c690869e3b186478e8e9aa29b10b421a81249f0b10dc7c2514b80721b4236dc3a708ea0c54245834b0db5452601f83d4a28f0ea47fa4dc19b820aa2067c4fd03b20a9c1518585019e03dc27b465f88fe197a8a2c0c3018e109a8a1c43707b5450628a8f5ca27f018410f90089d773aec474513d813e14dc1c985eaa2730e0c19851379fbe17aa89ac467016211a2899c4070b852b9e5738546a2630674521512d844a14e2892cce1021634ea891cd170216337213ec1bf037609f40c8511f8046039288ec02106353d062198f4082b710cc22c815b07ae0ec407f511b8816049288ac5b109a5443604080950741442e77c8f67052944260ad8102a20713f455d418d831a086c0dc50f7829a04d287ac2191dea397a876c047009209ba874c4ff03f143562168447084d43060608100a14f088c0df509f82b2040a2fec67d0be90ade2fe82b6a1330e2c1a84fd98a0e1f947fd4fbb87320c3c2a186cd09151e2e726878b1b2d3ee628380dd0c160d6c2a1478b85561e2a7adc14906e63d6a7c2ce4507a93dbe389851909e13db61b981492235060e0c185b29dd3140c2b94ec1854e0b9c0a590089d771c747658eb28c87029c1b98642901311d435486bd10121232755c5071d760b9c1148d969cf3010473c4e1d8936387271fc6a50cfa124c12f83c48bf316742fc8ea287d70e041f58073002600e402283529c7713bc3794e398a2e157a71bc51709e5378e23f87849617047c6644b058b0215fc08f8f6f1f412bee1a284f095e716b414a4aed8a8a2b9e7dd85b4820f041c6864881849e3e0a404d0e1033207240fc47d989fe08e42af478b84520b8a3c4c4730df21bec37e86a50d4217ec3ec47878f0a07643bd478589fa3e12344c4b9180500162cc80048cbf13ec7744035886200d208ec4310239104e2178808877f011c76040c5846e08c404c40a39f72028c3038afb125a409c57983a9086a11bc1f88439077e2c2c32f86950826044409a8acb018a39da32fc5951ed9181e2168fd8877f0efc56586070b4a114c7c043bf8c0e2bcc2038aed074a2b740518fb908d610e42238afb077e104c34a867f21362b9a1dfc78b089a1e1c1df844b01322b2c7dc81110901039e01f8e7b01cd181e0518fb90c0e11ba240c2bf05ce08dc7ca43bf8b4a028c7dc8093068e111c24085e5077e11bc21a9048877f12042988b05068e2bcc2238afb075210e41f8840715ba2bb41df86891d55120604b80830f161e1c32f8e9a87db120419643478b4a179c112870081472b9c84c839511021e2c3c38af301460e7c56e83ed07f63e6c2a7851d089a2c141988327068e16942e1840715da0c3484d86810cd638fa346ce7b16fd0d1e4408af315ba0fec71c8e3b08120d1c7c58c40868f38ec6f1827b15f60d542078e3681470fb42818b0915e642641ca888115ba0e843c280830102026c0598b0b0a6e040c051840715da426c34085fb0a85028e4408b090a062b743c28b0b07f616ac24a87890d1a17ac2238afb06aa170c2568afd061e3a5c6bc8d3b1a4a0d0c0798347014619a484ac6a509251e162a18fbb1c911a367dc88811c4a179423484330a2710d407443ed8a2642643c58787073e0fb422c865f0bd90fb67dc83ed089a11a4303c43512590fb656e87870f16220484c8af307f6181c5858595073e0e5404c82d10bda195c21c8447160a2bec19383a907da42543464607873e169474d86191fbe11647db4513a13e220430c845915e6426456e83fb0c0e144a32fcfdf1595181e24a8af315ba0cc41938d6e8a27186422c8881089a040c84c844706aa2bec3c587871d363c7457985d30f121e1456e83a101363a5c6c48d3b1af203cc10383470c0e197c289509f96122bcc84c83951102174c3c48785161616541fe85b30dc61ba437086930bf61a1c2a18547040e427c2f38439088e2bec1d483ed07de10441bb80f3214e144c32f860701360e82853c6871d562b7284fc5ab160a0e545858af30b2a22041fe85b30dd219ac56e8327068142661ca888108960e1c2f3861920662b74579858f16162c141fd83270b661ba484ac66b0681424e2d585310bd13d467a885eca11f442432b506b807e0c621dfc67d077e0c345735063889a11aa804c0b11d9d3ee65658fb91f023ee43c587870896418c56581752011418e8359063052542160e882a6a0c7111c225844d1f721e2c3c39062a0d7111c22d844b089a3ee43c587870b8e2b2c831c17502e60b7404c90498bd2087c3a382a7019e04927dcc5a5161616ac582858f0b6a1b8c3528afd1f722b9c8118adc9f3714847cd50099fbe17a42f582e505c63f4610c8fd09fbf0b241638098818b16043c58787018a3f7c804892ca0730b1c2f482191da140260b9844d08660afc7ea85e91da2086477d846f080e0a52802c17505cd3f7e2c08f80818b16047c08aed018a10e42238afb15e603a421a817301d60e9c01b813721aa22027ecc44708d53f0e7b382b903c60b9a38fc06d0e3d3f0604180850a713efe04980950a71005602f8061010e02247928014896f12dc2c44fbd82e63d5a7c4c3a707893d7e09d813701863ed27aac029023640e27a1c51b09e53c7e6809063198d) (ReplayFast.packedGroup 6 0x1e14900919c84130c3c38241cf873e15820bfc17f0412073a784c1d91e111d7e02e81f70ebd137603084dc89b30d6c26c4f79857e0a8a70ec0031ef137f67138e1d1bf921168d788449fa33fcc40c47578bd23f442f547538eae1d4a906c3151a0e122a905c5810b0a12f2904c4732045481e2d684470bd5481616a9092a4074754262511d801a4472900c38d06a132ee0858cbaa3ff01740fb51fd8376280c10a81f6a3f71eec4bc40ed804a004c07651f9a26a05dc23451f7815205da8b6d16d108d47d67258fd6a3e3110c1ed427f8b0a160425e827f0bd12c4e54985a31625227e058889e8193094c06443eb815a0faa7b7c4fb1edd0bbe01182ee9d2310cc74851c58aee47c2821c1e5208509160598244a1d308e48744e3b871a38ea71bc4fb1c6d005601080149ceb13fc73a4f79885e3de28d4c1272389450627d9140a0930b448244f9f886a3e7a177c00f05dd1d6e2cd875a9c4304247104015801a005200fc3c1003d0bde17b830107b50da627884f707220da27fec1a1034a061c7fe43e781520f9a6ddc0e501d200fc209469d8292175434e4d5d9aba36ec19c83371ac135768d48d5d067635b28f9c433080e119a8f8c57d0b0a47028f7c0e301c209928f6c221037d1dc63b885b8a3d710e413551e989fe3cf2251c5a3064e11cc0d584a2a3cf0aac74f51e58a3a130a8f1d025052945ce27f82391dd639d27c2c28d1f4d3b1e28487890fc13a4620383d68183101c07f80c1019a0ca26e7c6cf0ff931c621a8ec71f4d31be21a8e90980b00fc5c6d1b1063529be21a917285130ffc1444a6d88e6436244fc3871fa51f9622386188eaf1d5c635850b18dd1d5e283850918d11d4e6368c730a0a31c2322cc050806233a2b3c5070fca40a221ec4f709e2087c29d43c187820fe421e43c187820ff42018b8c878322741fa889e832f26a40cb91e50c9a1a0c32586a901a629ac0ce85df1d6615b453685a70b860fc41e0913314c9065e8f286450ca2192c35491e3147209343ab875314d606742ef8ffb092611c42b38a6f0616242c531831514ca038c21b886514ce430407a8dcf04de17040d483d51f0a161c0ef8196a3cb478c51c824d01a609840ce8a6a863b00fc1e8831ca3c729348d3c28d049e0ae48d387fca3c3101c2e450418696410426c50fb857e0bb61768f808c6f18dc0e2500388e2159c80184f298f315fc63c4eeb8342069427f8eea9e1b3c2c7864bd3a1f62e5c1878bd2a3bf05742f28435026e0e4c8eec11f08a1476e63a8350a3b315342e851d7895a429a4fac5ab089614bc2f342ed85ca0b8c7e885e8832b0bb40ca89f4863b31d418e51d59e720cb26cdc0831b3506560ca82ed061a279a176c2ed0329474e8508ecb9d9640a28e8c50721c1473e2d585eaa39b0e041a851cb826e00dc09a51c9807a00e409c42f180b60bc28e3c0c30249471606191c3829604928e0cf39065d46fe08f905b1fb604da08cc4490231423e2d585a5099d33fe263908e99f733ec67f81c319f9405e27f9016a37b13f40ec81fca05b1a94323902d091946ee15f90d6a373145c2f440c98ffa3d9c15c80c914060a2a8dbc5151bc546d627f82390ac93c5e28d8f1689170c5424551b3836239528d8c025002603928d7c0db12e93f3e031838b1f9d46b66a58ce30212331a8d5c23905c546a66dd8d6ea34f16a48d2c6cf0509468e27f83a0882b0d2c37f8414a0cf419c680401b8752006a8d0c3f519a9467e27e916703f2140c807519d89fa076427b4fd3844a3f4a8c4c0e91e3d091610c8553048918fe04f853b071a13da105c0590c1e18fc1054191832206ea0e6c2f7039937b60598dec9d9f17946ea4c5788160d5a25bc0cb054912d625a84b6931b09444c68c569bdb0864767420b841637b27d8c43307b533c60658cf09e6b4624228441b9e72395a1e9c14f02cd078610f838d09de0f4c1a98355004e106c1d581e08c47188c7d84e4780da04ea6e4c0991f363cd41c285609b77358c19a8d7c9b27391c5814d91802201cc0fb490f905e036c4874119886204626c7cd8f1b751a263448dc906be364a344c36106b6364225cc0db11610cce1c886890972009c199519b88963cd2647c25f191d31ee11c858b18f532961488ca4a3330aa40aa82a2a32f210406d8970a32b162414d84f6a3270664022519183760a2a8c7c4530c2d400627f9000a31b0e941fa83c09e4301740308f20a1a70d2c86984109e3313f478c518b8b02161425d43779e8e1592178c37705e14626216842a9e47018402f8f22a11b4234130518789fe185a8c2c3a9069643ac35d84d8922f165448b9028a307079410b82a902aa02628c0c1d9008a45fe0fe80ab00e545f618a9028a2f726540ce8904a02b0db480a8492a2f3047c3fe4c7b853231ea87ec0c521f922ae18788aaa2ef02b41c083a0a2eb097c740517382e611a28b8c1d91ecd45be31a848a9e8715dc2e58f42a2db036c4bb516b815a11ba8b4c4730b263bfa72ac5af0515203e895834b1caa15b4407512b869644aa872d0e51035459e27e847f09e545968128fd1098543662d090d89c1737f46eb82671c15458e0a8814b0fa14586150841f0d3d457e03681fe901308a44044f3d8b1a3cf2697c18d09890a1e141828702b234bc07f515d857e0b8a8adc1d505511bde00886f6a2b302b47fe51578442))) (q (q (ReplayFast.packedGroup 6 0x3cf458e87990a02434486447998e822c6c21b8b15080e1e647cd843916320ea479e84fd164211d48698503219239461678e9a97eb2fd45264e499772228c1fe8b9e97eb065c58e8b25110a10dc2c685d117ea2c6427e8b1b0b2a0ff472483a916421b8c23a86d51ca1402e1fe8b7c97eb0eb45fa4f9b8b4a227c30c4c7780760c6a3e0c5830b0e480a34fc09320150ade0aa9052832f0adc63b8197057e40c474d87010903113485190051f35065e15b82bf18ee1c0474d91bb0b4a162c81881e1089a065c824809902ea0b9c062869f090214943e0918f017d065e15b82bf18ee1c0422690312376169481c8ed121fa02640d080ab032e3ef263bc2b7057e31dc5c88b99246a195c5c9916913c148d62048c77056e2524718c2bf206205cc71882e6a14708f491c4c77856e31dc85182bf0cae48d491d8294a1470afc818915d1faa08f411a816d1f36428c04c523b83c216b43fe9025019211340925235857e40c40b982e7046a48d291cce891f36428a63bc01f18ed48de2c08f789c6310d4537921908de112c04183a08d3f107c09282570d3d31de63b82b709a648dc18b8409214a38c291bc2bf206205cc7d3923720ad190e82180ab1ef2090c2c08642a46f10d40b98409052a29bc23784c3089a37b291ac409243329bc45f844d1df531de15b81e117722e7c5d5859518ee228a0f0c44703c122fe21a88be856f0adc58b4dd981ea3762000c0012431137600084dc8e37000438d50bb800242ea44fc001113d1d5e00087569fa300047e8436980020da28f7c00123dd31c60008c7085db00041764f0d80023c327e7c0011f9d30ee0008c3a84cb00041324cff800233fa745c0011d153c5e0008f169d8b00047624e79800239e26f6c0011bd93f4e0008fd29b9300046e451838002460a87ec00121f932560008c94a217000488551658002459289bc001226d3c760008f1ca27f000489f506f800241ba062c00101893f7e0008fdea01300048044f9b80023e6a760c0011d813d560008f5486130004184488980022222381c0010e0543fe00090fea25f00048974ff380023fca134c00104d1408600090209df3000477c4fab80023eaa375c0010dd508ee000823a9ec300047b04f9380023e4a7cfc0011f3d39a60008e689e0300047804efb80023bea744c0011d1102660008098805300040144e4580023912916c51703b248b2919c6b90d6148b62fb85e6a2a310d408a87cd00110ade58e82b71262221458a8315163217d434086a920f62c7c4fa9151220629328a8cb15164238e458d862b888e18aa868c2cf0e16139c74d50b7862a226a66ac7150f0922fe00088be856f2c6458e801f162a2c9415b8cd48c3b111c86a861d0851429618a8946a13339ac26250778a2e3c1c2f3857f0afa109c14f8e369eef3ddc377506984f2427a827c0010c3637b4764500b800202548868c3a891715b424546d584b21b527d1cd7f1f453fbe0ce90689ed3194c74f48098bf620242a247f78fee1a52414c00123363da44144f2b815604da2fbcf2b0bee38da72ec4fb08fe45048a88e5d1fde0d421e9c4cf07a53fbe01381129e170d2c4024e39862a0d2c36d90b7100937c601190d08fe335fc3f84de1899a41f2179c5ab05e534b605683a099e3103c6f0477b83b21dec8ce4b0b8b1a047c7f6905509d20a9a3eacb0b00691f1e2c38034883348b420c47c19d36139c1534795973242945dc4777885a145c27d8f8d0ddd1d062d2842f080e1c3a38ac0011e151c3e00084471ff2227c377444187d21102386c5251bc51bbe22385e68c870b4429685e88bef121484c43d389f638e20f0cf810aea15fc15f91cf0bda19843e8842d03c210920dac44708d105962929032817f13341a440918296049c0bb408f84ee0632046c2df07a501460578714809f06d4696404d8bee16ca005ccf101fd000683b80010f82002c0008795009e0a34827804d0e821ddc3e380f5033a337200bcfef18f9002e0288795009e005c00584070b8e02342bf817301ca0ca2028c00100a21c32046c04d20ce41da03fc6430a85013e3ea804f00fe1e5400b800b052a03ac6f881730ddd013e219858d00fe0a54827804f2116353a03fc0bf20ee1c3c048808d246601fc22881650ddd01fe219858d0dde1e54048808f00fe05cc81385d105ce468c805523385721e52387c70f08061e5420486ef02e6013400b800b01d63892915c43914dd00c60d58030a24b13f4279512384522b9a028c70f00021f04028804d002e002c0758df1235a036c22d922a8feb10bc3fa4cfb99f6449408591230386337a918c2ab225148be2058350a45b116c82d522b9b4636bc1f48db4a3170f445bf4df1809a3c7c83b4d558b4e171a027c04f1aa937962cb8aec893737ac6f2849b1be143ee2198466949705bc52550ab807e42aa7d4c4fd1f523eca85dc2bf206243ea260c5850b02161c26090bb231548a6884909f0e01136626c8542a44f0b3c8dc5225833a37ba38dc05f0e35488e2168433076d48862e68466a43f13f47ae441d883a0e2c6ef4f59840e3d62288c375040e1504288521d98ba311c609908917d5486e21983dca43339141ed52178bd21142034c02d00d14856237815108cd484e1e68e66913f17ac234889f08cd4416167870b220a17a2908d19d071a1e12907c0390349464e1149192a35f) (ReplayFast.packedGroup 6 0x3b4281fc50321f140ce10b903e9877047c40c453193ea40cc2988c3a904320847b9880c8653040486083b10651270e2cb89c28e1f16ac38751cf857e473a7a8cf5105cd36ee0618dbaa47302b478c4af18b2a165c5785237870e14e2905c5870b02309c9055017a0fe2e0a260c57b0981153604082c902d2405c17381570a9a17b2240c5e509013fd61d38ff48d3b305c20188de86ff0dfc34e4eb19d620daa78ccf1903f148d644482e6a45702a40fd5225852a42ea907cdd508d547c614a8fa6a3df10cc1d551b381d232a2828c6cf20a141168228f310bcd40160629004a34b00e401e813aa3270b542918c36900316dc371867d0c8e2004130518f940e0fd450a5149818e2dfa891c24f00353e76049808104853d6e06182a49e3742740014f19877a07ea713c5ad0e1606c43c949e58b5a0b5c4f24de5849e0ae43fe8f6702a646ca6c2c58d1c8a32525d9c2d501310b2e1658bb297830b341524bb3859a02625c9c4370b0647bc1eb47978d9e0a9225fc24f0f2d12f604c914d1f390fb625f84bd071e0fb25c1c1f9241e07ea58fc39d01312c2e8a483d695eb173c23748c3880a2ea2322c64507ea0ff44614add82ba026251ecaf514792b6e812839309851fc60c38f668e1f10b438747b985720b923cbd1a505491dd6127877505491e4e1278a8d059e1dd6367828a89d70e4c87e42af8a6214bc04c40df8586026203fc0df0f2e1e4c03f8a71055e242c00483f102f90abe0cb8793231e1b84343865101be1e5c03f82af121628e4126817d07e22194533875b1d3e29a41558b0a855f242c0be83f114ca1fc453141f18556400a0bec173086a16448f8846f05560e548918ed081bf07c44aa84eb0f261e5c0cb918f0dd217ec3ba81f10dc2392c37186b90d4a254c2c88507224e03747fd91d11036182c2a2854306e605f415780a706b61ee406f44eb832e1e4c8c786e90bf601fc56d87930f2e065c8c781f109d6254256dc1d91bc6467c28185451c9a08a41558f09054e0b9c01c83e689d71ba42fd86e30d4a142475991930a8907c63c987970b2213ac0f884370b1a174427e89eb978611d43bcceff13d50c96037831a83e301fc192877903e11e0e069914283e313ac21b858d00fe1e4c3cb81730ba23aac26989e9052a48940f88ec8864b13ac21b858d0f26065c26487ed064a027c14a8e2689d7065c8c786e30f2e13ac5cb9235172e2f4c39d44eb832e1e4c8c786e11c961ba42fd86e30f2e13ac03f47799e321e0a275c5911fee10d40b98eab15b63b44114854515ce14241ca846f07e21de43c18b9509d61cea56dc1731d563fdc155871d23e20fc43bc8783172a1fc45c2477997261fc45c1477595be1dd43bc8adb1583151472687250a8608140538f5a91732224837478389fa07646f1863d0f051e5e3c9807f032e463c5db86e11c961ba42fd8591129e29ac3cb8bb50a0e206c2a282ab04523b423cbc7cb09fa076431e879717661f866f187838a4e14a4444878301311e5e3708e4b0dd217ec3f08d8508720e5430d4793832e2eec571918f0dc61a943cb8bc10d26165c4ac88b9173610dc9158a751d5a3f147fd80d306162f1c1ed8587075a1e4c5d848b9a4563f1418a8b8a8f2f11cc2ef89ee8f27378c27e81d91f66149c2948f1b02220d1445c8ba880ff24c456e8b1d08322b042cb8b230f2e1e4c5268b1f055e0ab403f8b27164101fe76a86e90bf61b8c3528507224e1f6c03f8de4964f13f479e4add963a10645608b2715b948d61fa8ba4964f047c2cb8ed50dc61ae45918a4d163e0aac3ea82a7068a07240ec8f6516412c7e76a86e11c96393438e881b0a062c7c6f18b2095bb3b543718b1b162e0e9c71f8315162910660cb8b2684d710641354adb8a0614242838adb1bc62b72915c19d13dd480e14a8c708bf303d421d85f89013141c4044c7182e63fdc6388a6ea3e348ac05e518f8b6a3b542cb8ae2a27b149c2948098a13342647ae50378b4a163421984072266152673286171ce615242b190369e6f0ea479b4e0f83f639b49074001888600021e5c2bf0b5a409426191611ecd065e70783cb032e44f415f90310b1a10cc0f087cd1f2a463c8518ed123b3034409291c723e1463e15f844d22c617b48ec82e6a27b065c1e58e3189fe3d0270ec777088e3872707c931032e0f2c8f48a4c8797065c7078e310866101c1e58741017e27d477dc2bf20623e6c22685a5057e412404c817508de0b9c0598efb1df248dc8244f49a27a17a2718c3cb1c62255c707890b057e3d244a885ab0e1a42ec2f489530a0611d414a88f11ece177c0e491058d461adc8704f4988e6164c77f88f09c630f2c4a74e1f9c8a0f5a0ffc5cf03fd227e44f85e69c1f0f2c4984da181063d22579c14d02051e66042809502ed0f2e3cc8e31032e101c1e54643822e03121e8c5ad22090f2e3cc82bf2062065c21b858d0ba23684280864302e63f5409d80e101c60f441e5871515e60afc8188f810bd2162429284e51e1e0c22321c1730c86415a6d0c799032e10dc2c685d11c1e3f5482b81e71b41383e0b987989b431c2c14a4d9f857e07cc0f6905702520a9a1afc35f1b3b367c1ae835b1b39367e70683611b3d0d7e6d08e1f06be383a868c44d0a6e17b24f2c44d0bd5277e4f389df13d23c2c4f25053889a03125fac2951d911e665fa8197080e)) (q (ReplayFast.packedGroup 6 0x1ad455749b38a123af235aced50dd21ad42c88e07153124661878a748c2324644d989bd0b620a5430888ea936726f44d6ced50dc626cc35289ab135a122e18a848a9233290c21a89190b622ad40ce82951d9232848458dee9487246448f491b862a0c3c87b4919923249e2308cc711f4e3b241f88610923316c448c8255052a3e9c76486118556184421c8f3d0c36156479049199daa1b8c52186e90cd62434219858d0d4a479c1f8890b061e29fc48c83430f9a0e6448d51e78b620a5412a8d4a94873b5437086510b62290c126891502e60a544378a9923ce0b9293cced50dc629dc938501b862a124a53bc6a514ee49e453183ff203529de532819d14ee124a93cc315033a124a938ced50dc619f45458a7d14d6426c54c439b9daa1b8c938890d061e242a103c207073549de14a82e2a4eb40c4172816d1d1149ce0df822105c548d67449234a4e31a940c08492a1070ffc8415227859e12fa7a7c5ad244d3d2e2f38f4f204d2bee7a5846e919f3af4382850315f51c661678c370e323d22461c8c307fa0fe445448c39186233a937cd211a2549b656d85ad0ffa045c88590baa4d73ebc7b3500b881229ba548c433241d0a065488eed050108361068405201549a616284c315b62794802852aa4cf0b142d682eca4cb160481c4f51873a3d423c5c2950f15498e14a8d4ea4c30e1c1c98466a4bf113404c5257a30200ec8de4eb7872a3ada854ca03215148ce7d782db054521260368848976705840cb4631800e153c6ae42d785ae2eca0bfc63102fd48b646a834b116944161c383850bd934de0f38ed09a4f349c6ac4d219a42070c69b509988fe4262849d1051ff520a627f85e30bca20a2296c1d924ae48b2295c52d0a560262159c4ff05650b1e1639092a1b70b6c7a45011869640424e1c59513854046808923321b52a9e1d38aa6a4bb427c081814d1f0d4346049809505924342777ceef17991df63be83c4a4b70d1c29b5199861a22c275dc433233243ea3cacebb0f2949661c685e6850b16b41428eed0bd5495e2be8e36995b32b42355255829e17aa242c4f309ea12141a85253a30200dc8de515fa2be0a92928c30d0626257a724c5b1113639228cccdd51f491b5e21980ef16161b5a76bc8df18963b5c60b42d98546466416c524f812e0702926c39308a1492e1878d66820f041c66b52499f9a44e42ae50a5929242944a750b7913a42dc4514fa5a42a05dc2374089890e0222737c3fb1c31022638a808900c23e921a7c11f08620ecc1a7842a9923025c648453b8106021429d4089813e1c5427684e3011239ba60ecc1d0a0e307a8bfd17f03f13aee75d8c15061a0c4c5f64ebb861e0c4c5ea48e191ce238475d88dc9cdf12147d28e6f0a7541d627482a89827304c7508c4694ef0c3c1898a769b7313246a74d8788de11a40598f27070a0e8210ac215184d35ee2078d7a800f001c6c34d8fa0ea3342344c6891b1e36e2903cd871ace0cec6c04fdf886e0c5a083c10719d93d467ef8f509a4f33b41338d26a2bf1b3c14050ef842e090a84bc8cd11aa10ec474506d9a420cdc68f463f8c7e13ca815cfa51cbe18fc2428e6e9f4b13cc27a80630e293b6676c8fa505cd404e692906d1a2d3e4618b8d5c9a47348c19c8d2083c7078c84b4d5fa0263fea26bcd2b1ad2135c6af4f4b870a11a2790c0b31e951b267d686c904dd3a166198c490876319a53dcd4514f6352271fcf0f1f9a1862684d09f221217aa30ec42d0c39341e1898d0720552b2e23a90ee94f70cd46a149bf843214da463c31321861d3a3f1cd0d0fc63422456ce850b69226e20283f9118d222e1679206906716b437742659f22099464a41b5885a06d23d6c56d0789122e2458e3e8d0f0fd47d1465980c201740fe448f88f6142c86c43ef8a0e3c2a159cf210476457c04c426f8a0e3af212fc34b06d5036623a916e81ab035406c886281ab035420283fd01b2299a106c8ad07f2226a06cc20d01b220ca106c0d5080a24c406cc0d5049203542c684370756222c03f40d584be2b2c12f889301aa097c49f40d584be2d8c12f87af0f5a275c2cb85b30dc21a1c32886e30cfa191c352824d0bbe067484a856d08ee11e463e830b0c52034c06c80d5168217c48a187f50cb2161c5ad8a7b169e09bc13683ef003608340a482b284bf097c56489bf08ea06742474dd789a6375a6edc2ef1bb5097e12f85b1052e134c6a752478ed224d2316c1011e3d097e12f85970b661b8c35292471275097e2cb85b30dc61a9412f862ca48f11d477f89cb14fe2722316ca5709c23fea12fc4ff0b2e097c4478f3d0c59097e27f85b30dc619f43528ffb1e82067412f89cd231a273a316c62d16953db67b68542a48b3a84622521396520d2c59d44b782023e2c84f84b6a293366c7b050f7832e2e6a860c1031f16430487b462d8c5a2cf23afc30107a901fe2d8807e814301843af4069814201a2589c59516253b1e2cc8ec689070f348a4404f8906013a3d5c4310f550bee17d921285df00941774bbb832e2eea8b0c29f22c13b068188ec0a37f10c48df42f180960bc28c1c05d230541260499048a30313f48c0491787f2245a837d03120dd490e0048a569117101444547c18afe1f02465c40507f2232a920c30f17a122ae18988aa91170fe4445523f857e3d22543c173086a2a1c7de523d9112) (ReplayFast.packedGroup 6 0x151e8dd8efa8903162c2a443d38a2a39721e5c07d20090dfe108837e86af095c7ad42ed87961ff2164c5ad0f250b0e7fb9218811b085c04641839fee413a026c04d05920d5c161818305da08dc2d8926c85db130c2928e268307013416484c306ae086456d8183058626fc17684fd07a645940b48f6100c207f21e9c6c524d10bb602682c906ae060c16285ad1fc20bb416285ad049e1ff4854905086af013416482c50586409426182e71ea605a426e870a8593013448982c2830701341618ff703060b142618adb13ca43fa0c1c04d05863fdc0b985b103060f4c1ab8643059227d42a343d39fee147424083d28c873fdc1ab82c902e60f4c2258547852a44ba1e9cff702e6186c1cf8f50868312d43ba42c3809a0b0c81284c315b60b141a089e51e463d9c80284dc85870f4c1a0804d0c86151c2d882bf058640c40f0856b0d3a08a44e1850315da287c4e389f9142a28bc23a91848c871d0c1e98341009a16c4161819d0c86132c14a8dee8c870afc81886428e8701341a083d30a8d1a762f6844b089a031493b45478b620afc161903103c208a42a385030ad62bc45768beb15fe30c46238c5d230a11ec62c864393ea414c8e7456b83b2033c3304547857e40c43c390b30bda434422580c487a701341a090e907a639d2290c5b1099d0f4e15f81d11f0e458c7b08521220a15ca1a0c04d122a0d041e99025098616b42d88f670ffa07248b081810b1a03a428190931946323426585251db50f4e8f2923a873711d486943578bda112c2268e8924ed0d062d8804d057e0d041ab82f30996498a1abc2bf03c23e541618f9d024a008c00780251f5e41ba1a0c2bf0cae40c491d82c32146025414a927485870a548ae41838a2e3ca415f8f072166112c2268e8907a502f64448121054d0136026839b06ae0b0c1a080bd0a8e27f45058a3122fa1aac341818307fe27ba2a3c39b05860d0405e819d0a8e2f5c75680db116d151e0b984350a8e306c23a8ffb1d5a394c35180d30ad21a4482d81351c56303a2a3c31509161dc424986e307e21ab42da8c6f0c9e15ac1ca8261202a034c0328fbc87370b0c1a080bd120a06744ce84751ca616544c242c3817a01344ca82c306af163421a83ab06ad0b0e05e804d068226540b98c6107360b0c7b38643160607cc2cb8fbd1fd6034c08f8ed685872fbc60b839b02e616c416191bf0ffa312c088869d0fee42221cdc5b10e890d060268611068202f4201917b12f21eec7564341817a0134201899482fb10c46ed40bd817a0d04026817d06af16c435a81e589a6498a0bec0bd06823b5437186a5009a100c0be81e50e8606747fd902d1166036c5e841e58b620d043a28229009a10d40b984031bb605f405e8ed50dd217ec371848b03ca079c0f98f671f7a2a1c14a80d318ea2dfc8168357033a36742a38a0683cb100c32181e51f7a034c816819d140a2024503417d817a01341a0840302e610d476a86e90bf61b8c33e85b10736376c3a2822902fa3d9c321829503e631c47de8a8707e2034c63a8b7f18260d5c6ce854682fb05cc76a86e30d2619f42d882c303ca1ff47de811101a648740be8eab07e2491460847459da23a347644643886a17440fe857b05520a8c09682db191e3282201cff70ed615ec2bb8642817b0d0405e804c87cf07648c0925724a6003c00987f5235e161465a8fb286830f9c76a86e30d4a0134201858d0682207c3b08743033a3fec4b147439daa1b8472586e90bf616444fc89f70e8a1d0c40d90b1224e141c7b647619daa1ba42fd86e30d7216443b0891f1f7223fa48fc6a5033a1f6c48cc493061e254a3b0c59112021d844cc481f92be16341a08ed50dd217ec4c8898f04de253a201c3e71daa1ba42fd86e30d4a01342d88403123223cc0ce8ffb205a211440f8eda923301341f384031daa1ba42fd86e30d4a16c4245897511ea207c3ed8972903f07648b88295233e36e2245c6a50915100e81e8ed50dc619f441f896f08060f1c928894e8e2725cc47f83150c4f067484a43e7809a43a473a823909fe16c40e8881f052a0ae43fe8f8707ce052c0ba8f61001e189c3898125075611142bc8424903f41e48d5816d1ec20aac1ce8ee91c991ad679e866b857234dc7b3464389fa1c7c02291bd2422460c17546118b1a0d02175c1d90ef60a9c3c3838d0c850b0e21a817303ca04dc14f91f0843b0a5417440bda1d208e41758ed10556087416180bd056610e41ce861a89b3141c26c439b97d23aac5f5434189fa207a175c1730b623812026c04d150a0134175861107363b944de83410d5a18ec15c8ed10452071a1cdc04d123d0d0648c849283070c546008fa2809b0bac30883410b1a3b5437186a508660e6c02689ab033a3fec81682b91ece174454080d31da213ec8218fbc809b10cc2c68ed50dc61a942c88183109616c44d49209061e408c53f8405136a11c44db85af0f9a01344dc41839daa1b8c352819d205a124c069830b061e1fd47d88a6914ce161c00d404d89a60e64026903f03050d061758ed50dc629dc4d642eb956a184435a891505d62a2c5358a7d0b5e3b5437485fb0cd616c4437840513662ac4269826f1d7a0e645578503068211fc87c49b38b1a10dc3e68f671e8a1ff2175c9150b2245e41758aa28d6b49c476a86e90bf62ab453e8a6b13662ac42c684330f9a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103421c8fa1173901a658c84c31752141c5cf8051833a198c8494041832e2ea45d3853f00fe134c1318ed50dd217ec02085030a12141c5d08ba308fe16bc25d8e6b1eba13f453340418f861efc560402f9a2e345419c8d12805b021c26380f30082366c3cc8a691e0a101c90d857f0b8e10cc24a83b1075a0ee47d28ebb23e6174c0cb8eed083e0a3c131805100fa00b46be8ce902123342016d14f013602e402b819b1a7633ac6698d6f0176050c1b8862301f60c8c01686c10c1214441028d891d9e355a016c02d00ae18142f8802f00d205e468b8e791af1066e19c8ccd0212339a03ecca9140a32da028c07d0172014465b8339196502e667b833919e5014605c833919d6014466940b9999a0144673407d9ada35f467483e31075014605c86131d7d010621b8041080e0f72020c087098e01f42c38041150a014437582a2808303cc1d78041063503ce1d785870afe163420d832d071e47ca020c08707920104015830b086e131c1d783ad0b0615fc1d18c5d235e07dc333813903920a7c08886cf0b8e0a3c17a84ad1d3621540fb81c907de205c5a58b65033603cc5158a1b0d9228920cdcbb5177625a45d540f39a660fec74b8d3b1a2e334c6bc8d6f016e03cc116819b05e1205e5c08bef17b62fa45f5850707f636221f7c1f703920fbc40b8b8713f22f840ce8c58902f2cc48838507166d0fbe1f78b5b20521a8c35b8b5d23a22d821f7c817033a27744eb83ef13b1205e24988170d4642bc5ba4855916221540ce8893111a205c443485590aa214460088589163228c46f88d91162234446d86c986961b2262ecc1b149a218c5298c5987f6345a043c57f226501f6043807d08663cfc0bb4c3b93ea27949028098977f09c414944b5851e16a414c43bd81520ef213ecbbf179a142c5e24223844609f425a84ad04e613020d6c203038606b2618c5fd1ed1306e2708a56982f06744eb42659e460992609c1ef01a926a60ce89a89823351c6a6840f19dd300e28a84ce85d70afc175856a980311d47278d830d291b361878ebd0d9a124a5ebc3150acd2f4637b8f98971b12ac7e64b8b9be239b250fca1f1716070c69083e319bd2e2e68983e319b92abe0498aae95e338945788e21021a336a578ccbb197d2ad661d845095633ce48224a1f943e0f8c6704aaf8102091a556ccfb20252a8e3808e9b089a14aa4d9d1d5083626ca53ac2410f9e02cc53a4a8f943e0cdc69a4a85812e3bd2540c5531e3919063208d0a94fb12748eb856094ef21b4433834b10e529d604b91a294d302bc1234a43842e3a6a518c3391a71287e6908de694171174231889e940b042465549fd8b52171a4fbc285065d012e0258d448f7b1ef46d649c39e1e3f342f349b7870e1862143c57f050d26d642291fb0a12465a4d9c38f08d526b692d861893572a3c6018e9a933b280c54782a2933348ac78c45358b5214d24bcce8f1d4125d60dd8df1032125ce761902a92d310ec20a496589f63d02496c50721250bde0ce884a850b46c417b42518046094414240d78a16035c7bf9092924b10dc07190ab22850a1e2c18587050d247e2838ecb0bb1245e1f9891692370c5c0b049198732437a38cc24f12261c6248bc3a50b3e401a48ac91b21c5244e12782cf1f0524367778c6c9217142c8834907816602641ce8242920b16b491348ff8b2233d2132c24f04c9018602f806100ba3fac0fe48bd86260c3c59448b78af6058a29ec093012a14f2459c06123fd207e08d82a88ec30cb472b838f0c351d1e7e792588e5f15ec275c2bf22761d1c7c084eb0bd10bae1758f0885871cbc11882c283df00cc0f783f10b62480a3aec0270eb907d631e888883df013401981990dda16e4371902d01a63ef40fa8f3d0b6200cc02686ed02e610d414a8f5f03de3b22397c17320ad1c963738f5e834f3b9c0d3813484d709ac08f834f1fda038c7f990748d3f055c34f471383b218f2376c1a100990b660ec83ab1e8615ec16c465f83b20b6232ac6550a89190e0e8809888f3140c6f14477852a46aa0f8c1d903e10ab6012812481af3acc8fa86a28067190c49986430ec2197c3218713124a165c12683e703321bb4876847f1ca616d423b84790dc61ba4397890d12ca40b484a85fb0c221e14386803312b6140c4b480d71c9a1c946cb85430be205241568373014e182232fc65f0c861d86492859707ce0664729847512c5197e1f384fb0e26197c8a0851503423b8c11c857303a645cc0e78ec5002605b48e68f87085a1d54224829f1ae91c4e32183e703323a044b046439166190c1f381990e26165c3b088b70b691d8640f83e68e27066449485950e263f2449647138c22241a321c3e70332190c45e85970b6a394c37184750e25190e1f381990c8624842cb87608c8722f42cb8e8111fe16d4371848b0c8625c247fc979062a3f1245ec927062a124c3558683234224a2459c59107ce06644598ed5116f394c37184750d4a2462459c3e703323a0476a86e30d4a124c187890b12a246dc03f481f8c2206823fbc013235d0f9e026893b009a24cc026893707ce24c2343c5950d0d0f9e0268909061e245c841893f07ce24d23fac31507891eee0cb8b8a8ec324d434389368e8b11fc64a468b88e61a2a3a1c8b1117a0c34451469d915642da321c2bf05e515261eb8b0b171a0f5225ec05f0979) (ReplayFast.packedGroup 6 0x17442bd82a28d83047c28391d10c1607241a286898f8e0aa2333c17502da0b1c4fa8098831306240fd4663a27a378a31fd16d236518c609b91cb0a3302b428c462382ba4772211c42301a103960e882bb054d030e06481ee806f00dc061812d01c912862c988ad0941184e2e485570c2d17c603781fa882b10c420a45d79836068426982991bdd173621a83e68b973e4c2bac4470dde08942f54551992a309a07dcd4f1b1a03ec04f821921b514f617490ef05c914ee0cb88a88a370e0c28c816300e514668d186d088ef10cc18b439387260262063c0e901ca031c1ea4415823e3ea21dac5a7081103ee6c680fb1a790d667d584dd242d0a0e5b7899705060afc55b835909fe207426791b50fb20e1c444871307690a0e55b8359050611da1acc415132d033e27e81d90f0e1dec0678359071a14ec72f8f18882b105414191f0882b316c15f82bb156e105427e81d90c7e15dc0b18996882b31ac15f8c6d05062c1c2ce82ab18d2206c37c86a5082914561d490ea8a23124434187ac882b1f6c5164283932e032415c87fd050615d42d6851118d630e4636811118d245e4626843b082a2fc2288ca2d132e04540b18ed10a2206842ab8d1a825704ac1d542839ece2adc0ea81d1049e0ae428a81bb0505145615c80508a23067462d450d82e610d473a91a522e513a62cd850719b112ee39281a0887b10f45c685c30b4e3f3221ec46723e60c5c6ae8435129203a418b8d95214a332a1decf91032d0dc6233843508da0dc41f383bd087a12ec2748511195214346de8dcb06c2251a288c467086a43ec074450d86e216c487d801e89d343ec18b443da1f610f225dd0fb08ce10d44a484351b290dc6233843521f610f41b883ef9b2a25221b8c37107de11b487d84670b9e10f421a8931128e12ec2b282e10b9110f618b843c8977154418b84990eba06844cc83971dc6072c344443da40e2e3431843efa1f60fbc3ca83710332119c216843522da430c4bb8f8913150fbe233843513250dc687d83710f2a0c5c233843521f603a48b68cca86e3119c2e7846d06e215942e185c90b523bf21b8c37100821544910846d08ce2e341b88e9321f610b421a85cf07de10f428d84bb091e23c225dca7d0b5225d221ec1970a0614f465e843d02ee3aa4853848f943e404a21ec19513bd0fbe0a681031d5224c21b8cb8d21f63e421a8c38515b90bd6008911e85db348c69241f19cd201748ef41dd961e07bc57f416f9bda0e4c23540c983e23d9c17680c903ba093c76687fd0572045c0b7838b0702186a0b7ce8b02de0262176c0c9049e3b343fe82b903e2045c17685191e2e3a247a942ed9ece077c12780c92282267415c82ed09f613c42be8050819303248b886ec85e346940cf40c9819245c48d381a109960c8c68d42ed8572093c8af40c9a2e21bb4064415381c63912064c2b90ffa45c40c582f105da11fc2d78f6703be093c76691a70192054c09291c701a20a2c00780250b1236142e5916d1eba12b464b40c9857245c4176915501923d9c0ee8ed102e6090c059920e85e30bb48aa80c91ece07748b887fd0572469c2748e3b05ea090c2e882e723523f3c0d0804d1da20bc2191cc2f15650bd67b384e905da032404280811ece1ff415c85d10b1a0bd4092802506a10bd60428f5302de410c8ed813a85e306842c6916d191a1c8c7728ab285db45e40f8d17103e103268b880c922f207c68d3819b83420f9c48e40c98192173c2e6816281930ae43fe9171031617342e7824f1d9a0bb409280d1001e00943a280c90afa066c7ee83510879066e15c87fd22e2062c09285cd049e3b34068800f004a1d147b381df133a3a648d384cb1a7a23aa0c5cf9d0eb1062614f8136828705747d540bb82862f2405d807e82f310ec020414392aa2c8c21a91a715be050c5528a7082872edc5e18475032e2f2c2ce824d14e22edc0cb87d30082050c1f88407172e2f4c85c414382e610d42c58c6f14de361c1c2910d1dee0b9c444811f149503ee54289be81e70a3493340bb81762edc0cb8bcb14e213f42c885b50dc2392c3bc81f1110102ee0cb8bcb0b2227ac5db40b983320132020c041173d014612790a90ee90106028819717522e8423980411746278c0ce848d0d461abc2478ad500d3093c06b40419632278c0208ba703de45c45334041833a01045d284fb0f8a185c533803989f6076411c90e91e122e0c24c875d0072062c0c48f0d24224132020c197175201445d0853f0082001426681ab20e62b52028ca670176162c58c894b00a22e8c23f84fd080641543ae91ae80a32c645cf8197175202e45d289e312962df40ce80690a0601446af8fd915aa0d141a5835b0b3a09345ce80d9074600d205dc0b900822e9205cc19717522e7c03485030a2a2e8c05c8ba70b22304c72685b505561b8c35c90e10392143205ccb19032e2ea4263907315aa16745cf8a67236a08e4749858b00d214545d184ff0a3e140c3e284651f0e0aac39385d1111207248ac406980d2378c53340878ade177a03ec4fd22ce063484c406993c62e8c0348b9f032e11d40ce8ba90e2e2e9c2638b9f174611d40ce819717521c5c5d3807d20e62c6203ec069173e304c5d384c716321f645334069974a2e8c0348ad5049a2e7c0cb8475033a1f6c5d486a30d52141c2ce894b1c961b4c2eb8d5f0746)) (q (ReplayFast.packedGroup 6 0x167c193847307f645bc714831f17a2370c12e8df8822723cc26084070866181c13483990a9223ec47b857f075e0fec89984cd0c3e1bdc18f831b007635f42c1857f080e10cc797910d01822bc40168f051d52025c93081128c3f0fec18784071ac518768c98fb68c0f20b421a884b109a215c26086072206461c428885904d211d47dd8503102e217a303c4c1109620b4426885710ba030c60986b510a60c4c1ff87708bdb1a0c36c45798af21f022e5c14b11b116de76687128ab3156453a457581961dea2a3c44d105107860f08546890312041a444d184e642a2044c47f01110f2e04083ca877303246f2438588e60c548b7426993b21d2c48082690772281c1c2829503b705cc8bc82b91ece1ff406486b51da23ebc0ed81171c4e241c5488242870b24041348a3302e61ee40f78a2684d309a420383b9140d09a6480885b0e960ee45038269069212f2134ca6f1d52442463881730b7a2bc41348587075a29bc637838502e6291422882c32072241c82b42699576038c0708c710b7a29bc63783850b1610d40b983d5099a361c3188269053a0b9a1dcca1512020ee4519843509a228bc1d291a7138e27e4513824d0b460c5423a900707ee216a1dcc3b9142a28f48c785b712021b8c21a867d09a246345179101144d13462688a330186289a268caa5137113064278197008213044e080f509a2278406d83f70a6f17f430f810e89a3127c47884bd1391130624f91a71391127e4e480fb13da01340cc81ef032e27bc2c88e53019211d44f440fb94d6127c5dc894f01f613fc55d449f81f62c7411c84ff17763b544a78f3d1722127c2bd84c108723b4430d82bb057a1c0a260c6e11c962eec7579121055644a45d5449f822a03ea223c1d90af63d0c32f41798932049207dc0fb15b205e42238bb882f303ec56c91a7163903ee5dd849f02f203ec4a791eb093d05e60bc8baa81f703ec5c8824d114630c402040fb893e10e4131807f17722c745dd87cb055617544a78fa71da203ec537861b1f3a17046f68d8c893f253c131807f17722c740cb849f097b101c5378c6f070a10d40b9858b0ba218c408f81171ded127e131849f055629ac07dcb1d00fe2ee42c58173086a3e9c25d89e70ba23b4405d8bbb0ed607cc0f38bb51b0e3ef4151907f0a0e16fc2e08c751db203ec3b084c0893f2e4421a8b1d02e62eec75186f90c8e1a4c24f80d318fa06645358403176a2e047fa8ddb1755127e82d81351f8e2eaa223cbbb01762c740648bb51d5605cc4a7444183561102085c2dd23da33f4692810d0216330c7738cde888346ac8f68d1c884317ec33a86a920460c3c23888ce86a71bfc8a342b588e6142437c86fb0dfa1a9435085fb20f60ad419a85428527169438c42018b3e127a03cd0550faa047c3d58079054d06d65428aaf01661f3c77c878e82cb06742498fff04c1005e06d801720e1051e0ce86a51d6504160d58d1d01531274939409b8fbe101c6dd4003888e000c0b281e10eea02a404d81e11285026e001870f0e82078404d85c1015203a49238cc68153000c4fa844702ca18aa04dc20120f9000e7fc84470006181c082809b028e16943808347036a152c2a9839f1b92055405441b5836a08060f0888b051d06d66f081479116026c0018607028e153c268414783c204661498d4e8137111c2f6883303c21bbc2bf90d5053e15f430c809b052610b4212876523da37f414180d5224a046204dc42d088e1bbc2bf84250c32000c3038105013606d426484090eee19ca082c447085a0e041c38f768137041404d4119a0ee175a082cb050006181c2168447228a15d43778387020a109486a8119097a3d2c27281630c2e13246434105823e15e400186070dde0e1c2ba8447085a10a40548f4b09ca058a054c7770c39000e7fc8447085a000c0548171024e4354214857f0aea1d1c2e540a98006026e445809b03c20a4c0748e1d1b71026e3a080e88007111c6818ff9088e10b404d80030b163e6c3a087e51c7e11940cb8e871235000e04d80030152053c0f0809b0eee03547fc84471f3e0a4c70e916d198d000e3bb8447085a000c37740a981361ddc223842d0bd6000e2bf80030849026e04d84470e0207841498db881371c6c223842d029e0d4c0418085013605c405880a90dea04140a387411c7e065c18b84cd02c1051e0f08447085a102c14982010dde15fc2be842521aa1d9414f914f08421e1406a8673028d10860f085d6828f18fc8b680551b6236ac6d68da31b6a36bc6db8375028d08060f085371e12175a0a3c201028e11021a9c14f03c23fe422383531fa60e34210817686a7053c38d81e1088e10b4377857f0afa109486a829f1162025c46c88db224a07dc3ae835291b7111c0f086190bad22c6377857f21aa07847fc88b101311c6e0f08ff90e362a14375471b815e111c21685eb0bda15fc10c8425071a1c6a46cc129229122c608f87988e373fe4223871b1fa63ad486a48ad833a288242ac52b19a9207637186a501723fea40bc2bf1d351d3e3a7882524111f4e14c89048f8f06841f347c5833a43123e1caf3213e0b9a3dfc889059603523d6d0cd1dba0e541f8846c8ef709d40804779a45a238a3bacd0301a91d66126891686e3118c22b83710ac11d1615e82e68e4f44c44d2472385ee21ba389c88905451b461918dee8d93) (ReplayFast.packedGroup 6 0x334a161c8890549061e01c82dd206205d42c584810ba22a8c2804113a16a15d42c440f181e2044c7548039021603c416188f50c0e187c07485f50cf6194447680f5049a3a7c6d282ab030d0b0e30380f102160fdc47a40f18c0e042c07883fb098103c675480f1086a4302078c0f119d5061e7c58575054903c60b986c50a26068407880830102021487e843514de0b0c3118a4a81e3144c3ae84990c0e03c40b986c515e234fc01e8fb5030e10dc57d88b88a27042c30381731d5210d46378afb0c26144c3258f870741192e36288888c2710d457d8c6f14de042c30380f51d5202cc05682e7026e269416186228a2703d43938d168217042c507810b13e6181c32589ff01b6144c5098475241a100426045138216192c4ff860701b6162c2608317135e184c28987ec8c97042c260864b1e7a283c085864d142613f44d7464d8216193413489f3061e0e6432584d50ace14041618a188c9b192c21b810b230e26ba325c10b11ed184e20083131b790d9e0ce90a5092605943558571049a1a0c1e28ad282170c44488831102163a4c309858b06ce1fb44c0804112fe25741cc830f0ace07844c243678866173c1b38041062220ec4b580db0c95184e188897a86cf0c448d8831f06221b0c8d8804106ce0c4432643679a2e344419b833b1a26395c68a418f9062036c493410d86ce0682085c3111076184c1888ea90dae24a40d580391d52042c0c78d25021a042467e8af319bd063e721818f05451b5e30983111d5224a40d5824d211a19360ce897a8c97334c2008f4112d5184e188897c8a23067418a82610c961934354851087b3067454a43118b1610d40b98a6f18de2bec30b8d870c620b9c15f862284db0c443969206820b07247bc40e789323ed201cc03907b2171c2bf8c7101de02860748cc68073028401c80fb1aaa1cb40738689153206841938e6f0e4637aa050c0390dae3aa457f86d701ce3554754810504d100e636b8ea9014209b452386d701423aa4136878d1cca2c4407385c70afa16046aa8269033a00e406b8b0884db1a246aa85c90e5a3aa4050858b03421c9c054826d177a0ba4260802f0aaa396a136cea90b9202846aa872d03421c9c2ad802f147102861ec830b049a039c23986d70b8e163c732916f20f61a8c3568e4b0ca2193c63e8199033a184c155826d01421b64772917b1fbe461a36ccc711341028607882ab01ce171c2c7857d0b02355473285d90bb6142c1f286d9014226bc01c8a128db30b7c83386068c271b5c13482e32356184c7ef88ea8daf17246aa8ef08d4341b4692468b865e0cc4013924e80732a9401c92110f0a1bc47c140e78b8e15fc073843318e21522344c58b075613fc83c867384720dc2073cc7107b235544b8897d12a20fcc4b0830d1b66039c70843d987b219cc6aa8c71232d0f6633985c701a615fc6aa8ea9221e0f642218101235a2102339cd551d5202a463886890ce6171c069857f1a3a06ac74888f48d1319cc6aa8ea901b6041430341bd940641fc0de467381a6171c2bf8e911d5219cc63889268ce73aa406d831710fa3aa43398c71124519ce3398c71125519ce1f983131c210a16142832c88271bac3ab43fd896a44ca1e0c5071c2d0956373804c81bb392412a80dd082619cc60983c10d120ff42ca88e5224616d2344cb4f18262a7435a897e84ab03741f8825507fa2a744bf82c3169d095643988430586224a06ec3c101ba09542c684330ba2304c34483e703d61c2a344c25501ba16c4609820d8b5a3c8c127890509d60a6206ec20d01ba1644461420d8d120c3c106441387821a2c1f8841306161a2400188c30b22037444d468b91961a2603c83fd008119ce61283fd11a518fe226925520c507360e68f4d0c31086610c8a428c6b34f408386068b97049c074453b8386344225ec67d0e7639f44bd44a3823e1a22094c5cb02521e6217bc6a51ff606641f340c7818e0f72179c30f12310ad615a871c84030bdc03c886b0402124c18788668403080443882f700f21aac34182f310ce426c4348863097a20ba179c00309463a6c179850310e629dc6af44a3857e218a100c60705ee01e429d887508e63acc35186af10d60804251868b0a06218474188788a7714ec31a84fb10e611d417b848d0d561a0c31f886b10ce01e484d8869080e1b5c7498301065d18fe29d863509f621cc23a807905ee123435586830342219c435909b10d2101c749863f10e118d629d86350c2d18fe1938d128c6b10d4417437188c20dc229dc58b23de162c08a8079062e22ac0748ccb248e01e429d8607033a162c27f8755047222ac1d58839108620dc41e8ffb0db61f14355843907e219dc34183710f5914ee2c58fe700721fb203cc53b114e01e445280fb0186221229dc8850a76469c43d453b8a7621942ce8885049a162c03c88a509fa20d42018f3d20aa03ec0cc875d113a1a7445091af09260e9c238863480f3221431f86730176181c2c5819701f622a423a87db033a141c35186ad1abe392c32791a710f609342ce8c7d214217642f980d3081a0aac41a8079114119ce43284ff0c7e162c0b188348c7f229c0cb80fb115211d438b862b833a181a30fc0db11e9167e81e830f0626256a18dcbbd0c0d06160dc81851b21044e47984c1080e10cc30381131d26152447d88fd13ee23dc1d183af061e))) (q (q (ReplayFast.packedGroup 6 0x93c60584eb08ea1c5c607412b971e162c603819d16762a244b68173086a2f3c18b8725061e3442038c2bd022e1d1409a81371fb60a9a02dc9e509860b148128adb1ece032426e83cb1c4d015e4cf899b0a0e268a02ac847116a237402d812b023e04ac00188e9112e01c4843805501c623740b9843500ae238c09b8f75119a3b442cd82ab123e21dc2ff88e68257015c44b8173086a22d446a8779025604dc032836b0cde1a4446682c11c8104ae02b88dd11c604440958c810d2904ae02b88d5116a238c72783a9119901c602a80d311ba225c0b98435116a015c47188c1062a01c40328137022204ac46a8f891d2a4222095c89702e610d40388065023e04da038c05518ea41ac46e88b511820c54069805700e20bbc85e8cb080e322d402b88d50ef23ac47c4405591ba21dc44b843502e604d40888fbd00ca22d402b88e320b623543bc807111823cf48f48d9f00aa239a038c3150d2e422202dc30f114d015e02b88e9112e1c8443b884700b30afc17581d90cc21e1c03682a702ae14aa02bc05709fa21da02bc5d300ae225c3908877108e0764201863d033201641f788e080b307643f0405790ee181c44b91b701920a0c44182950881015646688e311d222d446a8779212e0d4a029c055031207d4061818900a603742dc40558312014c02a85950fe501562da818880a707d437186b9025e092409586b900a63dcc0c481ef22f2030c39e40538312014c02b805b00aa016439c8431023e01c42e88c89198a072c2bd8c9f19360e2c1a79129035e1efc0f4871e82571b8c349818900ae016c16c8365025607bc24088028257016c02a80c91ece1ff415c8ee303c6068424c875d05ce3c6c0a58c8b025604921b2c6e30d261ae40c48365082e0d9c0f7441780ae0164401880b0fba393c2b68ff086cf0b6435c8f730ffa1d9c24c8fc323d2470a1b2c4fb1e7a03240c481ef0e710b6602681888493062440680c3104104be37181f5031209240f782d906ce0d9430a805310160afc17581d90ad60a9c09786c886cb1b8c16c8367031207bc3708e4b0f02202c40a859703b21ce41b283ef85560fba1b2c5d90e3a140c8b3836486cf06240f786b900b601647d6905f1f1e0d94281853310290b660c481ef0ec5092637186b903ea09247b9869300ae016c16c8367019245e44038f630d6a1fba1b3c1f50dc6092435c8f7301921cf216cc18901861d9a124c6e30d72032440582491f1e143c40a41f583ea1d42124c18900b601643888ed483eb09240fa87b10312016c02c82d90dc61b8435c8e4b06ce1edc7d687af11020aac726871d08f10d9e16c86e30d72092448987af1ee61ea216cc1890b6a16543d142498ea21ea40c487730b2e035402b805b006616d43718693082a1e9420b83a90f4507d60c4805700b61ca43d4879b0ea247a40fa879f06ce092426f41f58312174c0fa80d50e5210d416c41f58e5210d402981f509f61d443f688b70aee31ec7b78f091f0601b416541f58f521ca40c4805700b61ebc7b987510d761afc8f486e50d321e7c76a8f6306cd06260fa81890e5111e623c836483eb06240fa87b2890f09342fc40518b520142138c2711d3512067b187ea883f3ecc0ec8257054e0b4c42a40898112467220ec06d00de105408b811b03b201143318187011225ca1f9d177204d0e4e0019060831306240fa81890726001c1f8858b00e21d5438380db1d4a1cd21c9c189000e101c39841f580e22aea0c4c73f00a60e4c3b6818910461dac2bb921103e313f40ec81f483131db41c982ab086a05cc02d8059057e0af415c82bb10561e442ce872b104e0eac27f82390af60624381806d204e07c42b0439382e601641c9882b0eda3e1c413874d102206741f7892d10450fbe3b5857b1f050e4e21a805300e21db47c6872f02c50b0e30f86068397047c218805300ae016c02a80590ba233142bd8c9b193e32241c582c3039602ac056856086cf1e9400187b68653160c1d683af235d0b0621c87d1212d037e16080de85db383c0fc402f805e0bb40e19013146249ba156d06f055a0a9a188c94303af00cc49d4187804e13f424381d7030d0a160148ff322b5078606282e880ef01dc0d2418d8472134a0c3c4f3240213da0c2c2cf0bd1060677082e8821705441c940f195262c4c621409b800e0a5201cc41f161631fc1eb4007800e10cc1888039013603c40c0841f238e0f5a078c311000e00e404d843308d205b48ec4039862200e4003843301e211a416e8cc90a9103c600384331d5200e40f0861705c20604188810b065203c42c585490afe160c1d783ad083a170c7818185030e06849268451091e025c0c681bf09f23a4c280418585ba40c40ba82e107561334333924d08a2131404b818d03090786003843308de2bec14283a1062215241d681e11ba90a160c08311000e10cc81b8549075a3bda0c0c311000e10cc0858ea9065203c42c58093012a05440ae9215221a0a147c38e931b0e06840df848e800f0c4401c8ea901d20d9c834810102062bcc8848023001e009473d8081012a11b419683a105ce497433c855b000e06041f78cc086cf03c40858ea9062e0fcc1b383ef031e167c1fd8dd886cf3aa408580f107e603a4240836701f51206240810a87e70c5c07480790a2620e41f98dbd11564662289d03d033a231c41c448187f6) (ReplayFast.packedGroup 6 0x296212ec5a5000616ac05182e309f615f428b84f10eca16b471b8e4304ba10fc14182ed032e1e5418b83271bfe39fc71784970cf639c4210874f15d10b8e12e85a50b560a0c17685ad032e39841938795062e39fc71686811f9a1a2c3548e351c0241ec24b842084bb1694001843f0b560a0c2d68af718663fbc50b40a38b5a0f3c0cb85a50b560a0c1718003087e0bb42c787950842028c8b7824d04ba231c57b442196021d6461940a380060f3c189877d219e19ec73880a2879f05e406a43b982f22942176c0030b4a16b42d582ed050610fc5778c151fde2822176c5ad02f20bb21a0c10b20ad06262be858103110c1e0858fd485c711cc23d8c5e83133e0c2f0878482170afc818800302e605d40c48f810bd24124085418986a60afc02d818885c3093c1a04189831249da13ac30702c108ce0d086d083c703a413486070c3e1ef20c4c2e1031105e615f85b102f2016c8f8417980060b8c3768233057e15ac1dc85811cee3de41f381e304ea05e21dcd049247d0b561c38f0484671bb416a91b504721f6427f823307170afc760905704ea44fa171c003058e0ee417142c793ea0b1c15f91cf20620f2c92f422f818a08dc11742e38b5616c491242d58a42445415f8656845f113489b406180c203120a7c14f219507ee8c5862c83eb159491c81fa82ff05fc1e74147969a28446168147033a07d45ee4147986a051c00383f1080e23245ff804101b6341c61641f5828e001c1f8858b15361fb427e897d086e41545ff90c51845051e6168147050630b40f784170dc61a947fd80c91869051e0ce8a10825f24d459e8147040a2d1420b86e30d4a2ce40978b410fb62732097c14714a204bc4898b46825f29440978415167504be0a38205168a105c3708e4b025e36fa0c9c0a706e605240c9412f94a204bc59f81f51686140c28382d4840b24d459e8205168e07d458b8a511686440c2478b40840b08140fa82e3168508160a38905168e051c0fa8b43139a29440978b3f0b5e081482e84bf167212b459e82ab0b36378c0ce90e5168108160a389cd025e2cfc2d78dc50c02056407f8499167a06b60ce8d0e825f2cf40a3826303ea2d0c2398205168a105c2c98e811dfe1ba42fd812f094215142a180a7035a080c117412f825e2d1c0fa8b43028e29442828913168108160978b47028e07d424a829314a104be0fa8b43092a174c1c58205025e27321c5c1f5168616642848fd70f122732102c1f516861424102838b0a8508160fa8b430a1208142a2838b8d961a9430689cc840b0dcc0a4814704c61e7410280a7032719741c5414783ea2d0c58b8193167e2cf42398147168e1424240414783262cfc59e82ed168a051c56142ed967a2c5c0c98b3f158616842da86e30d4a22f483d419394a207d45a18b3d162e064c5a28ac30b2e2ca42da86e901aa13f4210419394a2064c5a389cd00062cf43868b4103ea2d0c58b87db0d5619dc59488bd24261c120c9cb3d0b4e162c26f8b4114a213f488184eb0a521d5427e81f50ba6197c0ec858704ae0bb4557819289d72cf426f8b411bc6294226fc1f516862c5c247c4750a0e12067dd8b2888f3161c40c42d59bc62d020a3c147139907d64e68665168a2cf40fa9169167d07d623c8b45167a1e844e6819d14a207d45a38ed50dc646dc3528ffb168107d632b90350a8e0b540fa44799d260fc42c58b3d22a224d20a3c4730b42051c32986b11d3a416486c42e3962e0a3c29f847905c6133223cc9cd167a067468d875d1e2a22f46b34441886a24c220bc4170b7203742da859508f245542204479882e16e406e85b50b2616544898a9a8883244c52944178b723b543228ed50b6a165455085b90c22037210dcf4f01b9081e10d81b11f0e052c20b82071405105e8da90090fb1081e10d81b1095a13fc11c8f870ae6073c0a58b1e80a7014c103437f80a60dfa1dfc053077d01ee029807a87df014c304438b80a6183a1b5cf1f00a90d9e225835886cb0c540ce85110ade15c424888250fe901867f1806086a7001c22d8f96869f05540ab8700860f170453d42ff93ca0a3a079c5d301e50bae14790c68583001c7db40f3858203cc17582ff0256092400383f113622a5443642ff81e62952175c9d11402181c00383f1049226c454a40f385d627441608a01035e03cc17f860681e71d2407942ff938a092418982c1035e001c2d28d09062e374407a8a0c85d70b04124812b033a0bac124819d000e0fc40d78a95205e20f406984350c2e367c7de42eb9aee2232160c2c105de2232160c2c113a20bac0d785a521750bae17582ef880e001a175c28f05820a344e842e39ca212b416442c184920674203800716920fec68b82c116590a06256828085b30d0c3138668858b001c86442c197a20c3c6b14275a2c6415a119c5230466157a128c1790ff9016615f80590e1a033a124c197035d07d638680d483d316942f5825113560a020d7cbb1035e288c0f48c550b721b8c3528c4b033a3fec62880c316c107a65b08c4b1446235c0d78007033a2a542038c0e839706ac0a3819d0c6d06be46b83fb185503f617f83070989032e13a80cb01f906262d585ad01520b8c17290310b4a05cc0b68af32146132c705892f03de24aa097cb3d168e3b1c59f412b980e06743f4812b181a3a0459d8a89181225b40f780c90b5e)) (q (ReplayFast.packedGroup 6 0x9342d183a510da1dac4698acb11a1058e052812b086a03cc00390c1080e058c5758bfd01ea338c2e08cec82c7007c052812b000e0da41f880f3002e0c3406d90710d0a18840b1876b079627145068a1d154e09342d18acb14350f2e1b48017061a029406d800707e241c4342862101e60f640878c2101ea2be20b1c0f302c6043a1b4c0a5000e0fc4079840715ca2f3c5ec88af01b603d429b420594f6005a079c0a5234e03ca0d7c32f0e5a1d7a079c017111a03cc5ac80a5035e101c5a483fb064e35bc787913923e506be05289d1002e2234102840107b22d5a079cb57002e02940798b5d1d26131c4e883f1111a0f6405d820481e7005c052812b086a22344e8819d1aee081420380f307f62d22079c01f13a2067400b80a501e606bc68b81a10fda2d6c59683991fb10d061878b2c85e70e942f685f4849313f40ec83ca82c7290443680f5152d0296052834114a9029600f836905e60d040b180d5082e1b8c35280a50ba609245ab8b5b14fe2cb2052c34116ba0bcc0d785910682058c06a84170dca2d5c5ad8507049e02920b1c3ef003e13f40b1812a87df175c1a0c3ef05e60d041fa80c314390fbe179834102f206bc2c8801707de0fd40ce8fc5061e2f921fac1ef103a105a1f7c2f301860d021bdc01f02c50dde30283ee8683007c1798179035e04ac21a817306821dac6228eab0756311a1a0c6ed05e731244568b5f17ce312400b830f15520ddc629839905e61b3480a822900ca3c246278507068206ba1bbc01f15520da608a812a86770ae47d38ed102e6093c7b387fd2466410c08d81db18510ce6189801685ef142c14142ed8732005a095c2ed131624e441e88f9000e005c4c3819d07e22a54203812a85db261c49c8179018606bc4c4859108ea3bfc47c41d784c6075a100c339002d01e619d8016803f162c2c680790b16163400f41cf983a306207dc75d065901fe504831513f501e62048c828083408c00bc041039e001c03c840707e201fc8d384c101f6248c4a490a5002d01fe020807f157503ee0ce80fa839f110403f86170081063604f8e02815308e4003858b039d01fe07d807f0152293205dc3fd23c102a603f841909fa01fc59080410b9e461c05d8507015201fc260819d2126357c0e48931068a0d2c2518b1a81532c5403fc041000e01fc0c684fd170a03ec2608407172a02a403c418d898203ec020800714c60104203820114ca02a606d836480ff01042e7818d0176461c07d89a900fe131c2e791870342346a03fc041000e01fc0c680bb0982173c8c381a101f626a405481978b82346a054cdef0152155c5de418d831a130403f8041000e0fc40cb80fb15c606743ed86ad0c9e256463e80d30f760bb412490c5080e2e6a176c17320b5063607d850700fe13040c6819d2126357c0e4834515a20d2c56b84a312450636260859d031a0aac0ce90e4831b1304126859d08ea141c2e7819d0fb6357c87386a30d4a0d1421c85f30d960e8c2068545084a08a4768894c80ff469c020c18d00820bb427d84fd00fe032452642ed831a0ddc17684170dc2392c37186a505ee0dec2e98369008200540ec80fb05da0f2e44083b9055646f4801900c85db010417b837b0ba6063403f844705d90ee6036806f1102093c1658fb32422046c38a42f7831a010417b8a4c86f710641bbc04105ee06321b4c18d008224c417bc0c301f501061b4804112a606341b4804101f6304c20b82f70dc50da60c680fb1826105c37186a5032e2f1c1bb8ffa808303ec0c6804108ea164477f849e8083063407d8c13082e2c848bc824f175a006c020427d8a0e02920f8ce6b06d211fc8e2418d831a2c92052c6bb0df602920c6c957031a2b841bd82bf179a1674155827d01761f5c53984c101f600c40ce90e505062f140f8847f24210dee7d38295031b05cc21a807104fa02ec3eb824f01923d9c15c87fd00b62f14768811b03b62f342839043027603ac008926b070a06340f3816f194e058a13ec37b164a1ff4367837b164a3d9c0e480c9178a13043fe82b9049e1f5c02d820701f639540ce827d21250dee07d84c1033a2b841268a7309fe065c5e6859d07722ebc7a08b99074e3fbc14191b7178a2e2423a83a706f50ee65398b2509fe0ee4662895687730ee42bd83cb09fe1d521e5c0410772093c57085a30af6161c21c80bb000610b43f68bcd01f62f142838475203e0d1401a8956877301043eb8439148a000c2228bcd070a03ec2cd82ab0bb61be435284c10fb62f140f88956870b0a8c1e5864286ef067424f42ed81f6058c01942b381d237a42cf8da88437001c2c5823909fe073e34485c106ed045e02e806d00de107c08d811710a9062612e8189039e086c21a83cf0fda05e438685b10992329210dc3b9043605e45298687149d086e0bc8a56839f062405181cf0436464c4f280a3233610d41598115200231ec7c98099234a01b477541cfa33610d400183cf0a2e46e427d85e7090a113414f835902e23cac0e7421b831205e410d8f4f24850b8e1af9189106d06260c4825d82f216c43e94189806605e449d40a384ba05e417680030b5a16ac2c785d305c60ffc1fa8249028e0e9c0518a57158a2cac12683848147062405142e38146062412e817905da16b42d5858f05c605e452b8fa30ee229e451d848922310b8e4008a5722ea) (ReplayFast.packedGroup 6 0x48a478f81f8816b02d420380bf002d02d620380af81d2335a047d03d0b3e3b6c4028cf11c65007e006801f1c7e27d407d401f880e0d4c00b400d811e101c00f800d015602cc0578085010202d46ad8e6b065a3c4c63a8185086a391a0c2c017080e06142e082e2830b335c05fc59f1acd02d60478017003e003420380b306a5023e00f800d015602cc057808515ea07f40478e3f1ab610f2047c46f08660ef2006c01f0432169400680071cca0d24779824705fe3a4c8cd823b223a270c041cd5d002d003600f85a5001a114c2f58083233646ec54240838b9e196410c82d301310036006808b0896020a006c017080e023c0068021065a0c6413a84590742154c30c408f8432169404c8413045e418c5408aae81070d1c30c85a50bd609ac04180991fa6468c83140838c3216942f58095011a05ba00fc5a5116602fc0fb81ff003e020c44f8619002e101c047838707220d4a047c8b3017e16940fb801f010617ac16984ea8107000c2268366803f007c1cf80bf03fe22cc0478f9b069239940038081051e0a4c2d2824f001617940c2400b8b4a3a6c25284ad0016395200fc08f010622cc05f88bf003d023e20380bf03ee000c05285a5016a116c0b885eb0c320a7c1c98c1101d217040478d3d0c0e187c66b40b5880e021404080bf03fe07dc00185a5016a11641cf85eb053e21240c385c108ad061e0748619014a169483e8187135a12940fc800b2311061e30c81f70b4a454c0c384ed23fa002c5de8f1f0c0d0e4e277839288af03a40fb907d011e41a431a41f9908620fc41c8e39106d078e0748af1108620fc41c86db106d02fe0f180bf0b9e10cc0fc84571cca001c2d28a030f260a3a275c0991f56437216bc5a5015a11542f58619070e0b5c14744579d2627d418b8d2d087b005c4fa83490b4a357425584a709663a6c2bc829b0511078e05f84330b9e22cc22f843d19fe078a21ec0170b4a270c1a9c31704e9078e05f84530b4a17ac22f8461086a10cc00189f5062e0b4c0f1427f802e004c10dcf0304e902fe05f8017080e22cc2d2827f0436466c27f831719fe270c13a845908ca02b42f58cad05ae37da13fc8b3017e115c20380030b4a136431f835308d6112c18b81e3802e169413a8f132092005c13a8e3f0b4a111c21e81e304fe12220f1c5c109662ef40f1443d81d2169421e84ab066618d21a9c35323ed136622c80ad136e0e8222bc4070b4a04ac036849f062e115c22c846507420d1c4fa8f4a88af169431f843d13ea0abc04c82d11d3510f600b84cd1386058205fc8b3000e39947cd844d089610f404180bf18760a3a05fc457025602fa22bc8b3000616947cd844d0896412421ecf6122d602621acc6a1202649bc54783370a75034600385a50c39007e0fb82c513ca000c2d282e108960d6405a845707560b3c54682931d36034400f42e1887a1862104c341063d051e0a38a5309fe0dec49b4147926e2d2c1708b4f08ea2d4459589cf028e1f6c36586a30d6e08245aa85070d82136478580a484130b845a78b4b16a21f6c35586771656000c00b80a506960822170ca5322060b845a941478d4a13ac306814685c316c408a8b4b05c204bc30184170dc635fc59542e1969613c406a8b4f082e1b8c35282e11ff513c649b84370942294a275c4eb16a606743528ffb169e294c881893689d706743528ffb169e294c8db81d90e1a13f46f18b5116aa23fc2818e4d15da0aac114901689c3000c05242e1833a273a00fc01f05c1044e00f811289bf007c2a844c1803e146a111c01f044512ee00f84ba84cb007c132441b803e106a25fc01f136512f600f8b8a895f007c5584287803e0a1a251c01f0c81064600f81908943007c3f6449f803e1daa24bc01f2381123e00f84ae842b007c10a4489803e482a240c01f20a9023600f808c8017007c005447b803e4542223c01f23a9110600f87cc8843007c4c6441f803e465220cc01f1b81103600f9156880b007c78843ff803e2aaa1d5c01f07550ff600f8cce87eb007c7a34167803e059a1f7c01f184d0f6600f8f388797007c7934399803e1b9a1b4c01f1ce50d0600f86c68623007c73642d9803e396a144c01f0b1109be6e38a8a84d7007c2e84255922a005a0eec73304d6421a08ac0f30173005c05c81dd04aa293c1878fe90b661b8c352811484ab101443141dd803e03cc01980b90ed6035208ac4e1092503ce05c8a57003e03cc05c8ac903ae10dc2d881151696430414b888f01ea375a0e5c5170bcd03ce05c80170b62062406a8b3d0622295c1ff841501e60294371867d05122cba0b1c415014903ce7538d9281731bb400f80f3086a05cc2d881631daa1b8c32383ab0396034c12a8eab0172077212ac01f01a61dac0f780b915f9072e00f843502e609547ab40b9817231f20b1c0f303de05e400b812b18ca2fbc0bc81ef1606165c1cc8ae704523b7c764412b803e0452079c1ef02f226540798017003e07bc4c78ed50dc61ba42fd812b0866257c13783ab132104ae4b783ff24a212f2079c01f03de05e400b84fd0c221d5405289950b2225bc312895e814b058c0958b57002e02945ae83991659029609589d1025603cc56380a5051e072c8638b5882c704ac5ab8017068204ac446801713a22d241fd82d88257007c052800707e204ac0798017080e058c43f88bb118a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b240f9826a80571434015806105de0792030c50d1fee076a015c1731f7a2a1c0758011016a00ac76c82b91f0900ae21a8fbd18ea02d400387611fee14340b981370d3e2a1c07f914f093e005c18b800d1a16116425d826b00563b246878caf03c2060c6808d4d1aa234740f3809d06de0504107817b1a52082c6a3402b8182065421a8fbd18ea02d400387611fee14340b981370d3e2a1c07f914f002e0c5c00680eb005612ec2e08d0d1a7a32e40308ded05b602741b78d8d1ab2019c108813f06ed030605a8007062e350c2e08d66816b10d40b984bb009a0c5c28684d30f2a359a03fc199009a008c0ce807e811f11042eb402393262d9c0478ab28003008c000408f886a127c1d58c6318be023c6338507016a47c458082ab0b3a206c37e85fb201e2fd205acb67018210d41358b6722f22d9c21a8813014a031c6318441016a317c5f685d30ffa0ae47b3824f1d0a1b3c08881c9040e203c72a82f6818f14fc0648500818310d4335826a816b10d42208b671026319c0b9837b0a02153415f90a320ad02ce82d80a48113046c0ec8089233a13d42f8847f21e9023e15f88130006016c16380a516020a0c5f6810b1f0e318c02c8c5f202228a201ec4ff0ce500d608b91bc803f067468d8017033a0c3c24986ab0cda0e541a18677003e133c26985551a220c5c84380a51cb200d4866914107f60fe44714035872a029472c90cd2282037461e401f802e06741878d11002e067418784930d5619b41ca834307e2001c356863b038e07140d4833f0452007c221814707be287c7768d18804f12a42588288803f0e5400b8321067d003613a801f001900867098e0d081e377200fc5bb0b7e353a006ce6b001a11ac2e79027080e002c00f832f1a0a3d7401085c1098e03a466391fb1db6167c1e088448043003423585cf204e101c005855d01d2335c8fd8edb0b3e21142838e34803f39ac006846b0b9e409c203800b01da0c0418183d90c66007c155829b083e00846a78cd723f6063c76d903d0b3e167448f9247027a2112010c0ed002617043ae8cc722fe243a00fc025001a409c20380ed00260084235842d014a173c005801f010a025419581f1229a0ab40e480270b82331c8cb91fb207a167c4858eda804f492466b89b5011d007e0128301060618cc080800d204e101c0768013004211ac198801f229a009c66b924705ce031406040278b820b9478f8f330c0e0acc0ce888e803f173c0128301060618cc08080ed002602040af80730542007c2e084b3098e0b9478f8aaf0c0e3ff45de401f81821d740fe400d880e002c2298035003e353c0b085bf1e1e39ac781838f060231d4013802119ae00f425f800d0166491c173826b01823b6427f84fd018a3efc1f640b382ba0a7479a403d806a007c0b08f0306020ff478740359dda009410d401f8b82101c00f82751e0603b478f8cc70c0e1d740d6903c803f114c203800b04ea39ac781838f0602003601a8c75047e04d2005c00b002e02cc0638275003e002c05a845b08961134203800d1e063c4c0138013060231d401e907d0b4a067c31a8333081a3a6a01ec00b080e02d47818c750026009c226844b1e263c3c00f845b001a17042598f1f03460c6a00fc0c7016a02cc005801704ea007c0108f02803f086405a844d0896026405580c70016116c0598017080e003413a8f03004a31d401e81330182002c20380b5018e02cc00b82751e0631d400f40c78016101c18b40c181d2243c66b40b58016101c18b800b0c3202cc00b80b50b822e3453d40b59a0616947c08df68167031c00180b30016101c63a8e6701d2116430c83870b4a17ac22f8465001a2aec318829d0512138c28040b38016116430c80b3016a152c1bd40b58016119405984d91ead02ce05a800b001a169422c85eb0c3202cc1a380c0818f002c22c861908be152c30b40c18716340c6fb40b58016101c00fc00d0b82007a059c2bf0489007e4878cc680170b140058349039a399400589e50b4a007c06080ff0aea003c202401f816602d41678e9b0e0239941a489e5003e10d4068845d0dba05c4063802f805e005a063ce9b21ae12b406340d1816a0b3c74d8e650016007c003800d000611bc1228863155a2bc417d822280173994003828f0692169400580f91385002e06880b5001a001c1208e65051e279400f800b002d03467328007016a0a3c4f2801f06921694749919b01a2005c4e180831de60e7c063835881f327d42558271088d031e4d581b32075002e7328007051e0d241ac827704e6002c26640b5801a001c4d340b3801a001c484403d80060d3c8a680f8803f0684006c00d003e001c73280b3007a017416b8398807b02cc05a861908aa128405a86191d360574006801f1cca0d2424c80ff0eba000c059845d08aa112c21c862f0b4a0cf424c875d014a031c01e921b076e3d7c0c340c7834a0c4425e8579099a04ac06340bf86f20df46b540b5817e17940598455089a10e405a801f0692153c0068003014a1d7424c80ff099a14945e88185024a33240c3c0ef03c5061613591a503d641ba05fc01f000e340c86440b5803e02cc006845d08c63f8c7cd40b38166007c006875d1e060b82059c00d003e2f44041401f880e003400f846508be0e647af80e90006116430c8387014a0c5c05a85c10a9e0e840598d031e12) (ReplayFast.packedGroup 6 0x38f2082c2b5002d028e1368016808306ac06e40038016000c0c3800b03b5000e00581050146000c0e082bf2371000e08280a30016008c00180a5017a11d41a581ad0396179c21c84110d2a19c402041cb8016000c05280bd0696008c281851d0c16072c0e74105800602940058023020a140c28e8517039e02f41a5860b03971aec3389209002d04160058f4109fe05247b58f4109f6005c00585ab039e160400180a5017a008c23a92090d461adc0828ff08383078428b80031e9e259405181cb0bd217dc168829b03be0f4c0e084af039e06840e6829109350786001852c83bb095c40f416182c204941b2811c83b713fc1bd81a500ff08e427f807f1f0e0dc4135407f9c620c5c0d881db001a13fc00b823900fe15840ee90e9099e126425583970352363a0eec23909fe158428181db004607248838c03017901fe7f3839d073e037c11c84ff001a0e7c78c839d052a01fa0edc4ff001a3f9c11c91b50fb207d41ce839f043e02640b6874480ff46ac81090788057008c849807f220d006e00d802a8047006c01141d7803608ca0e9c01b06d5015e00d805680ab006c02a40f1803603c20e7c01b0505073600d8322838f006c48641c580362d120d9c01b0f6906c600d8794835b006c21f41a9803645b20d3c01b0ea5069600d89428347006c61f419f80362dda0c9c01b17a9062600d8ae8830f006c541418580362f8a0c1c01b1669060600d8bf882fb006c481417b8036259a0bcc01b133d05be00d8acc82c3006c51a415f80362af20a4c01b14bd04fe00d8abe827b006c3b7413380362dea096c01b18e5049600d8bfa823b006c60f41178036292208ac01b161d042e00d89a28203006c4fd40f980362a7a079c01b137503b600d89da81c7006c4c140dd803624ba06ac01b12ed031e14a8306817b006c4cd8435018e0eac05e40c780362ae2060d085013102f600d837b16e6003428040b99f7e05bc29c404d823a029201ec3ad014900ce1278288803700cc00d803d031210dc22081790b6201342eb403d803600f4019811501923c8c05c84fd082a07641dc8f09025643d454284848037006c07980330036032449d403d803600f4079407b846e02f4062406789fa11fc0e98ec30a52089a01ec24f007a019c2d886ed0bad019e01e803309f606841bd83e6807b00cc23f85af051248448ce8ddf233a076420c4033806603043e340338066019c060801b132900ce06080330036263a019c0c1003600f44c88ed50dc2392c37485fb0b22030401985b11ee242c48408507103608b41158373029201ec15882630f16075a03dc01b0cb61cdc03d403d8182006c1d585cd022a24ec1d5803d1f85030606080c7022a00347fb833a81a348c405240c780ce006c5b485910182035420b86e11c961ba42fd8263003600cc5b187a716ca42c4840881b1ee208ac0c940c1886a0eac05cc01b0dda295a033c25d079d01364898114806700cc00d88fa8067006c4e9800d0dd9006e05c84170dc61a9400d80c70332013405c8417018200cc03383290dc20e8c0688475182d034612c81470b2a17ca019c11501ba105c37186a5018203441f380f901da038c0708101208e0c2c814907b006504062d880dd01a20f9c06080ed0532038407180670036462c132812b0992005c1878e1481db03e407680c101a20f9c06e84170dc61a948a1830b2052305a07cc06701a20f9c59380c081db105c37186a509260c2c0608ffb01ba40b43c1893e81d71ff42178fc30296094206ec04d01a3006c20b86e30d4a0664063c49301870c3c00b403384ca2daa00dc0c10066031c21b80dd01a203041d680a50b0e030c01981ef082e1b8c3528179009a06647fd8bdf00362fda06ec03303de1fc402640c3818600ca068c0770099031e01981ef082e1b8c35283e703323fec0618962806700cc06380d5082e093c37186e50d72034423a80ed07a22cda068cb31018f019c27e8f41018100ce0608067018e00cc1f3841703321b8c3528ffb1c622ccc0618bf2818f030403380c716661ad40f740c7818247a403340c18172031c07580c100ce13f420b86e11c961b8c34986a5049e22040ec8fb30556044472690030a0613d41a28f63014a105480683e68183030406840c781ba105c07580c1018e1b941278b3116660344076c59104f9037620b86e30d4a03740cc80c101d6406c20b86e30d4a3fec3708e4b00ce24cc068900104922cc2075c0c1025d0376033812b07cd03460c4812f166e031e20b848b0dc5030600b804d0332030c20b86e3212a0c4c3528ffb2482425205ac4810149027621280a480cf1bb4033408f84f60292033c5b1121210d4033808f1825019e4848067031229842c88a51082e1b8c352809d0012296c23a90291ff60eec36a409d921210d42d8808e80cf045400b890914a60fe400481dd014a019c1bd870b059e0b240d884e7186d019e5308ed514a6006c127811480c30c3400b402b98322f540e7839a801b10d40158067001a07cc30b400d9da2019c0038173086a005c1778317001a116425d802b00c20a3486085bf0b8201bc036849f1fee185c1d584c103da0fcc0be8309055204b431a8ed91be21032033c4350056018403680171fee05cc14a80671da206040d380df15f60eac1cc84d3009a34f431a802313f60c749254067805607cc1bd4061886a)) (q (ReplayFast.packedGroup 6 0x176032804d0256008c127805d055202f40e4847501821aec35f867f0cee3e2412f81928183136c7f88250812b0aac21a8081012a05ac16682b7009a003409580230742015414b846d01360c740618d42811f01342c38fb3001a005404782a903aa10d406081ed04d5030621a800d0272054c24181b105320082047c30518ad013621a80c10272063406c804d011e02945bf8fb50afe161c8de84a307121024041418d801a005421a80c1026e063c0b8818c831f10d415382a503a2161c7c981fd014903060068015086a01bc036818f03fa067c0fc80c0833f10d4006801500de063c036818c831f013405281f10509063600684351f5207f40a18133055602f40f7811f0552161c2c08585049e081c05283450712055435987f9044213140e7416d8472141c099415ba256060a0aac2a9054e05747be413f874e0712083c505033d036608f81ef0415033e0f0826a813f033c006817b0046033c06c81cf020e184405e809f069606746af85050471027e308800d099600c427081a7013e373411986c31bf5041e01180cf01b2003401880df86ca035206cc00d02f9033e26581cf019e008c0e781cd1d6603cc35186af027a29b408b81df0335033e28180cf09860a540eb40cf82be142409f40a981521ff408f819a81530a540d081cd1a1d026e0c48125090e061203ec2392142042a03dc00d01b901d61138061078d01ae34e8742806301ac0838031121e041c03581a9000e118400591fb03b62a944228317207a3b6c03d85072052159c35282ed0d96151411491a7031e1f0c2ce824d23a6374406c83e512b900c6018807509fe02a203dc3390186256a03ac06b020e243a018c10700d6243c03581070352469c0c782c3108a002c8fd800700ea465c4da81ab00620aac17382e5019e12742e0818c80eb041c03581a9001647ec8d3818f0b3a211416187090b4e40f403a861703c2026c76d807d08fe467403d85270eba48ba04dc50708ea20242ef86fd0d4a206c36582ab0ca901d60d4800b23f6173c27e8edb0a0e11d42ef86a30d4a392c36590a11d6e150a035c0d300d6026c0068173086a04d40aa8fbd08d602b453781f300ea452c008800f01be0a342e080ff1e423b6431a40df8136041c80540ab82e610d414a81f28137034c0b98435026a3ef404d808501563d4c06f800b0c45037e0b980d31f7a026c05582e9052a00340358ff703bd026e0698173086a04d403580df01361b3c02a8f1f001a3fdc0ef8294813705cc7de843503e610d404d8173026a1b3c7fb8e69001a3ef416d828d0b8216fc796863523da103411084890b0612fc3e440df81a601ac0b98435026a00347de82e720863f741218157023e16dc9328218813705cc04d82e71f7a31bc0b98435026a055c57d80ad18e2001c885409b9f7a31bc056843502e62bec7fb80df013631c2035c0d31fee056c0b68ed100d60e7c1ce888880d7034c7de817302b605b41748ed11fee31bc1f881d300d639a42b1847b0045074e0698fbd001a05cc21a813502b601d40428157000647720b6c23502e610d409a8f0118de0fc411e800d1f7a27c403a847b04fe008a0adc43502e611ac1e58173086a11ac1ce839f1fee48f2083c0d305de041c011805502da05cc0ad83f108f505b608382ef00fe066a083c433047e05b423580d3020e096417780e302f244340bd81d3021608ec0cd41d3847e05b4069810705de409408181d282db0bbc069810704b205e40b68257243505b60b682ef047e0154069810704b205e410f90250206095c8d6421f847e0bbc02a80d3020e0964071821f02f210cc12283d704af11946a482ed02f5091601e83c904ae388a11fc0d3048a0bbc083825901c6042c0bc823f033507ce174826b015607cc29e425985de10cc0b981350d9e074a122c10705de034c02d8055221246b422d8f1e820f10cc083817502e60b740b6824504b2116c26e8039054d096617791e301a6041c122825d0a060bbc0b9826d04b10976219803d04ba0f6a136c0e302161ffc769425980aa038c10f850304da096401e426d80aa034c071821f0a0610cc1ed825904bb10cc11b838d04d613947bd425981c6042c12b83a90d1e03d406e42518302141c092410781a60bbc02a8251020d095e071843b021509461778dcf052909266c58d7b19f1041e269810682b710cc237846902b62bc2122c24905de05cc122819a84930b741778c37052909160b982ef02f2034c071810b047f05ec11dc2ef0c2202f4219847d05da00f41ed80230616159a070c0e1000108e60cf800d02f108de0f1809c84670674011422f807a078c1eb40bb85de02ea116c409076a171200bc343002d08ae19a8016844f100400b4223866e005a10fc3fb002d086e19380168433102c228421188160eda107c40b06a9029621380a4841710a4052420788560292090c121014907fe1a680a483fb111405241f9889202920fac44f0149048e09180a4823f047c05241f1876602920f7c4310149078e21780a483c310b405241df81920cea054c0a900fd014e053805282d3000c7a4405d80ba0ee202cc00300b101c60b48070829f0b7c0a741dba30e01fa0c8c4df0321014e1ba80528317173c318415582aa062a0e5c4651415070657d839f246901ee27e81d9008a4844201807b0fee45fa080c19d020106b60d3809f0992) (ReplayFast.packedGroup 6 0x4072008c55907e90026000800b08de443402640018002006a002c05f00a90006008800500fe00040f24005815201cc02c8611017a003403f8035000a00040118475021601040c080090d2a00aa020c4e908fa017437d403581f200340714009825a068c88b8114800b004402c8095039e016401a8009000205f4011823300820012039c073003600c401a80d501ba05f4126817b0a22008a039c01b0002016202dc0611cf90026044800880af0fdc4bc875a8013006c0048178805743c464980bd068a11fc8ce401b80360692008c0110292016c0634011811e000406340039a8608ac6a24001a34e0024064800100b606a405e8f67039201fc0154001a34e0024008805b1e46000c15c8f670ffa00041ab806f00ad000615c87fd234e0024008805b1e46000c7b380732236003c219800080e7052c02bc2e703ce3d02008d1a700123d9c0f580eb04d5000e0478011057a0484153807f03b20724001817d017a008c119805721250046047801104620aec0e88f6724ed004604781e10156128405e802308ea01fc018800300223d9c15c81c9070a07f4015803d046e0d147b286bb0ce240a424680c3020100ae01181610056141c12880df04d1004605580b903c2023c93b801100e6081c04e829f03fa07dc7b0821c80e7023c0f0803100060d1403982a903ee048c07b83eb08d60b740988cc680e7023c0f084a1017a008c03f800303920a7c7b280a50d7a10e403d86fd00f90046055808f00fe078404f84a1000615fc2c180110ff6108c1c48d2f0551004601e808f015602e493b81e1094200c403f80111f8244b47348387041611ac16e85cb198d004693b807f013e004404c8175043900462c1857f03c2000c04281fd04160a7c0fb8073002206e436f40b9811e01fc0f0809f0942033c06281e703fa3d9c151814f08d602e41c1838109a631e404e40ab811e01fc0f0809f0942161c2c08585049e02ac062821503fa02743fd91128157093c2c08587011e01fc0f0809f09420fbc93b829d0136081c3fd80fc8137081c84e80a4812b000c085408f80060692044c07f00b101de18f83d480df052c88d4059806a066a02ac063040d01362348afb043100d600181490013008c001800902be04f40ef80f3030e045c0188295015606840e6824d02ca3b246cc902d04520d8480c4009886a01c40b98003027a1104011800907e2070463740219992029200dc1490007006c106801b0042000c16882bf006a112c0d98f92806b006c01082bf05a20b4c0018297089610d42f180230d8a02640368e47026e0a7410480348007006c01082bf0046000c14b80359a86030c0c14003852e015421a80031a9e4474221908f039607ec44f4003800644742988db88043006c06380350042079c1bd40218042006c026805900de047c84882a480df000c03785ef0b56041c0e7406f804610e423a816f0306051c126834b0b463cda02cc023004211d401a81c909b61aec33887db01d90136011802108ea140c02c804d023d01760c48515030901660118021006a140c0e8903109aa006c15285870b0217ac0b4805903de081c0fa826b20ca0e2415781eb10922ecc14b84ad01c1016623a804d82de060c8c28146806b0a8c2c082a7023e0444011802108ea006c2f585e90872140c0ad40218036000c05e870d006a244c2658fe300b2046200dc04d00420aac00d811f022200348798132809b00340a34021801a006c08f8021001a013400d811f022210d4095802301120a8c83f85870496093c078806f017a01dc02e406f88ea1a9c34a806e8113006c08f81110256008c0e481d9017a11d406086bf0d7a1a6437e8e4f030a04942748180809b006c08f800d009a3e0c05e8089004611d400d811f02220034095816d2082060a044c3a7025d013600d811f001a04fc00d811f02220034095804d0d2a023c05e84fd01120d147b1812e811f1a54006806f9c9e060a026c24f001a008c03780bd08ea0132037c6490496006c006812b00ba066413081c501b6015202ec4fd002a10748de404d826644440b7401b801a04ac011804d00360a9c82582a50392076412580bd08ea030435d80f10d4e00861d48146803700840378023086a00347d480bd08ea04ac21c804d002a01741d18587055207240ea80c11c8a1afc00d86991fea060a02ec02100de008c21a800d1f5202f423a812b08720aac0268015011e077402e81c90182015435d86bd0cfe1bf404a8569074e176c08e40958036036c3fa818280df05740068015086a01bc8e491cb215604e40b8845b08ba2064165838f0105023e006843500423ea405e815d08720aac026812b0046086404b8c91071e055413281ad0392069c2ee81c680430aac026800d002a04ac011808f012a0084492805500ba063c05e818d018604940c0809b020a09940e7418f802a076466a82251e490636095808f0042003400a892500ba015404a82ab009a13540c6824f177e324404d820f0696351a0c6c4d500460aa440c81c904ca069c8834139849e0a6c86581f681c32ef4076405d886a0382010c00d004207140068023062a060a010c04d0256008c010824f05523ecc0e480bd08ea32140604021801a01740b88095009a005440c8c91052e161414d8fd3224a083c18b802080bb02540068015086a472c09b813501a606c402e8c751fa1))) (q (q (ReplayFast.packedGroup 6 0xfc406d83c30d021aa481480710942031a010c4b3094e010400cc28700050056124820a800712dc001401383de0eaa001c07900ba000c0748cc700f201740ae80038006004603c805d062d000e005801506f6006403c805d0022352410280031cd6008422d816b01b200fc023832d0662004c11684b30eba2ef47ba835f01e205bc03c805d0016350c6a6843b04a9011e1028e6b1a92025c1c881211a86338c6988d471aa2011c0a2835b00a500fe005803f02be350201fc07900ba0cb4198822d0eba12cc6a086eb1779008621a800b204e02cc09a838f02ae0862008c37b00f210d402e845908ca004472b8383002631d428c813a8023338c6a68d4507d2023a001c07900ba31d40108003065e0cb40838179045a12cc04b808501c6129c0088bbc80430c7403c4019803200846a44019803201e4005805508b235046a6808f0baa0dec21d8d5101b201fc1c3854b09ca1bca010c0190016015403c805d002a00848568c751eaa003c01f809b00060e3c1c881951c11008600c80790c0e002c02a84351e3e116c6a6808f0876008200cc00b00aa01e402e807b003201f46a6843b011d026e03c805d18ea2dfc19680028033002c1bd801902be01e402e807b00aa11948d18d4d0316047c21d89ae80f3058403c910919c6352c04d83e3011d026e08a81972272351203cc079032e026c047821b02a9026e0478115032e44e470d8e19015615fc0b0809b07c2063c21d8dd308c63e2c0524115832e064a03cc19700f2352489c8139022a11dc1d54115832e133408a4139831a352a04dc1970272026c09c8055033e066c11081610379066e0cd813900aa067e68e81ab02c2027a0cdc161037d065e08380aa832701e46a4418f887210ec0f0846880f301e40c7872d1a8901e66a580791a85063e1008d4a831b35141118d42805f00bc03840b7816e099c1df4189844e37d20c3c1070225009e139802682eb35240ba80af1b0105d666881871a9205d40c480310106063400641898d1a020c0748c75086a3cc423341879a92041c0c38149001a06240c6c24f041106262198083030a0f520c3c68d0106061c2e7846718ea3c0a0c3c37b01d106161c78587088d060e043833900c203c2008c3ff1f6900160028010800300141758000817702ec000418183d20002028c051000105f60028f3a82f700147f24179a18e0002094c005025105de00281b4805b0004002802c82eb001425a4173800a2a120b7c005165505b60028aae82d314d40004167a0ba00020b0c9fd0001057e0028c9082bb0014923415b800a28da0aac00514b1054600287988017002c0004091800a02420a7c00523f1052e0028768829347cc00041479d2200020a1c0051b3504fe0028c1a827b00143e741399cca000200ac005002900660028018826700040028df682632c34000412f800a18e2096c6190001049664c800082471c040004121800a059a08ed07d0001046674d8000822f3a4c00041158b920002089c5c30001043e2de8000821716a400041078b4e0002082c005166d0406002892081fb001449e40f9800a251207bc00513a503d60028b3081e7001459940f1800a2cba076c005127503ae002894081cb00145b240e3800a091a070c00502ed037e002888681bb001444740d5800a2252067c005112503260028898818f00144eb40c5800a24fa061c005112103060028b6c817b131c00040b9800a090205ac00513a902be2e080008157171c00040a9800a2972050c005149d027e0028ace813b00145bc409b800a2dc204cc0051395025600288ee811f00140a34089800a295a043c005025d01fe08f82a68043047c010407d800a10d403d811f08d602940b5847880f700146488019086a057422d814300f6077475c407b800a324455a4077886600f403b822e80e300144d3405d880e000202cc00510c5015e00083f10fc5015600289dc806310cc0d7402b800a2422011c0050f32054410c400d800a0a3a003c2c100010016000805d0046001400680e90062001c2e08cd6800b00140d0802b004609ba002c031000900ae0008007032e0172002c02b001a000400383f100aa00ac00286290d021aa402e828d00ae0934476801b1255015e000800707e2015401580050c521a14310800100ba008c07480070b820a342df805700b223b417980f508e2044c6d3405980020174146800707e2407449580f5021d00162b883a5000a015e000800707e223dc80e897a800b0e9c1d181ef000a02d427e811f00e203945258207013607fc04c40558056181c011800d00aa20fa015c001000e017414683f10056181c430824d203a21ba015c001000e0174005828d0b7e008c01588eb135e26944de8173086a0bcc02b8471023e04d41ff90be80570004003805d0b820a34011807d02e610d401590c100f6335c22c8c7500b2362c3b082f11db2310469e8a3f05b6349a03ec00100ba001c2e08023015d00ae000800700ba17040118cd718ea1d8418e802a80f7000402e80070b82360202ec03100ba008c05040739822082a02ec173001a008c18b82e900ba3c847ee82e5206608141968c751ead01760008023062e431c0b982e505d21b1410b823d00ba10d41e5861a80bb3c3c1a8820480b3008c856405590720d9441b40418c66000201acd810057359c1158d7280470bbc000401b810e) (ReplayFast.packedGroup 6 0x21c00583390a7e001c004819d09261aac33b82ed06c60d1431386cb0a86140c90f826b001e2f5c86681ef01f1003e1bd80c4800b003c000c0030026021c0088001000e03040798019001200341b280eb01a610d42378afb02760e8403680a88003000c00080050056005408b815d002e05d2002c01308f6000c043801100090006001808700220004002c3f1044e045c061400180060e5418b801308f600ac27f8015020e02f4000855d049e147c2238004802b004407e401381ba000c0438013000e006411381830051004e044812b01d9004600880130036005409580e4801f14fc007401b802203b2009c0890023000c043800b0022007406d80c88023007406d80590026004400e801b033a093c2cc80db04b6035c64e80cf074e058a009c14b0039004601a81010016007400d803508e6004412d815b0c1a027c00986a90b320e9c369401d8036067430686ab0d5a1a0c32782610ae20ce41e2401b8c0e089c06d8473241a0262004c019022e002200bc45f0755005629f8011892a003e2668006801301c4007800300160154303826900120664043809901b601d4176868102ea17ec0bb80452102031a004c0710012002c02a4009800e025424f8009001a181c0018435003212ec0088317032a0622004c00f016a03dc03480c6800f000c003808701ba037c315901b0d561a0c047812f00b5001e001800701b6021a003c00704d20394001808706ca03ca003c003001e042c0898087011e0fdc00485f50d0219ec35486751c961a4400a800719ae31d483580a100c2359a00ac095003603b2003c08f0006127c2cd8087000e03d412784e901a2206a003c43505da01840ba836d08ca01941358feb02221a6c00340118006021a004c00b013a023c001808707ee17f4334810500c20bb400b4007823e07bc09b40038176006400580090006001c0588027045e05c400840078012000c00380190012000c040800b086601341174009801e093c00c801d0062106c00680248007006421980031e7a00540108023000a0f542aa80090079008e007824f003a0822010c00f049e0064219801d07ba04ec1a08c76802b000c79e800f003210cc00680230042043404684cd07560da40174003801e093c00e803305ea000c006817d01c2050c0a691908007003c1278003002a1e5a001c00300160064219814f009a00e401e802d040d000e01982f5001e093c00e801901260b3414581bb022e000c241910d000900ce019800f049e2f0400c8433045e002c070804c800f002c00c84330102021489a8219007a03bc0038025180a02b479e811f1fd500ce00c843307ae0ec4117803900de11a2004c433001100b60f1803d00320f5417c8076804f0034018800700090096219805d08dd000e013800280470144001402189a2000a00ec10f000500660578002802b09e4001401180460522003c3cd086600343f38549024e081c003845d05b209242aa84cc800f000c00680a3021e0f3418f82fd0512093c003400d80060064008831f09060ff400640118006005400c86f7223a02bc008843307ae008470f4019800600540578011086600641ea8083075e0092008c0030032005405e80af092a0c5c00e80830966060c68f80111a6a02e4731817b02e61bac109816d00ce0e246a98d2b09ae05fc131826702063392008c003030600540578019062e020c25380bd003a041c1018d611ad2029c2a08269038634440738ccb005a354c01b84990eba0e3c008815f0066488c233402d8006005418b80190306358405e801d1ad20dd4024802d015e020c083849506fe35940c2848f019633940a28109016d00de0018015062e006405780fb010500d60018263001900b60018183002a02bc014c3171ac500960018019002a02bc78184668033000c00a8025015e10cc05880bd08ba3f2c78282d5221a022c006814f08422e4c092802702a600b41ee801913e1009600a831703060e5401280870006002c05e80af0052358c11380590192127c06a8567019d00a600180af01ba089c6b14025802a02f40a88f04802b061c2328187020e116c23080351cd602ec18b801502520444012813307e2093c1ec84471a0a02140a8804f0122046c08f80290422010c020819908e2021c66b8cb9008e358476e877f0d020d743548491097100d605d83170009009602f80630029008601d802c803b12ac16a80048033051c90d83af064a00b2008c52f071e04b2007c00d000500160018083015e00d2001c005023a000c085800f0302048c1408118801f000c1678005800601e40b38005001e0044102855507e9003e001800502f2042c00c4005801e001436780ff02b2412c0014005803a0014069800302d201e418b80370409007600181670042133200cc24f092d003e002803f0006094c0b48167099a126473d800f00322ef4098848f042e04f4102400f800605a403c8e7b02ce13340078025003a034c08581b7095212cc0c88205019a00de2328d431e3e01aa002c00302d2331c073800302d200fc6638c7502ce133400284b3065a05cc5de400580f2000c0b48053198e03a424f843518ea0c74025820508b211940028d0b1b42350c6a6805700e648dc0a080371aa234c46a380bf1eb232ba029c1a1027e343a023c0db00d500fe07b800302d2021c04a808f086a0e9403c83390c0e)) (q (ReplayFast.packedGroup 2 0x7c6f9400b8006004c000853f000e021c19c80050012067424986ab0d06002c0068d7102c90036001808701b6037a005c00300260004043800b067214fc00380050012067424986ab0cee0bb41b18345202a01941b280d30c4e1b2c00685430a06487c00785cf027603145eb80f8801f000c00280130002) (ReplayFast.packedGroup 0 0x18013010e000429f800706720c5c0028009033a002c0d080a105da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28205 : (runProg 6 (evenMask 217) (s28205,get4 s28205 0) p28205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h100 h102 h107 h112 h114 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28205 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4626 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1132 7),(R Z5149 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2257,(R Z5757 u107 107),Z2257,Z2257⟩,⟨Z3341,(R Z7610 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z320 71),(R Z4809 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1388,(R (R Z5264 u22 22) u102 102),Z1388,Z1388⟩,⟨(R u121 Z2547 121),(R (R Z6010 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3712⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4918 u14 14) u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1700 65),(R Z5497 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2821 u102 102) u114 114),(R (R (R Z6783 u4 4) u28 28) u68 68),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u1 Z825 1),(R (R Z5026 u14 14) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2007 71),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R (R (R Z6876 u4 4) u52 52) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4711,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R Z5170 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,(R (R Z5790 u107 107) u114 114),Z2336,Z2336⟩,⟨Z3439,(R Z7755 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4841 u76 76) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1490 93),(R (R Z5284 u22 22) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2635 u52 52),(R Z6362 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩,⟨⟨(R u93 Z641 93),(R (R Z4953 u14 14) u32 32),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1765,(R (R Z5594 u32 32) u100 100),Z1765,Z1765⟩,⟨Z2859,(R (R Z6811 u4 4) u68 68),Z2859,Z2859⟩,(R Z4044 u76 76)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5055 u14 14),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5675 u100 100) u107 107),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z3033 57),(R Z6996 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4432 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4746 u14 14) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1230 u84 84),(R Z5214 u22 22),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2423 u48 48),(R Z5815 u107 107),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3525⟩,⟨⟨(R u65 Z415 65),(R Z4866 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1584,(R (R Z5431 u32 32) u100 100),Z1584,Z1584⟩,⟨Z2663,(R (R Z6734 u4 4) u68 68),Z2663,Z2663⟩,Z3820⟩,⟨⟨(R u7 Z714 7),(R (R Z4988 u14 14) u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5613 u32 32),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2888,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2888,Z2888⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z969,(R (R Z5090 u84 84) u100 100),Z969,Z969⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5701 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3117,Z7153,Z3117,Z3117⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4769 u22 22) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5246 u22 22) u32 32),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u112 Z2493 112),(R Z5859 u114 114),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3620⟩,⟨⟨Z473,(R Z4896 u76 76),Z473,Z473⟩,⟨Z1649,(R Z5452 u100 100),Z1649,Z1649⟩,⟨(R Z2745 u61 61),(R (R Z6753 u4 4) u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3858⟩,⟨⟨Z758,(R (R Z5007 u14 14) u102 102),Z758,Z758⟩,⟨Z1937,(R Z5631 u32 32),Z1937,Z1937⟩,⟨(R Z2928 u128 128),(R (R Z6858 u4 4) u68 68),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4223 u22 22)⟩,⟨⟨Z1072,(R (R Z5128 u84 84) u100 100),Z1072,Z1072⟩,⟨Z2196,(R (R Z5722 u102 102) u107 107),Z2196,Z2196⟩,⟨Z3255,(R Z7375 u52 52),Z3255,Z3255⟩,(R Z4539 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4675 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),(R Z5155 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5763,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3384,(R Z7733 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4828 u32 32) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1392,(R Z5269 u22 22),Z1392,Z1392⟩,⟨Z2570,Z6038,Z2570,Z2570⟩,Z3718⟩,⟨⟨Z550,(R (R (R Z4924 u14 14) u22 22) u32 32),Z550,Z550⟩,⟨Z1706,Z5503,Z1706,Z1706⟩,⟨Z2830,(R (R Z6789 u4 4) u68 68),Z2830,Z2830⟩,(R (R Z3976 u14 14) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5032 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),(R (R Z5661 u100 100) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6880 u4 4) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4355⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R (R Z5181 u84 84) u114 114),Z1182,Z1182⟩,⟨(R Z2345 u125 125),(R Z5794 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3470,Z7799,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4848 u76 76) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5290 u22 22),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2643,(R (R Z6713 u4 4) u68 68),Z2643,Z2643⟩,Z3780⟩,⟨⟨Z680,(R (R Z4957 u14 14) u107 107),Z680,Z680⟩,⟨Z1791,(R (R Z5598 u32 32) u102 102),Z1791,Z1791⟩,⟨Z2864,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2864,Z2864⟩,(R (R Z4071 u14 14) u32 32)⟩,⟨⟨Z917,(R (R (R Z5061 u22 22) u84 84) u100 100),Z917,Z917⟩,⟨(R u57 Z2095 57),(R (R Z5679 u100 100) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z7085 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4447 u32 32) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4750 u14 14) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1234 u84 84),(R Z5220 u22 22),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u112 Z2431 112),(R Z5826 u114 114),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3566⟩,⟨⟨(R u65 Z424 65),(R (R Z4871 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1589,(R (R Z5437 u32 32) u114 114),Z1589,Z1589⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R Z6739 u4 4) u68 68),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3826⟩,⟨⟨(R u7 Z725 7),(R (R Z4992 u14 14) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1876,(R (R Z5617 u32 32) u107 107),Z1876,Z1876⟩,⟨Z2905,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2905,Z2905⟩,(R Z4160 u84 84)⟩,⟨⟨Z1023,(R (R (R Z5115 u32 32) u84 84) u100 100),Z1023,Z1023⟩,⟨Z2164,(R Z5705 u100 100),Z2164,Z2164⟩,⟨(R Z3123 u128 128),Z7158,(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4774 u22 22) u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1361,(R (R Z5250 u22 22) u100 100),Z1361,Z1361⟩,⟨(R (R u112 Z2503 112) u128 128),Z5864,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3653⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4903 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5462 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2755,(R (R Z6759 u4 4) u68 68),Z2755,Z2755⟩,Z3862⟩,⟨⟨Z787,(R (R Z5011 u14 14) u102 102),Z787,Z787⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5642 u32 32) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R (R Z6862 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4243 u22 22)⟩,⟨⟨Z1108,(R (R Z5134 u84 84) u100 100),Z1108,Z1108⟩,⟨Z2207,(R (R Z5739 u102 102) u114 114),Z2207,Z2207⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7523 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4687 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1149 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5775 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3390,(R Z7744 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4833 u32 32) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5274 u22 22),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6134,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3733⟩,⟨⟨Z599,(R (R (R Z4928 u14 14) u22 22) u107 107),Z599,Z599⟩,⟨Z1725,Z5507,Z1725,Z1725⟩,⟨Z2850,(R (R Z6798 u4 4) u68 68),Z2850,Z2850⟩,(R Z4010 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z5044 u14 14) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2022 71),(R (R Z5666 u100 100) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4363⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4736 u14 14) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1210,(R Z5189 u84 84),Z1210,Z1210⟩,⟨(R u126 Z2384 126),(R (R Z5804 u107 107) u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,(R Z7813 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4853 u76 76) u102 102) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5300 u22 22) u114 114),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2648,(R (R Z6723 u4 4) u68 68),Z2648,Z2648⟩,Z3786⟩,⟨⟨Z689,(R (R (R Z4979 u14 14) u32 32) u100 100),Z689,Z689⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5604 u32 32) u102 102),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2869,(R (R (R Z6829 u4 4) u28 28) u68 68),Z2869,Z2869⟩,(R Z4083 u14 14)⟩,⟨⟨Z943,(R (R Z5065 u22 22) u84 84),Z943,Z943⟩,⟨(R u121 Z2119 121),(R Z5686 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z7132 u28 28),Z3071,Z3071⟩,(R Z4459 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5237 u22 22) u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2453 u107 107),Z5834,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3572⟩,⟨⟨(R u65 Z431 65),(R (R Z4877 u76 76) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1594 93),(R (R Z5443 u100 100) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z6743 u4 4) u68 68),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3830⟩,⟨⟨(R u71 Z740 71),(R (R Z4997 u14 14) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1919 u102 102),(R (R Z5622 u32 32) u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2911,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2911,Z2911⟩,(R (R Z4203 u22 22) u32 32)⟩,⟨⟨(R u93 Z1051 93),(R (R Z5119 u32 32) u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2177,(R Z5713 u102 102),Z2177,Z2177⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7249 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,(R Z4503 u100 100)⟩⟩,⟨⟨⟨Z294,(R (R Z4779 u22 22) u76 76),Z294,Z294⟩,⟨Z1368,(R (R Z5255 u22 22) u100 100),Z1368,Z1368⟩,⟨Z2507,Z5871,Z2507,Z2507⟩,Z3672⟩,⟨⟨Z493,(R (R (R Z4909 u14 14) u84 84) u100 100),Z493,Z493⟩,⟨(R u1 Z1672 1),(R (R Z5475 u107 107) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2766 u125 125),(R (R Z6771 u4 4) u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3868⟩,⟨⟨(R u112 Z799 112),(R Z5016 u14 14),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u7 Z1984 7),(R Z5646 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R (R Z6866 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4251 u22 22)⟩,⟨⟨Z1115,(R (R Z5138 u84 84) u102 102),Z1115,Z1115⟩,⟨Z2242,(R Z5745 u102 102),Z2242,Z2242⟩,⟨Z3319,(R Z7530 u28 28),Z3319,Z3319⟩,(R Z4590 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4699,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),(R (R Z5164 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2321 u61 61),Z5784,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,(R Z7750 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4837 u32 32) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5279 u22 22) u107 107) u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2629,Z6166,Z2629,Z2629⟩,Z3739⟩,⟨⟨Z629,(R (R Z4933 u14 14) u22 22),Z629,Z629⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5589 u32 32) u100 100) u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2854,(R (R Z6803 u4 4) u68 68),Z2854,Z2854⟩,(R Z4030 u76 76)⟩,⟨⟨Z864,(R Z5051 u14 14),Z864,Z864⟩,⟨Z2042,(R Z5670 u100 100),Z2042,Z2042⟩,⟨(R u57 Z3029 57),(R Z6949 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4424 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4741 u14 14) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1223,(R (R Z5210 u22 22) u100 100),Z1223,Z1223⟩,⟨Z2401,(R Z5809 u107 107),Z2401,Z2401⟩,⟨Z3512,(R Z7828 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4859 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1580 93),(R Z5308 u22 22),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2658,(R (R (R Z6729 u4 4) u52 52) u68 68),Z2658,Z2658⟩,Z3803⟩,⟨⟨(R Z703 u94 94),(R (R Z4983 u14 14) u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1823,(R (R Z5608 u32 32) u107 107),Z1823,Z1823⟩,⟨Z2875,(R (R Z6834 u4 4) u68 68),Z2875,Z2875⟩,(R (R Z4099 u14 14) u114 114)⟩,⟨⟨(R Z964 u84 84),(R (R Z5070 u22 22) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2136,(R (R Z5696 u100 100) u114 114),Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7146,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4469 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4764 u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5242 u22 22) u32 32),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u112 Z2485 112),(R Z5854 u114 114),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3608⟩,⟨⟨(R u26 Z454 26),(R (R Z4890 u76 76) u114 114),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1604,(R (R Z5448 u100 100) u114 114),Z1604,Z1604⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6747 u4 4) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3839⟩,⟨⟨(R u71 Z748 71),(R (R Z5001 u14 14) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1923,(R Z5627 u32 32),Z1923,Z1923⟩,⟨Z2920,(R (R (R Z6854 u4 4) u52 52) u68 68),Z2920,Z2920⟩,(R (R Z4211 u22 22) u102 102)⟩,⟨⟨(R u93 Z1058 93),(R (R Z5124 u32 32) u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2186,(R (R Z5717 u102 102) u107 107),Z2186,Z2186⟩,⟨(R (R Z3233 u61 61) u64 64),Z7268,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4511 u100 100)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4783 u22 22) u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1373,(R (R (R Z5259 u22 22) u102 102) u107 107),Z1373,Z1373⟩,⟨(R u57 Z2516 57),(R (R Z5978 u4 4) u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3696⟩,⟨⟨Z515,(R (R Z4913 u14 14) u84 84),Z515,Z515⟩,⟨(R u65 Z1692 65),(R Z5482 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2771 u125 125),(R (R (R Z6777 u4 4) u52 52) u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3882⟩,⟨⟨Z811,(R Z5020 u14 14),Z811,Z811⟩,⟨(R u7 Z1993 7),(R Z5651 u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R (R Z6870 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4323 u100 100)⟩,⟨⟨(R Z1124 u94 94),(R (R Z5145 u84 84) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2250,(R Z5750 u102 102),Z2250,Z2250⟩,⟨Z3333,Z7548,Z3333,Z3333⟩,(R Z4610 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4627 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1135 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2258,(R Z5759 u107 107),Z2258,Z2258⟩,⟨Z3372,(R Z7632 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z321 71),(R Z4811 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1389,(R (R Z5266 u22 22) u102 102),Z1389,Z1389⟩,⟨(R u121 Z2548 121),(R (R Z6014 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4919 u14 14) u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),(R Z5498 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,(R (R Z6785 u4 4) u68 68),Z2825,Z2825⟩,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z827 1),(R (R Z5027 u14 14) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2010 71),(R (R Z5658 u100 100) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R (R Z6877 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R Z5171 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2339,(R Z5791 u107 107),Z2339,Z2339⟩,⟨Z3445,(R Z7763 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5286 u22 22) u114 114),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2637 u52 52),(R Z6394 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3775⟩,⟨⟨(R u93 Z644 93),(R (R Z4954 u14 14) u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1767,(R (R Z5595 u32 32) u100 100),Z1767,Z1767⟩,⟨Z2860,(R (R Z6813 u4 4) u68 68),Z2860,Z2860⟩,(R Z4046 u76 76)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5056 u14 14),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2083,(R (R Z5676 u100 100) u107 107),Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R Z7043 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4435 u32 32) u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4747 u14 14) u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1231 u84 84),(R (R Z5216 u22 22) u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2426 u48 48),(R Z5816 u107 107),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3545⟩,⟨⟨(R u65 Z418 65),(R Z4867 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1585,(R Z5433 u32 32),Z1585,Z1585⟩,⟨Z2664,(R (R Z6735 u4 4) u68 68),Z2664,Z2664⟩,Z3823⟩,⟨⟨(R u7 Z716 7),(R (R Z4989 u14 14) u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5614 u32 32),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z6840 u4 4) u28 28) u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4145 u84 84) u102 102)⟩,⟨⟨Z971,(R (R Z5093 u84 84) u107 107),Z971,Z971⟩,⟨(R Z2160 u58 58),(R Z5702 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3118 u128 128),Z7154,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z4479 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R (R (R Z5247 u22 22) u100 100) u102 102),Z1341,Z1341⟩,⟨(R u112 Z2495 112),(R Z5860 u114 114),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3645⟩,⟨⟨Z484,(R Z4899 u76 76),Z484,Z484⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5453 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2746,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2746,Z2746⟩,Z3859⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5008 u14 14) u102 102),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5639 u32 32) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2929 u128 128),(R (R Z6859 u4 4) u68 68),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R (R Z4231 u22 22) u114 114)⟩,⟨⟨Z1103,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1103,Z1103⟩,⟨Z2198,(R (R Z5723 u102 102) u107 107),Z2198,Z2198⟩,⟨Z3256,(R Z7381 u52 52),Z3256,Z3256⟩,(R Z4546 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4679 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1145 7),(R Z5156 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,Z5764,Z2295,Z2295⟩,⟨Z3385,(R (R Z7739 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1393,(R (R Z5271 u22 22) u114 114),Z1393,Z1393⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6078,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3719⟩,⟨⟨Z553,(R (R (R Z4925 u14 14) u22 22) u100 100),Z553,Z553⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨Z2836,(R (R Z6790 u4 4) u68 68),Z2836,Z2836⟩,(R Z3990 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5034 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),(R (R Z5662 u100 100) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6881 u4 4) u52 52) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4356⟩⟩,⟨⟨⟨Z35,Z4731,Z35,Z35⟩,⟨Z1189,(R (R Z5182 u84 84) u114 114),Z1189,Z1189⟩,⟨(R Z2346 u125 125),(R Z5795 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3471,Z7800,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4849 u76 76) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R Z5291 u22 22),Z1553,Z1553⟩,⟨Z2645,(R (R Z6714 u4 4) u68 68),Z2645,Z2645⟩,Z3782⟩,⟨⟨Z682,(R (R Z4960 u14 14) u114 114),Z682,Z682⟩,⟨Z1803,(R (R (R Z5599 u32 32) u102 102) u107 107),Z1803,Z1803⟩,⟨Z2865,(R (R Z6821 u4 4) u68 68),Z2865,Z2865⟩,(R (R Z4074 u14 14) u100 100)⟩,⟨⟨Z926,(R (R (R Z5062 u22 22) u84 84) u102 102),Z926,Z926⟩,⟨(R u57 Z2099 57),(R (R Z5681 u100 100) u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3055 121),(R Z7108 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4451 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R Z5221 u22 22),Z1235,Z1235⟩,⟨(R u112 Z2435 112),(R Z5827 u114 114),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3568⟩,⟨⟨(R u65 Z427 65),(R (R Z4872 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1590 93),(R Z5439 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2714 u84 84) u114 114),(R (R Z6740 u4 4) u68 68),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3827⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4993 u14 14) u100 100) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,(R (R (R Z5619 u32 32) u107 107) u114 114),Z1879,Z1879⟩,⟨Z2907,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2907,Z2907⟩,(R Z4180 u84 84)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5116 u32 32) u84 84) u102 102),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2166,(R Z5706 u100 100),Z2166,Z2166⟩,⟨(R u126 Z3204 126),Z7163,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨Z284,(R (R (R Z4775 u22 22) u76 76) u107 107),Z284,Z284⟩,⟨(R Z1363 u28 28),(R (R (R Z5252 u22 22) u100 100) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u112 Z2504 112) u128 128),Z5866,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3656⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4904 u14 14) u22 22) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨Z2757,(R (R Z6760 u4 4) u68 68),Z2757,Z2757⟩,Z3863⟩,⟨⟨(R u112 Z788 112),(R (R Z5012 u14 14) u107 107),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5643 u32 32),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R (R Z6863 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4246 u22 22)⟩,⟨⟨Z1109,(R (R Z5135 u84 84) u100 100),Z1109,Z1109⟩,⟨Z2209,(R (R Z5740 u102 102) u114 114),Z2209,Z2209⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7524 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4567 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4688 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),(R (R Z5161 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5776 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3412,(R Z7745 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4834 u32 32) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5275 u22 22),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6142,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4929 u14 14) u22 22),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1726,Z5508,Z1726,Z1726⟩,⟨Z2851,(R (R Z6799 u4 4) u68 68),Z2851,Z2851⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z5045 u14 14) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2023 71),(R Z5667 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6896,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4421 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1212,(R Z5190 u84 84),Z1212,Z1212⟩,⟨(R u126 (R u112 Z2386 112) 126),(R (R Z5805 u107 107) u114 114),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3501,(R Z7815 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4855 u76 76) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5301 u22 22) u114 114),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2649,(R (R Z6724 u4 4) u68 68),Z2649,Z2649⟩,Z3787⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4980 u14 14) u32 32) u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1817 u107 107),(R (R Z5605 u32 32) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2872,(R (R Z6830 u4 4) u68 68),Z2872,Z2872⟩,(R Z4084 u14 14)⟩,⟨⟨Z954,(R (R (R Z5067 u22 22) u84 84) u114 114),Z954,Z954⟩,⟨(R u121 Z2126 121),(R (R Z5693 u100 100) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7133 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4463 u32 32)⟩⟩,⟨⟨⟨Z194,(R (R Z4758 u76 76) u84 84),Z194,Z194⟩,⟨(R u121 Z1277 121),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2481 112),Z5835,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3574⟩,⟨⟨Z440,(R Z4879 u76 76),Z440,Z440⟩,⟨(R u93 Z1595 93),(R Z5444 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R Z6744 u4 4) u68 68),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z3833⟩,⟨⟨(R u71 Z742 71),(R (R Z4998 u14 14) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1920 u102 102),(R (R Z5623 u32 32) u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2914,(R (R Z6848 u4 4) u68 68),Z2914,Z2914⟩,(R (R Z4206 u22 22) u100 100)⟩,⟨⟨Z1053,(R (R (R Z5121 u32 32) u84 84) u114 114),Z1053,Z1053⟩,⟨Z2180,(R Z5714 u102 102),Z2180,Z2180⟩,⟨Z3211,(R Z7250 u28 28),Z3211,Z3211⟩,(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z4780 u22 22) u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1369,(R (R Z5256 u22 22) u100 100),Z1369,Z1369⟩,⟨(R u57 Z2509 57),Z5872,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3674⟩,⟨⟨Z500,(R (R (R Z4910 u14 14) u84 84) u102 102),Z500,Z500⟩,⟨(R u1 Z1674 1),(R Z5477 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2767 u125 125),(R (R Z6772 u4 4) u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3875⟩,⟨⟨(R u112 Z800 112),(R Z5017 u14 14),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u7 Z1986 7),(R Z5648 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z6867 u4 4) u52 52) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4319 u32 32)⟩,⟨⟨Z1118,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1118,Z1118⟩,⟨Z2244,(R Z5747 u102 102),Z2244,Z2244⟩,⟨Z3323,Z7541,Z3323,Z3323⟩,(R (R Z4599 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4703,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R (R Z5166 u84 84) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2330,Z5785,Z2330,Z2330⟩,⟨Z3425,(R Z7751 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z334,(R (R (R Z4838 u76 76) u100 100) u102 102),Z334,Z334⟩,⟨(R u93 Z1484 93),(R (R Z5280 u22 22) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2632,Z6246,Z2632,Z2632⟩,Z3754⟩,⟨⟨(R u93 Z631 93),(R (R Z4934 u14 14) u22 22),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5590 u32 32) u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2855,(R (R (R Z6804 u4 4) u52 52) u68 68),Z2855,Z2855⟩,(R Z4035 u76 76)⟩,⟨⟨(R u26 Z866 26),(R Z5052 u14 14),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z2054 u48 48),(R Z5671 u100 100),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z3030 57),Z6976,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4427 u32 32) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1224,(R (R Z5211 u22 22) u102 102),Z1224,Z1224⟩,⟨Z2413,(R Z5811 u107 107),Z2413,Z2413⟩,⟨Z3515,(R Z7830 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z398 1),(R Z4860 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1581 93),(R Z5309 u22 22),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2660,(R (R Z6731 u4 4) u68 68),Z2660,Z2660⟩,Z3805⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4985 u14 14) u32 32) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1829,(R Z5609 u32 32),Z1829,Z1829⟩,⟨Z2876,(R (R Z6835 u4 4) u68 68),Z2876,Z2876⟩,(R Z4103 u14 14)⟩,⟨⟨(R Z966 u84 84),(R (R Z5071 u22 22) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2138,(R (R Z5697 u100 100) u114 114),Z2138,Z2138⟩,⟨Z3105,Z7147,Z3105,Z3105⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4765 u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5243 u22 22) u32 32),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u112 Z2487 112),(R Z5855 u114 114),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3610⟩,⟨⟨(R u26 Z456 26),(R (R Z4891 u76 76) u114 114),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1637,(R Z5449 u100 100),Z1637,Z1637⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6749 u4 4) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3840⟩,⟨⟨(R u71 Z749 71),(R (R Z5002 u14 14) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1925,(R Z5628 u32 32),Z1925,Z1925⟩,⟨Z2923,(R (R Z6855 u4 4) u68 68),Z2923,Z2923⟩,(R Z4213 u22 22)⟩,⟨⟨(R u93 Z1060 93),(R (R Z5125 u32 32) u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2187,(R (R (R Z5719 u102 102) u107 107) u114 114),Z2187,Z2187⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7270 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4518 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4801 u76 76) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1374,(R (R Z5260 u22 22) u102 102),Z1374,Z1374⟩,⟨(R u57 Z2518 57),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨Z519,(R (R (R Z4915 u14 14) u84 84) u114 114),Z519,Z519⟩,⟨(R u65 Z1694 65),Z5484,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2800 126),(R (R Z6779 u4 4) u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3883⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5023 u14 14) u107 107) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),(R Z5652 u32 32),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R (R (R Z6872 u4 4) u52 52) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4326 u102 102)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5146 u84 84) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2251,(R Z5752 u102 102),Z2251,Z2251⟩,⟨Z3335,(R Z7566 u52 52),Z3335,Z3335⟩,(R Z4614 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4631,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1137 7),(R Z5153 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2262,(R Z5760 u107 107),Z2262,Z2262⟩,⟨Z3373,(R Z7648 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4826 u32 32) u76 76) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,(R (R Z5267 u22 22) u102 102),Z1390,Z1390⟩,⟨(R u121 Z2550 121),(R (R Z6018 u4 4) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3715⟩,⟨⟨(R Z545 u107 107),(R (R Z4920 u14 14) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1703 65),Z5499,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,(R (R Z6786 u4 4) u68 68),Z2826,Z2826⟩,Z3955⟩,⟨⟨(R u65 Z840 65),(R (R Z5028 u14 14) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2012 71),(R (R Z5659 u100 100) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R (R Z6878 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4353⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R (R Z5179 u84 84) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2342 u125 125),(R Z5792 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,(R Z7765 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4845 u76 76) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5288 u22 22),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2640,(R (R Z6562 u28 28) u52 52),Z2640,Z2640⟩,Z3776⟩,⟨⟨Z647,(R (R Z4955 u14 14) u102 102),Z647,Z647⟩,⟨Z1770,(R (R Z5596 u32 32) u100 100),Z1770,Z1770⟩,⟨Z2862,(R (R Z6814 u4 4) u68 68),Z2862,Z2862⟩,(R (R Z4055 u14 14) u22 22)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5058 u22 22) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2086 57),(R (R Z5677 u100 100) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),Z7049,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4439 u32 32)⟩⟩,⟨⟨⟨Z88,(R (R Z4748 u14 14) u76 76),Z88,Z88⟩,⟨Z1232,(R Z5218 u22 22),Z1232,Z1232⟩,⟨(R u112 Z2429 112),(R Z5824 u114 114),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3563⟩,⟨⟨(R u65 Z421 65),(R (R Z4868 u76 76) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1586,(R (R Z5434 u32 32) u107 107),Z1586,Z1586⟩,⟨Z2665,(R (R Z6737 u4 4) u68 68),Z2665,Z2665⟩,Z3824⟩,⟨⟨(R u7 Z722 7),(R (R Z4990 u14 14) u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,(R Z5615 u32 32),Z1871,Z1871⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z6841 u4 4) u28 28) u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4147 u84 84) u102 102)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5094 u84 84),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5703 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3119 u128 128),Z7155,(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4772 u22 22) u76 76) u100 100),Z247,Z247⟩,⟨Z1355,(R (R Z5248 u22 22) u100 100),Z1355,Z1355⟩,⟨(R u112 Z2498 112),(R Z5861 u114 114),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3647⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4900 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5456 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2748,(R (R Z6756 u4 4) u68 68),Z2748,Z2748⟩,Z3860⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z5009 u14 14) u102 102),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R Z1946 u46 46),(R (R Z5640 u32 32) u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2930 u128 128),(R (R Z6860 u4 4) u68 68),(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4235 u22 22)⟩,⟨⟨Z1105,(R (R Z5130 u84 84) u100 100),Z1105,Z1105⟩,⟨Z2202,(R Z5728 u102 102),Z2202,Z2202⟩,⟨Z3257,(R Z7491 u28 28),Z3257,Z3257⟩,(R Z4550 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4683 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1146 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2306,Z5766,Z2306,Z2306⟩,⟨Z3386,(R Z7742 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4830 u32 32) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1427,(R Z5272 u22 22),Z1427,Z1427⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6114,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3721⟩,⟨⟨Z559,(R (R (R Z4926 u14 14) u22 22) u102 102),Z559,Z559⟩,⟨Z1723,Z5505,Z1723,Z1723⟩,⟨Z2839,(R (R (R Z6791 u4 4) u52 52) u68 68),Z2839,Z2839⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R Z5042 u14 14) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),(R (R Z5663 u100 100) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z6883 u4 4) u52 52) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4360⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,(R Z5185 u84 84),Z1201,Z1201⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z5802 u107 107) u114 114),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3472,(R Z7801 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1571,(R (R Z5298 u22 22) u114 114),Z1571,Z1571⟩,⟨Z2646,(R (R Z6716 u4 4) u68 68),Z2646,Z2646⟩,Z3783⟩,⟨⟨Z683,(R Z4962 u14 14),Z683,Z683⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5600 u32 32) u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2866,(R (R Z6822 u4 4) u68 68),Z2866,Z2866⟩,(R (R Z4078 u14 14) u102 102)⟩,⟨⟨Z938,(R (R Z5063 u22 22) u84 84),Z938,Z938⟩,⟨(R u121 Z2115 121),(R Z5683 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),(R Z7118 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4453 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5235 u22 22) u32 32) u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u112 Z2437 112),Z5830,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3569⟩,⟨⟨(R u65 Z428 65),(R (R Z4874 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1591 93),(R Z5441 u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R Z6741 u4 4) u68 68),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z3828⟩,⟨⟨(R u71 Z736 71),(R (R Z4994 u14 14) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1908,(R (R Z5620 u32 32) u107 107),Z1908,Z1908⟩,⟨Z2908,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2908,Z2908⟩,(R Z4183 u84 84)⟩,⟨⟨(R Z1046 u22 22),(R (R Z5117 u32 32) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2171,(R Z5707 u100 100),Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z7172 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨Z287,(R (R Z4776 u22 22) u76 76),Z287,Z287⟩,⟨(R Z1364 u28 28),(R (R Z5253 u22 22) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u112 Z2505 112) u128 128),Z5868,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3658⟩,⟨⟨(R Z491 u90 90),(R (R Z4906 u14 14) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),Z5469,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,(R (R (R Z6762 u4 4) u52 52) u68 68),Z2758,Z2758⟩,Z3864⟩,⟨⟨(R u112 Z794 112),(R Z5013 u14 14),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5644 u32 32),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R (R Z6864 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4247 u22 22)⟩,⟨⟨Z1112,(R (R Z5136 u84 84) u100 100),Z1112,Z1112⟩,⟨Z2210,(R (R Z5741 u102 102) u114 114),Z2210,Z2210⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7527 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4691 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1161 71),(R (R Z5162 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5777 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3413,(R (R Z7746 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4835 u32 32) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5276 u22 22),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2613,Z6158,Z2613,Z2613⟩,Z3737⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4931 u14 14) u22 22) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1729,(R (R (R Z5587 u32 32) u100 100) u102 102),Z1729,Z1729⟩,⟨Z2852,(R (R Z6801 u4 4) u68 68),Z2852,Z2852⟩,(R Z4018 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5046 u14 14) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,(R Z5668 u100 100),Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4422 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4739 u14 14) u76 76) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1217,(R Z5192 u84 84),Z1217,Z1217⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z5807 u107 107),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3505,(R Z7817 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4857 u76 76) u102 102),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1578 u32 32),(R (R Z5302 u22 22) u114 114),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2652,(R (R Z6726 u4 4) u68 68),Z2652,Z2652⟩,Z3789⟩,⟨⟨(R Z701 u94 94),(R (R Z4981 u14 14) u32 32),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1819,(R (R Z5606 u32 32) u102 102),Z1819,Z1819⟩,⟨Z2873,(R (R Z6831 u4 4) u68 68),Z2873,Z2873⟩,(R Z4091 u14 14)⟩,⟨⟨Z958,(R (R Z5068 u22 22) u84 84),Z958,Z958⟩,⟨(R u121 Z2128 121),(R (R Z5694 u100 100) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7134 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4464 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4760 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5239 u22 22) u32 32),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u112 Z2482 112),Z5837,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3575⟩,⟨⟨(R u26 Z443 26),(R Z4881 u76 76),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1597,(R (R Z5445 u100 100) u107 107),Z1597,Z1597⟩,⟨Z2719,(R (R Z6745 u4 4) u68 68),Z2719,Z2719⟩,Z3835⟩,⟨⟨(R u71 Z745 71),(R (R Z4999 u14 14) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1921 u102 102),(R (R Z5624 u32 32) u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2916,(R (R Z6849 u4 4) u68 68),Z2916,Z2916⟩,(R (R Z4207 u22 22) u100 100)⟩,⟨⟨(R u93 Z1054 93),(R (R Z5122 u32 32) u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2183,(R Z5715 u102 102),Z2183,Z2183⟩,⟨Z3231,(R Z7253 u28 28),Z3231,Z3231⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4781 u22 22) u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1370,(R (R Z5257 u22 22) u100 100),Z1370,Z1370⟩,⟨(R u57 Z2512 57),(R (R Z5958 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3675⟩,⟨⟨Z503,(R (R Z4911 u14 14) u84 84),Z503,Z503⟩,⟨(R u1 Z1675 1),(R Z5478 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2769 u125 125),(R (R Z6774 u4 4) u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3880⟩,⟨⟨(R u112 Z804 112),(R Z5018 u14 14),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u7 Z1987 7),(R Z5649 u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R (R Z6868 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4321 u100 100)⟩,⟨⟨Z1121,(R (R (R Z5142 u84 84) u102 102) u114 114),Z1121,Z1121⟩,⟨Z2245,(R Z5748 u102 102),Z2245,Z2245⟩,⟨Z3326,Z7542,Z3326,Z3326⟩,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4704,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R Z5168 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2332,Z5786,Z2332,Z2332⟩,⟨Z3427,(R (R Z7752 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4839 u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1485 93),(R (R Z5281 u22 22) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2633,Z6258,Z2633,Z2633⟩,Z3756⟩,⟨⟨Z632,(R (R Z4935 u14 14) u22 22),Z632,Z632⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5592 u32 32) u100 100) u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2856,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2856,Z2856⟩,(R Z4038 u76 76)⟩,⟨⟨(R u26 Z879 26),(R Z5053 u14 14),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u112 Z2064 112),(R (R Z5672 u100 100) u107 107),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3031 57),(R Z6993 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4429 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4743 u14 14) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1228,(R Z5212 u22 22),Z1228,Z1228⟩,⟨Z2415,(R Z5812 u107 107),Z2415,Z2415⟩,⟨Z3519,(R Z7832 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4862 u76 76) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u93 Z1582 93),(R Z5310 u22 22),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2661,(R (R Z6732 u4 4) u68 68),Z2661,Z2661⟩,Z3806⟩,⟨⟨(R u7 Z710 7),(R (R Z4986 u14 14) u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1839 u52 52),(R (R Z5611 u32 32) u114 114),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2877,(R (R (R Z6837 u4 4) u52 52) u68 68),Z2877,Z2877⟩,(R Z4107 u14 14)⟩,⟨⟨(R Z967 u84 84),(R (R Z5072 u22 22) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2145,(R Z5698 u100 100),Z2145,Z2145⟩,⟨Z3106,Z7148,Z3106,Z3106⟩,(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4766 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u26 Z1296 26),(R (R Z5244 u22 22) u32 32),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u112 Z2489 112),(R Z5857 u114 114),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3611⟩,⟨⟨(R u26 Z460 26),(R (R Z4892 u76 76) u114 114),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1638,(R Z5450 u100 100),Z1638,Z1638⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6750 u4 4) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3841⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5003 u14 14) u102 102) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1928,(R Z5629 u32 32),Z1928,Z1928⟩,⟨(R Z2925 u128 128),(R (R Z6856 u4 4) u68 68),(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R Z4215 u22 22)⟩,⟨⟨(R u93 Z1064 93),(R (R Z5126 u32 32) u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2188,(R (R Z5720 u102 102) u107 107),Z2188,Z2188⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7354 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4531 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4804 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1376,(R (R (R Z5262 u22 22) u102 102) u114 114),Z1376,Z1376⟩,⟨(R u57 Z2525 57),(R (R Z5998 u4 4) u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3708⟩,⟨⟨(R Z540 u76 76),(R (R Z4916 u14 14) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5495 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2807 126),(R (R Z6780 u4 4) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3884⟩,⟨⟨(R u1 Z817 1),(R (R Z5024 u14 14) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R (R Z6874 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4334 u107 107)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5147 u84 84) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2252,(R Z5753 u107 107),Z2252,Z2252⟩,⟨Z3337,(R (R Z7595 u28 28) u52 52),Z3337,Z3337⟩,(R Z4615 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1139 7),(R Z5154 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 Z2280 112),(R Z5762 u114 114),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3382,Z7698,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4827 u32 32) u76 76) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1391,(R (R Z5268 u22 22) u107 107),Z1391,Z1391⟩,⟨(R u121 Z2551 121),(R (R (R Z6022 u4 4) u52 52) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3716⟩,⟨⟨Z547,(R (R Z4922 u14 14) u22 22),Z547,Z547⟩,⟨(R u65 Z1704 65),Z5501,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2827,(R (R Z6788 u4 4) u68 68),Z2827,Z2827⟩,(R (R Z3975 u14 14) u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5030 u14 14) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2013 71),(R (R Z5660 u100 100) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),(R (R (R Z6879 u4 4) u52 52) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4723,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1177,(R (R Z5180 u84 84) u114 114),Z1177,Z1177⟩,⟨(R Z2344 u125 125),(R Z5793 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3469,(R (R Z7768 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4847 u76 76) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5289 u22 22),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2642,(R Z6710 u52 52),Z2642,Z2642⟩,Z3778⟩,⟨⟨Z679,(R Z4956 u14 14),Z679,Z679⟩,⟨Z1773,(R (R Z5597 u32 32) u100 100),Z1773,Z1773⟩,⟨Z2863,(R (R (R Z6816 u4 4) u52 52) u68 68),Z2863,Z2863⟩,(R Z4063 u14 14)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2089 57),(R (R Z5678 u100 100) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z7051 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4445 u32 32) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4749 u14 14) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1233 u84 84),(R Z5219 u22 22),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u112 Z2430 112),(R Z5825 u114 114),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3564⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1588,(R Z5435 u32 32),Z1588,Z1588⟩,⟨Z2697,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2697,Z2697⟩,Z3825⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4991 u14 14) u100 100) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1873,(R Z5616 u32 32),Z1873,Z1873⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z6842 u4 4) u28 28) u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4159 u84 84)⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5099 u84 84),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5704 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z7156 u52 52),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4773 u22 22) u76 76) u102 102),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1358,(R (R (R Z5249 u22 22) u100 100) u107 107),Z1358,Z1358⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z5862 u114 114),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3651⟩,⟨⟨(R Z488 u76 76),(R Z4901 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5460 u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2749,(R (R Z6757 u4 4) u68 68),Z2749,Z2749⟩,Z3861⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5010 u14 14) u102 102),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1947 u54 54),(R (R Z5641 u32 32) u114 114),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2939 57),(R (R (R Z6861 u4 4) u52 52) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4239 u22 22)⟩,⟨⟨Z1106,(R (R (R Z5132 u84 84) u100 100) u114 114),Z1106,Z1106⟩,⟨Z2204,(R Z5730 u102 102),Z2204,Z2204⟩,⟨(R (R Z3258 u125 125) u128 128),Z7515,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4686 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z5767,Z2310,Z2310⟩,⟨Z3388,(R Z7743 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4832 u32 32) u76 76) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5273 u22 22),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6130 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3722⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4927 u14 14) u22 22),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1724,Z5506,Z1724,Z1724⟩,⟨Z2848,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2848,Z2848⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u65 Z851 65),(R (R Z5043 u14 14) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2021 71),(R Z5664 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z6893,Z3018,Z3018⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5187 u84 84),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u126 Z2380 126),(R (R Z5803 u107 107) u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,Z7802,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4851 u76 76) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1572,(R (R Z5299 u22 22) u114 114),Z1572,Z1572⟩,⟨Z2647,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2647,Z2647⟩,Z3784⟩,⟨⟨Z687,(R Z4964 u14 14),Z687,Z687⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5602 u32 32) u102 102) u114 114),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2868,(R (R Z6825 u4 4) u68 68),Z2868,Z2868⟩,(R (R Z4079 u14 14) u102 102)⟩,⟨⟨Z940,(R (R (R Z5064 u22 22) u84 84) u107 107),Z940,Z940⟩,⟨(R u121 Z2117 121),(R Z5685 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z7130 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4455 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5236 u22 22) u32 32) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2443,Z5833,Z2443,Z2443⟩,Z3570⟩,⟨⟨(R u65 Z430 65),(R (R Z4875 u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1592 93),(R Z5442 u32 32),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R Z6742 u4 4) u68 68),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3829⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4996 u14 14) u100 100) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1914,(R (R Z5621 u32 32) u107 107),Z1914,Z1914⟩,⟨Z2910,(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),Z2910,Z2910⟩,(R Z4195 u22 22)⟩,⟨⟨(R Z1049 u29 29),(R (R (R Z5118 u32 32) u84 84) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2175,(R Z5709 u102 102),Z2175,Z2175⟩,⟨(R u126 Z3207 126),(R Z7205 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4499 u100 100)⟩⟩,⟨⟨⟨Z290,(R (R (R Z4778 u22 22) u76 76) u114 114),Z290,Z290⟩,⟨(R Z1365 u28 28),(R (R Z5254 u22 22) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u112 Z2506 112) u128 128),Z5869,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3671⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4908 u14 14) u32 32) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2761,Z2761⟩,Z3866⟩,⟨⟨Z798,(R (R Z5015 u14 14) u114 114),Z798,Z798⟩,⟨Z1977,(R Z5645 u32 32),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R (R Z6865 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4248 u22 22)⟩,⟨⟨Z1114,(R (R Z5137 u84 84) u100 100),Z1114,Z1114⟩,⟨Z2212,(R (R Z5742 u102 102) u114 114),Z2212,Z2212⟩,⟨(R Z3263 u125 125),(R (R Z7529 u28 28) u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4695,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5778 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,(R Z7747 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4836 u32 32) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5277 u22 22) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2626,(R Z6162 u52 52),Z2626,Z2626⟩,Z3738⟩,⟨⟨(R u93 Z628 93),(R (R Z4932 u14 14) u22 22),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5588 u32 32) u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2853,(R (R Z6802 u4 4) u68 68),Z2853,Z2853⟩,(R (R Z4027 u76 76) u114 114)⟩,⟨⟨Z859,(R Z5049 u14 14),Z859,Z859⟩,⟨Z2036,(R Z5669 u100 100),Z2036,Z2036⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4423 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4740 u14 14) u76 76) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,(R (R Z5209 u22 22) u32 32),Z1222,Z1222⟩,⟨(R u126 Z2393 126),(R Z5808 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3509,(R Z7821 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4858 u76 76) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1579 u29 29),(R Z5305 u22 22),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2657,(R (R Z6727 u4 4) u68 68),Z2657,Z2657⟩,Z3801⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4982 u14 14) u32 32) u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1820,(R (R Z5607 u32 32) u102 102),Z1820,Z1820⟩,⟨Z2874,(R (R Z6832 u4 4) u68 68),Z2874,Z2874⟩,(R (R Z4097 u14 14) u114 114)⟩,⟨⟨Z961,(R (R Z5069 u22 22) u84 84),Z961,Z961⟩,⟨(R Z2131 u107 107),(R (R Z5695 u100 100) u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7136 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4467 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4762 u76 76) u84 84) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5241 u22 22) u32 32) u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u112 Z2484 112),(R Z5853 u114 114),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3579⟩,⟨⟨(R u26 Z450 26),(R Z4882 u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1598,(R Z5446 u100 100),Z1598,Z1598⟩,⟨Z2735,(R (R (R Z6746 u4 4) u52 52) u68 68),Z2735,Z2735⟩,Z3837⟩,⟨⟨(R u71 Z746 71),(R (R Z5000 u14 14) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1922 u102 102),(R (R Z5626 u32 32) u114 114),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2917,(R (R Z6852 u4 4) u68 68),Z2917,Z2917⟩,(R (R Z4208 u22 22) u100 100)⟩,⟨⟨Z1056,(R (R Z5123 u32 32) u84 84),Z1056,Z1056⟩,⟨Z2185,(R Z5716 u102 102),Z2185,Z2185⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7255 u28 28) u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z4782 u22 22) u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1372,(R (R Z5258 u22 22) u102 102),Z1372,Z1372⟩,⟨(R u57 Z2515 57),(R (R Z5962 u4 4) u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3677⟩,⟨⟨Z514,(R (R (R Z4912 u14 14) u84 84) u107 107),Z514,Z514⟩,⟨(R u65 Z1689 65),(R Z5479 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2770 u125 125),(R (R Z6775 u4 4) u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3881⟩,⟨⟨(R Z805 u76 76),(R Z5019 u14 14),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1990 7),(R Z5650 u32 32),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R (R Z6869 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4322 u100 100)⟩,⟨⟨(R Z1123 u94 94),(R (R Z5144 u84 84) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2246,(R Z5749 u102 102),Z2246,Z2246⟩,⟨Z3328,(R Z7544 u52 52),Z3328,Z3328⟩,(R Z4607 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R Z5169 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2334,Z5788,Z2334,Z2334⟩,⟨Z3433,(R Z7754 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1487 93),(R (R Z5283 u22 22) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2634 u52 52),Z6270,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3757⟩,⟨⟨(R u93 Z635 93),(R (R Z4936 u14 14) u22 22),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z5593 u32 32) u100 100),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2857,(R (R Z6810 u4 4) u68 68),Z2857,Z2857⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5054 u14 14),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u112 Z2076 112),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3032 57),(R Z6995 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4431 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4745 u14 14) u76 76) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1229 u84 84),(R (R Z5213 u22 22) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2417,(R Z5814 u107 107),Z2417,Z2417⟩,Z3524⟩,⟨⟨(R u1 Z402 1),(R Z4864 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1583 93),(R Z5312 u22 22),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2662,(R (R Z6733 u4 4) u68 68),Z2662,Z2662⟩,Z3808⟩,⟨⟨(R u7 Z713 7),(R (R Z4987 u14 14) u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1841 u4 4) u52 52),(R Z5612 u32 32),(R (R Z1841 u4 4) u52 52),(R (R Z1841 u4 4) u52 52)⟩,⟨Z2878,(R (R Z6838 u4 4) u68 68),Z2878,Z2878⟩,(R Z4115 u14 14)⟩,⟨⟨(R Z968 u84 84),(R (R Z5089 u32 32) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5700 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3107,Z7149,Z3107,Z3107⟩,(R (R Z4477 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4767 u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5245 u22 22) u32 32),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u112 Z2491 112),(R Z5858 u114 114),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3613⟩,⟨⟨(R Z462 u14 14),(R (R Z4893 u76 76) u114 114),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1640,(R Z5451 u100 100),Z1640,Z1640⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6751 u4 4) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3854⟩,⟨⟨Z754,(R (R (R Z5006 u14 14) u102 102) u114 114),Z754,Z754⟩,⟨Z1931,(R Z5630 u32 32),Z1931,Z1931⟩,⟨(R Z2926 u128 128),(R (R Z6857 u4 4) u68 68),(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4220 u22 22) u107 107)⟩,⟨⟨(R u93 Z1067 93),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2194,(R (R Z5721 u102 102) u107 107),Z2194,Z2194⟩,⟨Z3254,(R Z7358 u28 28),Z3254,Z3254⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4805 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1378,(R (R Z5263 u22 22) u102 102),Z1378,Z1378⟩,⟨(R u121 Z2544 121),(R (R Z6002 u4 4) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3710⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4917 u14 14) u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),(R Z5496 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2813 126),(R (R Z6782 u4 4) u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3885⟩,⟨⟨(R u1 Z823 1),(R (R Z5025 u14 14) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),(R (R Z5655 u100 100) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R (R Z6875 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4338⟩,⟨⟨(R Z1128 u94 94),(R (R Z5148 u84 84) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2256,(R Z5756 u107 107),Z2256,Z2256⟩,⟨Z3339,Z7605,Z3339,Z3339⟩,(R Z4618 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28205 ok28205)
