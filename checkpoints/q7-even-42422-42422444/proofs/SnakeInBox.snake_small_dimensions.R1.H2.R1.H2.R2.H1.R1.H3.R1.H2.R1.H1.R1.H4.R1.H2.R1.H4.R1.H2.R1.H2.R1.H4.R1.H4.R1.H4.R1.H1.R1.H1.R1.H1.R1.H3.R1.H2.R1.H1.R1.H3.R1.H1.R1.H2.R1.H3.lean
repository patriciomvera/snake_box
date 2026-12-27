import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s34306 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543592971) (lf 8191210137324945391642) (lf 90117)) (node (lf 125355869642914) (lf 14362001448) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 1035945569153761366) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1103512763877933126) (lf 2007267) (lf 2007267))) (node (node (lf 352267) (lf 1117009265149542484) (lf 8191291208715307974694) (lf 352267)) (node (lf 12819226795) (lf 1117015864433901664) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 1130514566271811592) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 7453223270889304653832) (lf 3227913) (lf 3227913))) (node (node (lf 936836693155217544) (lf 11544002666) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 864796144299327662) (lf 131954281758832) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1008927826794610844) (lf 138001863180310) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227973) (lf 828750301761896460) (lf 3227973) (lf 3227973))) (node (node (lf 121506840682645) (lf 1278058) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564253893) (lf 16107700336) (lf 14564253893) (lf 14564253893)) (node (lf 9003074083391570215076) (lf 1103489671985922086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3441009) (lf 7453367392674450538516) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597573) (lf 1035927978913873974) (lf 891813892027105312) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 16643981352) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192783) (lf 16643981402) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007253) (lf 1103512765085892696) (lf 2007253) (lf 2007253))) (node (node (lf 112711552835717) (lf 9060565082) (lf 999917876880851032) (lf 112711552835717)) (node (lf 12282388627) (lf 102266796064822) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1103473177566429196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 891813890416492552) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 12886425756) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 1035953271103864932) (lf 13624713411) (lf 13624713411)) (node (lf 122609909481630) (lf 1130507970409906202) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178833) (lf 909828289194442764) (lf 3178833) (lf 3178833))) (node (node (lf 4228112407) (lf 105565330522152) (lf 4228112407) (lf 4228112407)) (node (lf 1777801) (lf 13690945612) (lf 1777801) (lf 1777801)) (node (lf 1974503) (lf 1130511270018580522) (lf 1974503) (lf 1974503)) (node (lf 3219847) (lf 738678302235164694) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 116561118134283) (lf 7969741127546529169444) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 123157785968736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353741) (lf 131956697071716) (lf 132506252353741) (lf 132506252353741)) (node (lf 206716307161176) (lf 7453151213295266594824) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 125351439925259) (lf 8191327260602071187536) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 8412670160794827784246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 134700106694676) (lf 5973401685) (lf 5973401685)) (node (lf 3260711) (lf 7969903241739952013320) (lf 3260711) (lf 3260711))) (node (node (lf 5972877333) (lf 131954281513072) (lf 5972877333) (lf 5972877333)) (node (lf 11953868503918561476612) (lf 1026937276158738516) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709890896033) (lf 1103490771094913056) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391835) (lf 999880487445118996) (lf 3391835) (lf 3391835))) (node (node (lf 123705863938193) (lf 116561118134312) (lf 123705863938193) (lf 123705863938193)) (node (lf 113263322349706) (lf 8486466160781729382484) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906480301) (lf 138002266783818) (lf 15906480301) (lf 15906480301)) (node (lf 11543052299) (lf 891803990382395414) (lf 11543052299) (lf 11543052299)))) (node (node (node (lf 1105927) (lf 112157300195339) (lf 8191291207615796346916) (lf 1105927)) (node (lf 129753983303844) (lf 1026932876770050124) (lf 129753983303844) (lf 129753983303844)) (node (lf 6107586579) (lf 1130491476527284232) (lf 6107586579) (lf 6107586579)) (node (lf 3187075) (lf 5903651732698609958920) (lf 3187075) (lf 3187075))) (node (node (lf 1187857) (lf 12483526696) (lf 1187857) (lf 1187857)) (node (lf 1126002723126591642) (lf 123157516910646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904298930389) (lf 1130525562193559572) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375413) (lf 7305577262904345001996) (lf 3375413) (lf 3375413))) (node (node (lf 10404368998033136959498) (lf 1026938373254447190) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125907840311429) (lf 136352327729242) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181459491) (lf 1130511269615927332) (lf 7181459491) (lf 7181459491)) (node (lf 3506533) (lf 7231871355800711905300) (lf 3506533) (lf 3506533))) (node (node (lf 15235063971) (lf 1117004865827602472) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 1035944469642133588) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407076245678) (lf 1103490773510832196) (lf 131407076245678) (lf 131407076245678)) (node (lf 126452897726504) (lf 999906875724562454) (lf 126452897726504) (lf 126452897726504))))) (node (node (node (node (lf 548871) (lf 1409035) (lf 7305649331493499338784) (lf 548871)) (node (lf 125355869642884) (lf 1035951066443415592) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448523) (lf 14362165334) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 1103500669518282826) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 117656804606038) (lf 8191264189316566958122) (lf 1400971)) (node (lf 16040583343) (lf 1080989266438127716) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 1130522262853320712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 8781388844198808289288) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 102266796474422) (lf 1812127763) (lf 1812127763)) (node (lf 860289795624386718) (lf 1026932877709574220) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690001999) (lf 134704133701654) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227975) (lf 7674566187574735667212) (lf 3227975) (lf 3227975))) (node (node (lf 990879889489084564) (lf 12483657768) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14027382921) (lf 8412670172889455689804) (lf 14027382921) (lf 14027382921)) (node (lf 13208400242012121219142) (lf 1130514568285077542) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391859) (lf 7674755343157132083220) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 12214255627) (lf 7969876233336327274528) (lf 1597575)) (node (lf 819750800901554310) (lf 954863188104085558) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396716465226540220432) (lf 1035951066711900256) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 828739306377019400) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 737287) (lf 8191327250706466537534) (lf 7527046280383705464964)) (node (lf 169328146415636) (lf 1008911881861857334) (lf 169328146415636) (lf 169328146415636)) (node (lf 135804250415303) (lf 138001058463756) (lf 135804250415303) (lf 135804250415303)) (node (lf 3408153) (lf 999900281473581064) (lf 3408153) (lf 3408153))) (node (node (lf 116558702747794) (lf 125356809093220) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161600707) (lf 126456320311398) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 1130517866014703642) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375445) (lf 7969903243938975268876) (lf 3375445) (lf 3375445))) (node (node (lf 12819112095) (lf 1035927976698888232) (lf 12819112095) (lf 12819112095)) (node (lf 58829174317131) (lf 123158993305676) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040049) (lf 1130514568553513002) (lf 2040049) (lf 2040049)) (node (lf 100064618266635) (lf 936836688792256534) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 4630683653) (lf 125357211287563) (lf 882806693040783396) (lf 4630683653)) (node (lf 102815948431523) (lf 131953878990960) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206673) (lf 16107044970) (lf 15101206673) (lf 15101206673)) (node (lf 16712130777) (lf 8781316786604770230280) (lf 16712130777) (lf 16712130777))) (node (node (lf 1433745) (lf 15301640203) (lf 1433745) (lf 1433745)) (node (lf 1107989974220161190) (lf 116560447045686) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 1130493676355878932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457321) (lf 8191327221019652587528) (lf 3457321) (lf 3457321))) (node (node (lf 2214764553) (lf 1035940074951065676) (lf 2214764553) (lf 2214764553)) (node (lf 15369543875) (lf 1117009268706312276) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976714698912) (lf 1130522264463933472) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244383) (lf 828750302298767380) (lf 3244383) (lf 3244383))) (node (node (lf 1008894837821505680) (lf 125357211287592) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 42336231399437) (lf 1035944469373599828) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929871) (lf 138003608961118) (lf 62129856929871) (lf 62129856929871)) (node (lf 12483387432) (lf 972870983906312214) (lf 12483387432) (lf 12483387432)))) (node (node (node (lf 581639) (lf 963886877550231636) (lf 882806693175001126) (lf 581639)) (node (lf 1433647) (lf 1080980470345105492) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1130494775062216712) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 6051252706886319079432) (lf 3252619) (lf 3252619))) (node (node (lf 2214731785) (lf 123155772080168) (lf 2214731785) (lf 2214731785)) (node (lf 174826577117230) (lf 9150620988537844842550) (lf 174826577117230) (lf 174826577117230)) (node (lf 52232909840411) (lf 134700912082966) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522869) (lf 8191020978444014092300) (lf 3522869) (lf 3522869))) (node (node (lf 6862900449933387776138) (lf 10469851226) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 56630687883331) (lf 123158188081248) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007363) (lf 1103496268921569316) (lf 15504007363) (lf 15504007363)) (node (lf 3457383) (lf 7969741118750436147220) (lf 3457383) (lf 3457383))) (node (node (lf 12013887651) (lf 1008922871206674472) (lf 12013887651) (lf 12013887651)) (node (lf 8117504253868195217548) (lf 14227947604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194349) (lf 1130517868833275972) (lf 16175194349) (lf 16175194349)) (node (lf 1105960) (lf 972891874627551254) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 286739) (lf 918834388602028086) (lf 828753601639006240) (lf 286739)) (node (lf 30239724216359) (lf 1035953265466703912) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893198023) (lf 1035951066443415642) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 1130534361910591562) (lf 2056403) (lf 2056403))) (node (node (lf 9887797105876965343236) (lf 1026938371845161046) (lf 936857586492899398) (lf 9887797105876965343236)) (node (lf 167128854757392) (lf 131952938975338) (lf 167128854757392) (lf 167128854757392)) (node (lf 9003002018649834291348) (lf 1130534357481406472) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326221) (lf 7969741112153366380552) (lf 3326221) (lf 3326221))) (node (node (lf 14161240211) (lf 963870386285101110) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272032) (lf 1008923976758198358) (lf 106115624272032) (lf 106115624272032)) (node (lf 12913148743045081579550) (lf 134705073340438) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162443) (lf 828752500785184780) (lf 3162443) (lf 3162443))) (node (node (lf 1302559) (lf 11543461928) (lf 1302559) (lf 1302559)) (node (lf 1712325) (lf 116561923440716) (lf 1712325) (lf 1712325)) (node (lf 15504007335) (lf 1130522264866586662) (lf 15504007335) (lf 15504007335)) (node (lf 3375481) (lf 8781587009179482718228) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 12482985995) (lf 8191264183819008819232) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1026920782142144566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573325) (lf 15033253984) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 7969624018563054534664) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 1026943869403299936) (lf 7674755370644922777670) (lf 253969)) (node (lf 11437512784544503578646) (lf 1080969475899916342) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999917878962176198) (lf 1130512367516958732) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3244315) (lf 7674728314962298044424) (lf 3244315) (lf 3244315))) (node (node (lf 3691175955) (lf 136351925371000) (lf 3691175955) (lf 3691175955)) (node (lf 8338874188302428700867) (lf 1523818) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 1103472079396962336) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490133) (lf 738671705165316116) (lf 3490133) (lf 3490133))) (node (node (lf 14966841503) (lf 116560715481128) (lf 14966841503) (lf 14966841503)) (node (lf 58829979639883) (lf 8855473095452583051340) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 1103503965905731626) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 12483526791) (lf 747687700647411734) (lf 12483526791) (lf 12483526791)))) (node (node (node (lf 11074084997) (lf 1572999) (lf 999900283352629284) (lf 11074084997)) (node (lf 837765199746654346) (lf 117660630483030) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1728595) (lf 1130480481410842632) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 747672307484508168) (lf 2056379) (lf 2056379))) (node (node (lf 1695883) (lf 131948912394251) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 117659958689846) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987498068) (lf 138001058529300) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3244331) (lf 5682263784414951669772) (lf 3244331) (lf 3244331))) (node (node (lf 1261025489326342152) (lf 1026937273742819412) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 14295867589) (lf 1035945574925123670) (lf 14295867589) (lf 14295867589)) (node (lf 6913040483) (lf 1130494776941264932) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 7231862348601457147924) (lf 3408225) (lf 3408225))) (node (node (lf 1008911880453062800) (lf 1572904) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1495237412451287052) (lf 8486511196778003169364) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110620845065368920025317422) (lf 1130512370872401982) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 112155286634503) (lf 122058139484182) (lf 112155286634503) (lf 112155286634503)))) (node (node (node (lf 1122313) (lf 1008922874092453972) (lf 972878685722574886) (lf 1122313)) (node (lf 909359) (lf 1008923975818674262) (lf 909359) (lf 909359)) (node (lf 46734814781461) (lf 138001058430984) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 7453205256490795139080) (lf 3326211) (lf 3326211))) (node (node (lf 5436088337) (lf 1277992) (lf 5436088337) (lf 5436088337)) (node (lf 106115691405495) (lf 136351656640566) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224209946) (lf 134701314785302) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522871) (lf 101164465176588) (lf 3522871) (lf 3522871))) (node (node (lf 837756402512576650) (lf 1035951070067343456) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12027736550504384708614) (lf 125357211336804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 195719848542276) (lf 1130525563267301412) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457387) (lf 7969759133148945661972) (lf 3457387) (lf 3457387))) (node (node (lf 2751766563) (lf 1117009263874179112) (lf 2751766563) (lf 2751766563)) (node (lf 8707854109071898083468) (lf 1117010363385856086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 1103512763743715396) (lf 974931) (lf 974931)) (node (lf 12483657867) (lf 1071975465952673814) (lf 12483657867) (lf 12483657867))))) (node (node (node (node (lf 1106053) (lf 100064618561590) (lf 7969741125347505913888) (lf 1106053)) (node (lf 56628540203047) (lf 15435874344) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 15301640282) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 1130525566220091472) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 1117010364392734806) (lf 936859785516154954) (lf 112710479126669)) (node (lf 1466419) (lf 16644407416) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 137998104707084) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 7674611221371986198536) (lf 3260687) (lf 3260687))) (node (node (lf 5704425491) (lf 1035927980323160118) (lf 5704425491) (lf 5704425491)) (node (lf 4765294659) (lf 12483117146) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 1130493676758532122) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391821) (lf 828753600296828940) (lf 3391821) (lf 3391821))) (node (node (lf 6375612447) (lf 131952938975272) (lf 6375612447) (lf 6375612447)) (node (lf 1613961) (lf 117661435084876) (lf 1613961) (lf 1613961)) (node (lf 131407143297191) (lf 1130534359494672422) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473785) (lf 747682203089190934) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1089541) (lf 12483387498) (lf 8191327234213792120864) (lf 1089541)) (node (lf 2751766537) (lf 12886425772) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353743) (lf 8855473108646722584676) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781943) (lf 6051198663690790535176) (lf 16577781943) (lf 16577781943))) (node (node (lf 253959) (lf 1117015862219309152) (lf 8191327255104513048646) (lf 253959)) (node (lf 105015777091751) (lf 8486421108292781178934) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951430) (lf 1130517865075179532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3309861) (lf 7969885227341442498568) (lf 3309861) (lf 3309861))) (node (node (lf 5838921751) (lf 123158188490848) (lf 5838921751) (lf 5838921751)) (node (lf 55531042021443) (lf 1035940077366984780) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179345) (lf 134702523744288) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424599) (lf 855765297221779476) (lf 3424599) (lf 3424599))) (node (node (lf 106113677910173) (lf 12483117096) (lf 106113677910173) (lf 106113677910173)) (node (lf 927853687049044106) (lf 131955086458956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177933) (lf 138001461477438) (lf 16175177933) (lf 16175177933)) (node (lf 10469720075) (lf 972867685371379734) (lf 10469720075) (lf 10469720075)))) (node (node (node (lf 13221601413) (lf 954875276826345483) (lf 8191237164420267802660) (lf 13221601413)) (node (lf 130303739125925) (lf 12886311018) (lf 130303739125925) (lf 130303739125925)) (node (lf 5704933395) (lf 137997836271624) (lf 5704933395) (lf 5704933395)) (node (lf 2007261) (lf 936823494652641288) (lf 2007261) (lf 2007261))) (node (node (lf 1433759) (lf 16107044875) (lf 1433759) (lf 1433759)) (node (lf 105015911211163) (lf 8486511180285328752694) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272279) (lf 1130514567077117972) (lf 15101272279) (lf 15101272279)) (node (lf 3211569) (lf 6272559594774731063308) (lf 3211569) (lf 3211569))) (node (node (lf 1269787) (lf 1117009266290393172) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 123158187999322) (lf 14295801989) (lf 14295801989)) (node (lf 7181492323) (lf 138001058660388) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 7969732111551181389844) (lf 3375461) (lf 3375461))) (node (node (lf 2886000675) (lf 1008918473160097832) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 123159530176596) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436235982) (lf 1103500668712976446) (lf 131957436235982) (lf 131957436235982)) (node (lf 117656804573224) (lf 999903577189629974) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 79174032212100) (lf 116557293109332) (lf 8191237165519779430438) (lf 79174032212100)) (node (lf 4228243495) (lf 11543593050) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 1130511267736879112) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 6125057697579801018376) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 116559776546900) (lf 14026940557) (lf 14026940557)) (node (lf 106115691372703) (lf 123158188736608) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 16845832214) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 972854491231731724) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 126454307045478) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430101703) (lf 15436611686) (lf 14430101703) (lf 14430101703)) (node (lf 15369789605) (lf 1130496976098770982) (lf 15369789605) (lf 15369789605)) (node (lf 3285391) (lf 972878684514615316) (lf 3285391) (lf 3285391))) (node (node (lf 10773348921001831055364) (lf 1026938369496236072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6376005711) (lf 123159664394326) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 1130517868967493702) (lf 679987) (lf 679987)) (node (lf 116559776374868) (lf 7969732114849716273178) (lf 116559776374868) (lf 116559776374868)))))) (node (node (node (node (node (lf 155653) (lf 11543863402) (lf 6125057710773940551712) (lf 155653)) (node (lf 1026915284114751620) (lf 123151745499176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 9150621006130030886998) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1130534361642156102) (lf 2007251) (lf 2007251))) (node (node (lf 614411) (lf 14227767303) (lf 8191327237512327004198) (lf 614411)) (node (lf 16040452267) (lf 15033794656) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237781) (lf 1103496267042521096) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293449) (lf 7674584199774221926408) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 131952939335792) (lf 1204243) (lf 1204243)) (node (lf 864796144299327646) (lf 136352328269944) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826911) (lf 134703462531094) (lf 1826911) (lf 1826911)) (node (lf 3342661) (lf 7231844329804901122060) (lf 3342661) (lf 3342661))) (node (node (lf 121506840682637) (lf 16107405424) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630405) (lf 16644571256) (lf 1630405) (lf 1630405)) (node (lf 1892455) (lf 1103490771497566246) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 7674728321559367811092) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138823) (lf 1080963975187660854) (lf 936849888300892192) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 102266796605494) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192781) (lf 8486529217773582450784) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 1130534362850115672) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 7114276875) (lf 1071975470918910040) (lf 112711552966797)) (node (lf 12550824099) (lf 1080966177365033014) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 1130494775330652172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 909828288926007304) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670533) (lf 116560716070996) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 125356808683620) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1130511268944838682) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 936849886958714892) (lf 3211601) (lf 3211601))) (node (node (lf 6375596055) (lf 918834384642424872) (lf 6375596055) (lf 6375596055)) (node (lf 972891882010476680) (lf 8412724216084984234060) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2040039) (lf 1103490771766001706) (lf 2040039) (lf 2040039)) (node (lf 3416479) (lf 747685501624123414) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 117660630179926) (lf 7010528450110397169700) (lf 1409392645)) (node (lf 1342130966160039946) (lf 125356809224292) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 123709085556881) (lf 136354743648356) (lf 123709085556881) (lf 123709085556881)) (node (lf 25233924214) (lf 7674512142180183867400) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187979) (lf 1080989263955099748) (lf 8781623070961850581072) (lf 1187979)) (node (lf 1107989974287311026) (lf 8486457137089800208438) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 66526963769431) (lf 137998641578004) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 7969930263337716285448) (lf 3309863) (lf 3309863))) (node (node (lf 2214780937) (lf 136352328024184) (lf 2214780937) (lf 2214780937)) (node (lf 11953940561512599404548) (lf 1035944475413495892) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709622460577) (lf 1130512368859136032) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440987) (lf 1071938082556788756) (lf 3440987) (lf 3440987))) (node (node (lf 123708011454621) (lf 117660629778472) (lf 123708011454621) (lf 123708011454621)) (node (lf 1679437) (lf 8855401042256591503444) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 134704134553680) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 100064618266664) (lf 936839987327189014) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 73735) (lf 1080976068271767563) (lf 8191327236412815376420) (lf 73735)) (node (lf 129753983303820) (lf 1117004869317623884) (lf 129753983303820) (lf 129753983303820)) (node (lf 14430150867) (lf 1103472077786349576) (lf 14430150867) (lf 14430150867)) (node (lf 3195139) (lf 6051225685288554807304) (lf 3195139) (lf 3195139))) (node (node (lf 1140957193) (lf 12886179880) (lf 1140957193) (lf 1140957193)) (node (lf 9224227823600260169882) (lf 8855464076158700388406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885013) (lf 1103512760522489876) (lf 16711885013) (lf 16711885013)) (node (lf 3391797) (lf 7453151215494289850380) (lf 3391797) (lf 3391797))) (node (node (lf 102815008792731) (lf 1035945572509204566) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377182341) (lf 1572954) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 1103490771363348516) (lf 15504023779) (lf 15504023779)) (node (lf 3539301) (lf 7305658332095684329492) (lf 3539301) (lf 3539301))) (node (node (lf 11476983971) (lf 13690830888) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 8855473099850629562452) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 1130512371275055172) (lf 1974385) (lf 1974385)) (node (lf 126450682626059) (lf 936857579513495574) (lf 126450682626059) (lf 126450682626059))))) (node (node (node (node (lf 155659) (lf 102266796335158) (lf 7674584212968361459744) (lf 155659)) (node (lf 1368103) (lf 123152416636968) (lf 1368103) (lf 1368103)) (node (lf 14027448519) (lf 9150666042126304673878) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 1130522267282505802) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 117653784674315) (lf 8191291210914331230250) (lf 1663115)) (node (lf 1071961176664260774) (lf 1117018063457157220) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406036) (lf 1103503963624030216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 105565331357750) (lf 10403094675) (lf 10403094675)) (node (lf 106115691389089) (lf 13691732044) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690001951) (lf 138002668584982) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260743) (lf 7969714092754625363980) (lf 3260743) (lf 3260743))) (node (node (lf 990879889489084556) (lf 12886310952) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1777863) (lf 8486457149184428113996) (lf 1777863) (lf 1777863)) (node (lf 13208400242012121219110) (lf 1103496269055787046) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424627) (lf 7969903248337021779988) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204363) (lf 112162669420620) (lf 7674737335355692335136) (lf 1204363)) (node (lf 1035923583015338118) (lf 963870387358842934) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553901350691461298487312) (lf 8855473106447699329120) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798679) (lf 7231754255613330292744) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980976582794) (lf 1106010) (lf 8191246189211708604484) (lf 7527046286980976582794)) (node (lf 1499191) (lf 1026926280371372086) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 1103486371706159116) (lf 122609976631495) (lf 122609976631495)) (node (lf 3490073) (lf 1071957875511640072) (lf 3490073) (lf 3490073))) (node (node (lf 116558232961156) (lf 126456320720998) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235342531) (lf 1080990366889279590) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 1130522264061280282) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391829) (lf 8191264172823892541452) (lf 3391829) (lf 3391829))) (node (node (lf 14966595743) (lf 12214255656) (lf 14966595743) (lf 14966595743)) (node (lf 50032947060803) (lf 8486529206778466173004) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355549855972) (lf 1130517867088445482) (lf 136355549855972) (lf 136355549855972)) (node (lf 12483387399) (lf 972865486348091414) (lf 12483387399) (lf 12483387399)))) (node (node (node (lf 4630814725) (lf 126456723202150) (lf 909828290805055524) (lf 4630814725)) (node (lf 102816082649251) (lf 136351925502072) (lf 102816082649251) (lf 102816082649251)) (node (lf 16174948497) (lf 16643981418) (lf 16174948497) (lf 16174948497)) (node (lf 16712130745) (lf 693629111150755848) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695889) (lf 1080990363466727526) (lf 1695889) (lf 1695889)) (node (lf 136902151184567) (lf 8486466144289054965814) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288981) (lf 1103473178103300116) (lf 6510288981) (lf 6510288981)) (node (lf 3522857) (lf 8781623031379431981064) (lf 3522857) (lf 3522857))) (node (node (lf 5972959253) (lf 13691486284) (lf 5972959253) (lf 5972959253)) (node (lf 117111747289283) (lf 14228652116) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976446263456) (lf 1130525562998865952) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277151) (lf 7674566191972782178324) (lf 3277151) (lf 3277151))) (node (node (lf 1008911880453079196) (lf 126456722931752) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388872717) (lf 1117009263874228308) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929839) (lf 138004682702958) (lf 62129856929839) (lf 62129856929839)) (node (lf 12885229575) (lf 107764488110102) (lf 12885229575) (lf 12885229575)))) (node (node (node (lf 1122439) (lf 963886874261880843) (lf 891813892429758502) (lf 1122439)) (node (lf 385067) (lf 1117009267364134996) (lf 385067) (lf 385067)) (node (lf 14430134419) (lf 1103475376321282056) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 6125039683181291503624) (lf 3260675) (lf 3260675))) (node (node (lf 139273) (lf 126454307012648) (lf 139273) (lf 139273)) (node (lf 174826577051678) (lf 126456051843126) (lf 174826577051678) (lf 174826577051678)) (node (lf 50033349713947) (lf 137999446966294) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359031) (lf 8781316788803793485836) (lf 3359031) (lf 3359031))) (node (node (lf 711654513434574986) (lf 131951865233498) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630687948871) (lf 1117015865776078944) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007331) (lf 1130517866685792292) (lf 15504007331) (lf 15504007331)) (node (lf 3359083) (lf 8191102047635353419796) (lf 3359083) (lf 3359083))) (node (node (lf 15235113123) (lf 1026937269984591912) (lf 15235113123) (lf 15235113123)) (node (lf 8707800064226900869260) (lf 9150666041026793046100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194321) (lf 1103500669115629636) (lf 16175194321) (lf 16175194321)) (node (lf 327691) (lf 999913472794427414) (lf 327691) (lf 327691))))) (node (node (node (node (lf 548883) (lf 954863185621057590) (lf 7231871362397781671968) (lf 548883)) (node (lf 56628003282983) (lf 1117018059967332392) (lf 56628003282983) (lf 56628003282983)) (node (lf 14966972619) (lf 123152416637018) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 1103500669920936016) (lf 2056371) (lf 2056371))) (node (node (lf 9887797105876965343236) (lf 1035945571099918422) (lf 972886383511928902) (lf 9887797105876965343236)) (node (lf 1369155862459121680) (lf 136350985551978) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 1761367) (lf 1103463281961631756) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 8191102041038283653128) (lf 3162383) (lf 3162383))) (node (node (lf 945853788618653843) (lf 100066027847734) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12953567392) (lf 1026938375267713110) (lf 12953567392) (lf 12953567392)) (node (lf 123710025162959) (lf 138003608223766) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195211) (lf 7453223273088327909388) (lf 3195211) (lf 3195211))) (node (node (lf 2214846491) (lf 123156845821992) (lf 2214846491) (lf 2214846491)) (node (lf 14027366537) (lf 963882476483821644) (lf 14027366537) (lf 14027366537)) (node (lf 16040911047) (lf 1103503965637296166) (lf 16040911047) (lf 16040911047)) (node (lf 3408249) (lf 8191327227616722354196) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 125356808634379) (lf 7969930276531855818784) (lf 1597587)) (node (lf 2751782949) (lf 1035927981396901942) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595533) (lf 131956428636256) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130775) (lf 8190984947447971807240) (lf 16712130775) (lf 16712130775))) (node (node (lf 647185) (lf 1026943867054456843) (lf 8191264204709729747014) (lf 647185)) (node (lf 11437512780695877238806) (lf 12886392886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568621101266) (lf 1103492968776024076) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3277083) (lf 7969876220142187741192) (lf 3277083) (lf 3277083))) (node (node (lf 5838659603) (lf 1523868) (lf 5838659603) (lf 5838659603)) (node (lf 1613893) (lf 16107651184) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 1130493677161185312) (lf 123710025212121) (lf 123710025212121)) (node (lf 3539285) (lf 747678904554274836) (lf 3539285) (lf 3539285))) (node (node (lf 1318945) (lf 117660227125288) (lf 1318945) (lf 1318945)) (node (lf 58829979607107) (lf 126457528238156) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545428901930) (lf 1130525563669954602) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 12483526795) (lf 101166075904022) (lf 12483526795) (lf 12483526795)))) (node (node (node (lf 13221568645) (lf 1572875) (lf 1071957877390688292) (lf 13221568645)) (node (lf 837764100167843978) (lf 12886311002) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839167571) (lf 1103463281693196296) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 101164196741128) (lf 2056429) (lf 2056429))) (node (node (lf 1302663) (lf 868359) (lf 1302663) (lf 1302663)) (node (lf 16644513974) (lf 1008906378532306998) (lf 16644513974) (lf 16644513974)) (node (lf 123709622509781) (lf 1130507970007253012) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309867) (lf 5903624713299868942348) (lf 3309867) (lf 3309867))) (node (node (lf 1261056276323024916) (lf 1035944472997576788) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 15369609413) (lf 117660629942358) (lf 15369609413) (lf 15369609413)) (node (lf 7181475939) (lf 1103475378200330276) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 7305649324896429572116) (lf 3440993) (lf 3440993))) (node (node (lf 1335331) (lf 954875276826345512) (lf 1335331) (lf 1335331)) (node (lf 1495239061920055308) (lf 1008922871877861460) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13503521126143666798638) (lf 1130514569895690302) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 112159246352424) (lf 130854232637462) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 2751537157) (lf 1026937272333533268) (lf 999900283486847014) (lf 2751537157)) (node (lf 3154468903) (lf 1026938374328189014) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 1103486371437723656) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3350935) (lf 7674566185375712411656) (lf 3350935) (lf 3350935))) (node (node (lf 663569) (lf 100067102130230) (lf 663569) (lf 663569)) (node (lf 106115691405487) (lf 112163072458828) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558295504352788506) (lf 137999849668630) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162431) (lf 882782497342144524) (lf 3162431) (lf 3162431))) (node (node (lf 88521223397525) (lf 15033663584) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736550504854511622) (lf 1117018064799334500) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 195719848542244) (lf 1103512761596231716) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506539) (lf 891813891221798932) (lf 3506539) (lf 3506539))) (node (node (lf 6778298403) (lf 14227767336) (lf 6778298403) (lf 6778298403)) (node (lf 1695823) (lf 14362034262) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1130534361507938372) (lf 974899) (lf 974899)) (node (lf 12886310919) (lf 1071978764487606294) (lf 12886310919) (lf 12886310919))))) (node (node (node (node (lf 1138821) (lf 100061598367755) (lf 7674611234566125731872) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 136347495776296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 15435874394) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 1103512764549021776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552868493) (lf 1117010364661170262) (lf 972888582535184458) (lf 112711552868493)) (node (lf 450611) (lf 105565600006198) (lf 450611) (lf 450611)) (node (lf 48934106488855) (lf 1130491476795719692) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 7969759126551875895304) (lf 3293455) (lf 3293455))) (node (node (lf 5704425491) (lf 100066027978806) (lf 5704425491) (lf 5704425491)) (node (lf 5033730115) (lf 1523802) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340830) (lf 1130494776270176282) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440973) (lf 8191102043237306908684) (lf 3440973) (lf 3440973))) (node (node (lf 2080595991) (lf 136350985551912) (lf 2080595991) (lf 2080595991)) (node (lf 1777873) (lf 1035940071327088716) (lf 1777873) (lf 1777873)) (node (lf 9076870067985174806694) (lf 138001058709546) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506553) (lf 855768595756695574) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 1523847) (lf 8781623044573571514400) (lf 872488965)) (node (lf 1333088032240467976) (lf 112162669690956) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15101206733) (lf 126459138850916) (lf 15101206733) (lf 15101206733)) (node (lf 16577650871) (lf 6124985639985762959368) (lf 16577650871) (lf 16577650871))) (node (node (lf 385055) (lf 15033491552) (lf 8781650087062056714310) (lf 385055)) (node (lf 135802505339063) (lf 8855355989767643299894) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1130525561656688652) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 8191246156226359771144) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546408279781031942) (lf 125357211746404) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042086981) (lf 1117004870659801164) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 138001058627616) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490135) (lf 909808493555531796) (lf 3490135) (lf 3490135))) (node (node (lf 123705863954589) (lf 131953878499368) (lf 123705863954589) (lf 123705863954589)) (node (lf 927853687049044106) (lf 136353133035596) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 134703329247300) (lf 16175177901) (lf 16175177901)) (node (lf 125354795368459) (lf 999889283538255894) (lf 125354795368459) (lf 125354795368459)))) (node (node (node (lf 11074183301) (lf 112156226453515) (lf 7969885242734605287460) (lf 11074183301)) (node (lf 130303739125901) (lf 131954281644144) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 1103466580228128776) (lf 6107619411) (lf 6107619411)) (node (lf 1941725) (lf 972852292208476168) (lf 1941725) (lf 1941725))) (node (node (lf 1695903) (lf 16644104312) (lf 1695903) (lf 1695903)) (node (lf 1126004372998078634) (lf 1008906379203444790) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904298930391) (lf 1103496267847827476) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244337) (lf 828743704692031500) (lf 3244337) (lf 3244337))) (node (node (lf 50029859659795) (lf 14228357204) (lf 50029859659795) (lf 50029859659795)) (node (lf 15369543813) (lf 125357211287642) (lf 15369543813) (lf 15369543813)) (node (lf 6913024067) (lf 1103486373316771876) (lf 6913024067) (lf 6913024067)) (node (lf 3391845) (lf 8191093040436098662420) (lf 3391845) (lf 3391845))) (node (node (lf 11208532131) (lf 1026932871938015272) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849541) (lf 8855464092651374805076) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957436235950) (lf 1130522266477199422) (lf 131957436235950) (lf 131957436235950)) (node (lf 123154362794024) (lf 909834881834975254) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1138699) (lf 116555346771979) (lf 7969885243834116915238) (lf 1138699)) (node (lf 7449468967) (lf 136350985551962) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 1103490769484300296) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3383707) (lf 828752500516749320) (lf 3383707) (lf 3383707))) (node (node (lf 10805715081) (lf 11544002650) (lf 10805715081) (lf 10805715081)) (node (lf 105015911309487) (lf 125357211992164) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832804045) (lf 134702925594646) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 999876089398607884) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 1080990364876013670) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503909063) (lf 136352327729258) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 138001058676774) (lf 15906676933) (lf 15906676933)) (node (lf 3309935) (lf 999900282278887444) (lf 3309935) (lf 3309935))) (node (node (lf 125905692565667) (lf 1035945568885194792) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 8486529212276024311894) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 1103500669249847366) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 11543461899) (lf 828753601236353050) (lf 11543461899) (lf 11543461899)))))) (node (node (node (node (node (lf 286725) (lf 131952938975243) (lf 828752502127362080) (lf 286725)) (node (lf 125355399856260) (lf 737320) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 126458199326806) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1103496271471706186) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 14228185172) (lf 8781623047872106397734) (lf 1155211)) (node (lf 12819226791) (lf 1035953270164340836) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 1130517864806744072) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 7969732104954111623176) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 136350985846904) (lf 1543675923) (lf 1543675923)) (node (lf 864796144299262110) (lf 1573050) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034775) (lf 138001997414422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162439) (lf 7305631306099873546252) (lf 3162439) (lf 3162439))) (node (node (lf 121506572181645) (lf 16644276344) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564335815) (lf 7896161338824648720460) (lf 14564335815) (lf 14564335815)) (node (lf 56631493189671) (lf 1130512369261789222) (lf 56631493189671) (lf 56631493189671)) (node (lf 3482023) (lf 7674737328758622568468) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 1116992772206690358) (lf 972878685319921696) (lf 1204359)) (node (lf 100617059360931) (lf 105565331488822) (lf 100617059360931) (lf 100617059360931)) (node (lf 62128917192721) (lf 9150612004428334268512) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147495) (lf 1130534363252768862) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 131948912263179) (lf 7969885257028256448574) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 12483739702) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1130496974353940492) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293463) (lf 936849886690279432) (lf 3293463) (lf 3293463))) (node (node (lf 85771907383428) (lf 117660227698774) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235326147) (lf 1080989267377651812) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 1130512368456482842) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244369) (lf 972878683977744396) (lf 3244369) (lf 3244369))) (node (node (lf 6375858207) (lf 963870381587218472) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 1130512369530224682) (lf 1974501) (lf 1974501)) (node (lf 3383707) (lf 101165807435798) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 12885639179) (lf 7453250307880231714852) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 126456320852070) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132505178579089) (lf 15435907174) (lf 132505178579089) (lf 132505178579089)) (node (lf 206716307161176) (lf 7969660047360073564168) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187975) (lf 1080989262411497483) (lf 8781650092559614853200) (lf 1187975)) (node (lf 1107986675685277862) (lf 954863183674900534) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510288983) (lf 1130491477332590612) (lf 6510288983) (lf 6510288983)) (node (lf 3326247) (lf 8191291192222633558024) (lf 3326247) (lf 3326247))) (node (node (lf 5972959255) (lf 1573020) (lf 5972959255) (lf 5972959255)) (node (lf 13758931139) (lf 116561118314580) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976714764496) (lf 1130514567882424352) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473755) (lf 6051225691885624573972) (lf 3473755) (lf 3473755))) (node (node (lf 123708011454609) (lf 12885639208) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388921925) (lf 9150548947436481200212) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 138002669437008) (lf 1957999) (lf 1957999)) (node (lf 100059182333963) (lf 972868784883023894) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 188423) (lf 1117004866834595916) (lf 8781623046772594769956) (lf 188423)) (node (lf 1062944631225090188) (lf 13691617356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 1130493675550572552) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 7674539163777948139528) (lf 3219847) (lf 3219847))) (node (node (lf 139277) (lf 116558702215208) (lf 139277) (lf 139277)) (node (lf 1564735) (lf 125356540198966) (lf 1564735) (lf 1564735)) (node (lf 16711950553) (lf 1130534358286712852) (lf 16711950553) (lf 16711950553)) (node (lf 3473717) (lf 7674512144379207122956) (lf 3473717) (lf 3473717))) (node (node (lf 102814874558611) (lf 14362574934) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172895966150788) (lf 1026943873228505184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 1103492970386636836) (lf 15369789635) (lf 15369789635)) (node (lf 3359079) (lf 7453232284685629177876) (lf 3359079) (lf 3359079))) (node (node (lf 12013854883) (lf 963886874261880872) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 126458065109076) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211025) (lf 1103492972534120516) (lf 7584211025) (lf 7584211025)) (node (lf 131950455947304) (lf 936859778536783894) (lf 131950455947304) (lf 131950455947304))))) (node (node (node (node (lf 286731) (lf 105565331185718) (lf 7969732118148251156512) (lf 286731)) (node (lf 30239321546787) (lf 1117015860944044072) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966989007) (lf 131955757547606) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 1130525565817438282) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 1008923970718318603) (lf 909834889216999492) (lf 1155085)) (node (lf 7583686697) (lf 15302230116) (lf 7583686697) (lf 7583686697)) (node (lf 9002984002601856041108) (lf 1130525561388253192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260685) (lf 7305658325498614562824) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 918834390011314230) (lf 12013707411) (lf 12013707411)) (node (lf 106115624272032) (lf 1117009268303659092) (lf 106115624272032) (lf 106115624272032)) (node (lf 105784551419033653416149022) (lf 134704670638102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 8191075021639542636556) (lf 3293511) (lf 3293511))) (node (node (lf 990878240020267148) (lf 116559775957032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564253833) (lf 954875278302806092) (lf 14564253833) (lf 14564253833)) (node (lf 13208400238163494748198) (lf 1130517866820010022) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506547) (lf 7969930269934786052116) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335435) (lf 116560715898964) (lf 7674755349754201849888) (lf 1335435)) (node (lf 1035927981061849222) (lf 100067101589558) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396716473473078771728) (lf 126458870415456) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798647) (lf 7453115184498247565320) (lf 7986798647) (lf 7986798647))) (node (node (lf 139275) (lf 737291) (lf 7969930296323065118788) (lf 139275)) (node (lf 34638307581975) (lf 1035933479626129462) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1130507969470382092) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522841) (lf 7969849198544423469064) (lf 3522841) (lf 3522841))) (node (node (lf 954848892909928580) (lf 12483526762) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161633475) (lf 15436562534) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315920) (lf 1130525562596212762) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424597) (lf 8191327223218675843084) (lf 3424597) (lf 3424597))) (node (node (lf 12819095707) (lf 12886425640) (lf 12819095707) (lf 12819095707)) (node (lf 58829040083011) (lf 125358016593996) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076604459) (lf 1103500667370799146) (lf 61030076604459) (lf 61030076604459)) (node (lf 11544002695) (lf 999887084514967574) (lf 11544002695) (lf 11544002695)))) (node (node (node (lf 9463472261) (lf 12885770247) (lf 936849888569327652) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 1523884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353681) (lf 136355548954736) (lf 132506252353681) (lf 132506252353681)) (node (lf 16711884985) (lf 720650709317632008) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302667) (lf 15436144742) (lf 1302667) (lf 1302667)) (node (lf 12886417590) (lf 8855401025763917086774) (lf 12886417590) (lf 12886417590)) (node (lf 8120901717) (lf 1130494775867523092) (lf 8120901717) (lf 8120901717)) (node (lf 3162411) (lf 8781650052977196253192) (lf 3162411) (lf 3162411))) (node (node (lf 5972860937) (lf 963886878959517780) (lf 5972860937) (lf 5972860937)) (node (lf 125907840311491) (lf 1008923977160851542) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013430876934635680) (lf 1130534359092019232) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3318163) (lf 7969714097152671875092) (lf 3318163) (lf 3318163))) (node (node (lf 8265006124671624773776) (lf 12885770280) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1495239061920104516) (lf 14227816532) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076833871) (lf 1103489673596534846) (lf 61030076833871) (lf 61030076833871)) (node (lf 12886007848) (lf 114361557975062) (lf 12886007848) (lf 12886007848)))) (node (node (node (lf 1368199) (lf 963886877818667092) (lf 909828290939273254) (lf 1368199)) (node (lf 385063) (lf 14228488276) (lf 385063) (lf 385063)) (node (lf 963886882651390098) (lf 1130496974085505032) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3285391) (lf 828750301493461000) (lf 3285391) (lf 3285391))) (node (node (lf 5435957257) (lf 10469851176) (lf 5435957257) (lf 5435957257)) (node (lf 1432179319744348190) (lf 12214681654) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1558297154224275530) (lf 134701180551190) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408183) (lf 720652908340887564) (lf 3408183) (lf 3408183))) (node (node (lf 837756402579759242) (lf 1278042) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12027664488512300269574) (lf 15033958496) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1035953273856082082) (lf 1103500666968145956) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391851) (lf 8781397857995132813332) (lf 3391851) (lf 3391851))) (node (node (lf 8338730055520019054755) (lf 1035944469373550632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132620) (lf 131955623329876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507124990160) (lf 1103503967650562116) (lf 132507124990160) (lf 132507124990160)) (node (lf 100067101958198) (lf 1071971067906097174) (lf 100067101958198) (lf 100067101958198))))) (node (node (node (node (lf 548899) (lf 954863182198259723) (lf 7453232291282698944544) (lf 548899)) (node (lf 56628540153895) (lf 15301640232) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 1080987063388209242) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 1130522267685158992) (lf 1859795) (lf 1859795))) (node (node (lf 1207006482650996746) (lf 1035945568885194763) (lf 999907981276201030) (lf 1207006482650996746)) (node (lf 167133283991568) (lf 1409130) (lf 167133283991568) (lf 167133283991568)) (node (lf 48934106587159) (lf 1130484879725854732) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211535) (lf 828755799051681800) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 1008906382558887990) (lf 1220629) (lf 1220629)) (node (lf 12953518240) (lf 1117010367815286870) (lf 12953518240) (lf 12953518240)) (node (lf 123710025162911) (lf 138004682096662) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260747) (lf 7969732107153134878732) (lf 3260747) (lf 3260747))) (node (node (lf 2214846487) (lf 125355869110312) (lf 2214846487) (lf 2214846487)) (node (lf 1777861) (lf 8265105227498765598796) (lf 1777861) (lf 1777861)) (node (lf 16040911015) (lf 1130525563401519142) (lf 16040911015) (lf 16040911015)) (node (lf 3424633) (lf 8781623037976501747732) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 125356808953956) (lf 8191291205416773091360) (lf 1597603)) (node (lf 22542605918217) (lf 1080963977670688822) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206735) (lf 136354475212896) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 666607513118081032) (lf 16712130743) (lf 16712130743))) (node (node (lf 385035) (lf 1035951068658057312) (lf 8781560015069509140550) (lf 385035)) (node (lf 105015777091763) (lf 8265060179407863906358) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108004270019068102) (lf 1130514566540247052) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293467) (lf 8191237149027105013768) (lf 3293467) (lf 3293467))) (node (node (lf 3691241495) (lf 116561118724180) (lf 3691241495) (lf 3691241495)) (node (lf 46734412128323) (lf 16644522104) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025212113) (lf 1130494776672829472) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359063) (lf 765693303332192276) (lf 3359063) (lf 3359063))) (node (node (lf 6509830175) (lf 123157785346088) (lf 6509830175) (lf 6509830175)) (node (lf 99739700883462732043010058) (lf 13691076684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 1103512761998884906) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 116558702633044) (lf 891802890870751254) (lf 116558702633044) (lf 116558702633044)))) (node (node (node (lf 10000375941) (lf 954875276826345479) (lf 7969849213937586257956) (lf 10000375941)) (node (lf 837765199679471754) (lf 123158188621920) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107603027) (lf 1130484879457419272) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 855758700152012808) (lf 2056413) (lf 2056413))) (node (node (lf 1433735) (lf 1106026) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 12214550582) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564384981) (lf 1103490770289606676) (lf 14564384981) (lf 14564384981)) (node (lf 3326251) (lf 6051198665889813790732) (lf 3326251) (lf 3326251))) (node (node (lf 1261056275651919880) (lf 116558702395476) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 13758931077) (lf 1080981571198910550) (lf 13758931077) (lf 13758931077)) (node (lf 6778806339) (lf 1130496975964553252) (lf 6778806339) (lf 6778806339)) (node (lf 3490145) (lf 7453223277486374420500) (lf 3490145) (lf 3490145))) (node (node (lf 2617548835) (lf 963882476215304232) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 8855446078252865290324) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143398363182) (lf 1103496270666399806) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 112155286634507) (lf 891817184522125334) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 2751602697) (lf 1026937269984591883) (lf 1071957877524906022) (lf 2751602697)) (node (lf 4228243499) (lf 1117010366875762774) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 1130507969201946632) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3482023) (lf 7969714090555602108424) (lf 3482023) (lf 3482023))) (node (node (lf 9731940489) (lf 12483657884) (lf 9731940489) (lf 9731940489)) (node (lf 106115691405471) (lf 116561118969940) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 138000118136854) (lf 15101305045) (lf 15101305045)) (node (lf 3211583) (lf 909804095509020684) (lf 3211583) (lf 3211583))) (node (node (lf 88521223397517) (lf 1035953269090599012) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 15302393956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 1130534359360454692) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162479) (lf 909828289731313684) (lf 3162479) (lf 3162479))) (node (node (lf 6778331173) (lf 117653784674344) (lf 6778331173) (lf 6778331173)) (node (lf 5436465227) (lf 8412724221582542372950) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 1130514570432561222) (lf 811091) (lf 811091)) (node (lf 12886310923) (lf 6125039693076896153626) (lf 12886310923) (lf 12886310923))))) (node (node (node (node (lf 1204357) (lf 1008906381149601846) (lf 8191120068630932701216) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 868392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297862) (lf 868442) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040053) (lf 1130534362313244752) (lf 2040053) (lf 2040053))) (node (node (lf 95118293049477) (lf 14362402902) (lf 972891881070067792) (lf 95118293049477)) (node (lf 12550856883) (lf 918836590779400246) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1103472078054785036) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 8191120055436793167880) (lf 3326223) (lf 3326223))) (node (node (lf 172037) (lf 1080963976596946998) (lf 172037) (lf 172037)) (node (lf 5033746499) (lf 1117015865373425760) (lf 5033746499) (lf 5033746499)) (node (lf 123160269275294) (lf 1130496975293464602) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457357) (lf 7453250294686092181516) (lf 3457357) (lf 3457357))) (node (node (lf 4228112411) (lf 1409064) (lf 4228112411) (lf 4228112411)) (node (lf 14564335753) (lf 112157300310092) (lf 14564335753) (lf 14564335753)) (node (lf 16175128805) (lf 1130507971483648042) (lf 16175128805) (lf 16175128805)) (node (lf 3539321) (lf 972862187813158934) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 1523723) (lf 828753601907441700) (lf 1409359877)) (node (lf 1400875) (lf 117660227829846) (lf 1400875) (lf 1400875)) (node (lf 16174948557) (lf 15301689444) (lf 16174948557) (lf 16174948557)) (node (lf 1117028512710705334) (lf 828743704423596040) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 647199) (lf 15033171979) (lf 8191291228506517274698) (lf 647199)) (node (lf 135802102669479) (lf 9150503894947532996662) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1103512759985618956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211559) (lf 8781541966586139164680) (lf 3211559) (lf 3211559))) (node (node (lf 2214780949) (lf 126456723374182) (lf 2214780949) (lf 2214780949)) (node (lf 46734412128261) (lf 13691781196) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025113761) (lf 1130507970812559392) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178841) (lf 936830091722407956) (lf 3178841) (lf 3178841))) (node (node (lf 123708011454623) (lf 1523752) (lf 123708011454623) (lf 123708011454623)) (node (lf 113263389532298) (lf 8265105231896812109908) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676941) (lf 134703463465030) (lf 15906676941) (lf 15906676941)) (node (lf 10469851147) (lf 101166210138134) (lf 10469851147) (lf 10469851147)))) (node (node (node (lf 13221666949) (lf 1026932874287022156) (lf 8191246171619522560036) (lf 13221666949)) (node (lf 130303739076749) (lf 136352328155256) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 1130488177992351752) (lf 5839151171) (lf 5839151171)) (node (lf 137455329968348) (lf 999873890375352328) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1695919) (lf 16643981323) (lf 1695919) (lf 1695919)) (node (lf 1126004372998078618) (lf 8855446061760190873654) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885015) (lf 1130517865612050452) (lf 16711885015) (lf 16711885015)) (node (lf 3309873) (lf 7010429357724455305228) (lf 3309873) (lf 3309873))) (node (node (lf 1270031589404983306) (lf 117658213892182) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 125908377247941) (lf 12885770330) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 1130507971080994852) (lf 6913024035) (lf 6913024035)) (node (lf 3424613) (lf 8781388850795878055956) (lf 3424613) (lf 3424613))) (node (node (lf 11476967587) (lf 1035940071326973992) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 9150611997831264501844) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436039342) (lf 1130525565012131902) (lf 131957436039342) (lf 131957436039342)) (node (lf 123151745089547) (lf 936856480001851414) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 106507) (lf 1080980467862077524) (lf 8191264187117543702566) (lf 106507)) (node (lf 7449600047) (lf 1409114) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 1130512367248523272) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 7010501413119470108680) (lf 3178761) (lf 3178761))) (node (node (lf 14026940553) (lf 125355869569124) (lf 14026940553) (lf 14026940553)) (node (lf 105015911309471) (lf 126456723619942) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832803997) (lf 138001460477974) (lf 14832803997) (lf 14832803997)) (node (lf 3178821) (lf 7453178237092054122508) (lf 3178821) (lf 3178821))) (node (node (lf 121506572230797) (lf 15436316774) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 1572970) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676901) (lf 1103486373450989606) (lf 15906676901) (lf 15906676901)) (node (lf 3342703) (lf 7969849205141493235732) (lf 3342703) (lf 3342703))) (node (node (lf 125905692565637) (lf 117654858416168) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 9150611998930776129622) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1103503967784779846) (lf 2023669) (lf 2023669)) (node (lf 125355869397092) (lf 936849887898239002) (lf 125355869397092) (lf 125355869397092)))))) (node (node (node (node (node (lf 548869) (lf 1409031) (lf 7231862355198526914592) (lf 548869)) (node (lf 1026915284114751620) (lf 1026943867054456872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 1117010363385987158) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1130517869235929162) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 14227767307) (lf 7969903260431649685546) (lf 1269899)) (node (lf 16040452263) (lf 125355869159524) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 1103500665089097736) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 8191093033839028895752) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 1409180) (lf 1812111379) (lf 1812111379)) (node (lf 864796144030826654) (lf 963882482926272588) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034719) (lf 138002265882646) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211591) (lf 7453205258689818394636) (lf 3211591) (lf 3211591))) (node (node (lf 720662262378037388) (lf 100067101294632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1712327) (lf 8265096220299510841420) (lf 1712327) (lf 1712327)) (node (lf 61029808136231) (lf 1103492970520854566) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 8191246162823429537812) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 12214919222) (lf 999900283084193824) (lf 1335431)) (node (lf 127005875298467) (lf 918834391085056054) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502292496) (lf 125359358771296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 5460866824533992112136) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 136348502523994) (lf 8191246185913173721150) (lf 7526974222789667537028)) (node (lf 303125) (lf 954868686333313078) (lf 303125) (lf 303125)) (node (lf 122610110881991) (lf 134702523580428) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326231) (lf 972878683709308936) (lf 3326231) (lf 3326231))) (node (node (lf 954848892909928580) (lf 12483526746) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624729795) (lf 15302344804) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 1130514567479771162) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342673) (lf 8191246158425383026700) (lf 3342673) (lf 3342673))) (node (node (lf 10805829787) (lf 1008906378532012072) (lf 10805829787) (lf 10805829787)) (node (lf 50033081294923) (lf 9150593979034708475980) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040037) (lf 1103492970789290026) (lf 2040037) (lf 2040037)) (node (lf 9060024331) (lf 891800691847462934) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 4630618117) (lf 123158187999243) (lf 7969759141945038684196) (lf 4630618117)) (node (lf 102816082665643) (lf 12483657834) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079633) (lf 136354877866086) (lf 16175079633) (lf 16175079633)) (node (lf 25233924184) (lf 8191020976244990836744) (lf 25233924184) (lf 25233924184))) (node (node (lf 1302673) (lf 15301640199) (lf 8781650096957661364312) (lf 1302673)) (node (lf 1107989974287311014) (lf 8855392018564662329398) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901719) (lf 1103472078591655956) (lf 8120901719) (lf 8120901719)) (node (lf 3408169) (lf 8781587002582412951560) (lf 3408169) (lf 3408169))) (node (node (lf 5972877321) (lf 1026932875696308300) (lf 5972877321) (lf 5972877321)) (node (lf 14295802051) (lf 1080980471687282772) (lf 14295802051) (lf 14295802051)) (node (lf 1013431976714764448) (lf 1130517866417356832) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490139) (lf 828747003763834900) (lf 3490139) (lf 3490139))) (node (node (lf 864779649745649808) (lf 123158187999272) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535388921869) (lf 117661971955796) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 134704671424600) (lf 62129856929895) (lf 62129856929895)) (node (lf 12483354664) (lf 999890383049900054) (lf 12483354664) (lf 12483354664)))) (node (node (node (lf 319495) (lf 13691347020) (lf 828755801064947750) (lf 319495)) (node (lf 129753983254668) (lf 1026937274816561236) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916691) (lf 1103473177297993736) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 7969687068957837836296) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 117658213859368) (lf 5435957261) (lf 5435957261)) (node (lf 1432179319744348190) (lf 8855473083357955145782) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1117015867454570708) (lf 137999044263958) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3506485) (lf 7969660049559096819724) (lf 3506485) (lf 3506485))) (node (node (lf 102815008776339) (lf 126454307012698) (lf 102815008776339) (lf 102815008776339)) (node (lf 1630279) (lf 1035951072483262560) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 1130514568150859812) (lf 15369789603) (lf 15369789603)) (node (lf 3408231) (lf 7674593213570546450452) (lf 3408231) (lf 3408231))) (node (node (lf 15235080355) (lf 116554273030184) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898132676) (lf 1080980466318524500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317723713616) (lf 1103496271069052996) (lf 202317723713616) (lf 202317723713616)) (node (lf 327687) (lf 972888576092618774) (lf 327687) (lf 327687))))) (node (node (node (node (lf 548875) (lf 105565330522123) (lf 8191093047033168429088) (lf 548875)) (node (lf 56627600613411) (lf 15033172008) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040730831) (lf 136353804124246) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1103512764146368586) (lf 2056419) (lf 2056419))) (node (node (lf 1206973497100812292) (lf 1008923973604081750) (lf 936856486981271620) (lf 1206973497100812292)) (node (lf 7583637521) (lf 15436447846) (lf 7583637521) (lf 7583637521)) (node (lf 9003002017000365523092) (lf 1103512759717183496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 7674593206973476683784) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 954863187030343734) (lf 14161191059) (lf 14161191059)) (node (lf 12953567416) (lf 14228602964) (lf 12953567416) (lf 12953567416)) (node (lf 12913153249393488019486) (lf 138003205521430) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342663) (lf 6272631652368769122316) (lf 3342663) (lf 3342663))) (node (node (lf 990879889489035404) (lf 117659287601192) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630345) (lf 9150539935839179931724) (lf 1630345) (lf 1630345)) (node (lf 15504007367) (lf 1103500667102363686) (lf 15504007367) (lf 15504007367)) (node (lf 3252619) (lf 8191291198819703324692) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 116560715481099) (lf 7969903254934091546656) (lf 1597579)) (node (lf 1035927981531652230) (lf 1008906383632629814) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448525) (lf 1080987063388291168) (lf 14027448525) (lf 14027448525)) (node (lf 7986667575) (lf 7674476113383164837896) (lf 7986667575) (lf 7986667575))) (node (node (lf 139271) (lf 1138778) (lf 8191327254005001420868) (lf 139271)) (node (lf 11437512784544503578662) (lf 105565330948150) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571270) (lf 1103490769752735756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 7453367386077380771848) (lf 3195163) (lf 3195163))) (node (node (lf 116558702747780) (lf 131953878859888) (lf 116558702747780) (lf 116558702747780)) (node (lf 15235375299) (lf 131953878499434) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315872) (lf 1130534358689366042) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473749) (lf 720657306387398676) (lf 3473749) (lf 3473749))) (node (node (lf 14966579355) (lf 112162668904488) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 1035940071595622476) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 1130522265135022122) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 100066028216374) (lf 1071944679626637334) (lf 100066028216374) (lf 100066028216374)))) (node (node (node (lf 10000343173) (lf 12885770251) (lf 972878685588357156) (lf 10000343173)) (node (lf 783720904639398026) (lf 116561118855252) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8855446076609906966672) (lf 1103458883646619656) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1121531563521802424) (lf 738665108095549448) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433739) (lf 15435874315) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 9150548930943806783542) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967257) (lf 1130496974890811412) (lf 8120967257) (lf 8120967257)) (node (lf 3195179) (lf 666609712141336588) (lf 3195179) (lf 3195179))) (node (node (lf 5972959241) (lf 116558702264404) (lf 5972959241) (lf 5972959241)) (node (lf 125908377182403) (lf 1026938375670366294) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 1103473179177041956) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 6125057704176870785044) (lf 3375457) (lf 3375457))) (node (node (lf 1008911880453079184) (lf 131954281152552) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1495239061920104460) (lf 8412724220483030745172) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076833839) (lf 1103490773108179006) (lf 61030076833839) (lf 61030076833839)) (node (lf 12885229579) (lf 118759604551702) (lf 12885229579) (lf 12885229579)))) (node (node (node (lf 1630343) (lf 116554273030155) (lf 936849888703545382) (lf 1630343)) (node (lf 516143) (lf 117659287634006) (lf 516143) (lf 516143)) (node (lf 1744981) (lf 134702523547656) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 7231844327605877866504) (lf 3318163) (lf 3318163))) (node (node (lf 270353) (lf 131951865233448) (lf 270353) (lf 270353)) (node (lf 1432179319744348190) (lf 131953610063926) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1558297154224275482) (lf 137999715434518) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473719) (lf 747674506507763724) (lf 3473719) (lf 3473719))) (node (node (lf 837755303000948874) (lf 1026943870812586080) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12027736546106338197510) (lf 1035953271506518116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 1103503965503078436) (lf 1876069) (lf 1876069)) (node (lf 3441003) (lf 7674611227969055965204) (lf 3441003) (lf 3441003))) (node (node (lf 1351717) (lf 116555346772008) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 136353669906516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1130525565414785092) (lf 974947) (lf 974947)) (node (lf 12483657735) (lf 999917870841004054) (lf 12483657735) (lf 12483657735))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963870384875814966) (lf 7674593220167616217120) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 126450951569448) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972615) (lf 15033172058) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 1103503968455868496) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 117654858416139) (lf 1071965575314260038) (lf 95118293082253)) (node (lf 1369155862459121680) (lf 16107536496) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 52232775721031) (lf 134699569823756) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 7453250292487068925960) (lf 3244303) (lf 3244303))) (node (node (lf 172051) (lf 1026920781068402742) (lf 172051) (lf 172051)) (node (lf 1597507) (lf 14362820694) (lf 1597507) (lf 1597507)) (node (lf 123160269340878) (lf 1130491477735243802) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293515) (lf 8191093036038052151308) (lf 3293515) (lf 3293515))) (node (node (lf 4228128799) (lf 126455380754472) (lf 4228128799) (lf 4228128799)) (node (lf 14564237449) (lf 9150548943038434689100) (lf 14564237449) (lf 14564237449)) (node (lf 15503777959) (lf 1103512761730449446) (lf 15503777959) (lf 15503777959)) (node (lf 3449251) (lf 8781650059574266019860) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 12483117067) (lf 8781587015776552484896) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 12215222326) (lf 2751782921) (lf 2751782921)) (node (lf 16174948559) (lf 1035953265735155812) (lf 16174948559) (lf 16174948559)) (node (lf 16577781975) (lf 5903624711100845686792) (lf 16577781975) (lf 16577781975))) (node (node (lf 647179) (lf 123152416636939) (lf 7969930297422576746566) (lf 647179)) (node (lf 101717107957927) (lf 8412634131997808754742) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568621101254) (lf 1103496267310956556) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3326235) (lf 7674737322161552801800) (lf 3326235) (lf 3326235))) (node (node (lf 5838725143) (lf 117660630351958) (lf 5838725143) (lf 5838725143)) (node (lf 55530505150531) (lf 1008918479602712652) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212065) (lf 1130496975696117792) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408215) (lf 101165002047508) (lf 3408215) (lf 3408215))) (node (node (lf 6509830161) (lf 126456320278568) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 9150666036628746534988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 1130534359763107882) (lf 16175177957) (lf 16175177957)) (node (lf 117658214260822) (lf 936838887815544854) (lf 117658214260822) (lf 117658214260822)))) (node (node (node (lf 11074117765) (lf 954875280248963148) (lf 7969876235535350530084) (lf 11074117765)) (node (lf 95119232770189) (lf 125357211877476) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933443) (lf 134699301388296) (lf 5704933443) (lf 5704933443)) (node (lf 2007277) (lf 891787497707847688) (lf 2007277) (lf 2007277))) (node (node (lf 1695879) (lf 868363) (lf 1695879) (lf 1695879)) (node (lf 16644571321) (lf 8412724203990356328502) (lf 16644571321) (lf 16644571321)) (node (lf 136903762043093) (lf 1130512368053829652) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178801) (lf 6124985642184786214924) (lf 3178801) (lf 3178801))) (node (node (lf 1261056276323008520) (lf 1080980469271363668) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 15369674949) (lf 14362869846) (lf 15369674949) (lf 15369674949)) (node (lf 6778806307) (lf 134702523777060) (lf 6778806307) (lf 6778806307)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 112156226453544) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301387) (lf 9150593983432754987092) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503516619794991923246) (lf 1130517868430622782) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 116557292929064) (lf 972881979022753814) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 9740061023700435124228) (lf 1035944471588290644) (lf 7969876236634862157862) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 14362706006) (lf 7449468971) (lf 7449468971)) (node (lf 12544182333624451366932) (lf 1103489669972656136) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3514795) (lf 8781370829800298774536) (lf 3514795) (lf 3514795))) (node (node (lf 10805715085) (lf 12886311068) (lf 10805715085) (lf 10805715085)) (node (lf 106115691372719) (lf 12886425690) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 16443179030) (lf 15101305037) (lf 15101305037)) (node (lf 3277119) (lf 936825693675896844) (lf 3277119) (lf 3277119))) (node (node (lf 121506840682651) (lf 15302099044) (lf 121506840682651) (lf 121506840682651)) (node (lf 14430036163) (lf 126456722964582) (lf 14430036163) (lf 14430036163)) (node (lf 195719848296484) (lf 1103475378334548006) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244399) (lf 936849887495585812) (lf 3244399) (lf 3244399))) (node (node (lf 6778298373) (lf 1008923970718318632) (lf 6778298373) (lf 6778298373)) (node (lf 5436465223) (lf 9150593984532266614870) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 1103496271203270726) (lf 811059) (lf 811059)) (node (lf 112161729380363) (lf 6125057707475405668378) (lf 112161729380363) (lf 112161729380363))))) (node (node (node (node (lf 1335429) (lf 1026920779659116598) (lf 882806692772347936) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 16107044904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 16107044954) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1103503968992739416) (lf 2007269) (lf 2007269))) (node (node (lf 112710479093893) (lf 125351037190155) (lf 999913478834339920) (lf 112710479093893)) (node (lf 12282388643) (lf 102266795933750) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1130493675819008012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 882806691161735176) (lf 3162391) (lf 3162391))) (node (node (lf 696341) (lf 12215091254) (lf 696341) (lf 696341)) (node (lf 13356277955) (lf 15033909344) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926440472734) (lf 138001058578458) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490125) (lf 882806691430170636) (lf 3490125) (lf 3490125))) (node (node (lf 6375596059) (lf 102266795638824) (lf 6375596059) (lf 6375596059)) (node (lf 1712265) (lf 1117004865827717196) (lf 1712265) (lf 1712265)) (node (lf 1892581) (lf 1103489672254357546) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 999883785980035094) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 1523851) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 1342097980609806346) (lf 12483657818) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14027432081) (lf 9150666049822886068324) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 7010429355525432049672) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 1035953267681312868) (lf 8191327257303536304202) (lf 647215)) (node (lf 855785096552530086) (lf 112162400469046) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426882133) (lf 1130534357749841932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 7674755336560062316552) (lf 3227943) (lf 3227943))) (node (node (lf 1543675913) (lf 12886179946) (lf 1543675913) (lf 1543675913)) (node (lf 55531042021381) (lf 1008922877649223764) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709890961569) (lf 1103489671583268896) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359067) (lf 972858889278242836) (lf 3359067) (lf 3359067))) (node (node (lf 106113677893777) (lf 112163071557672) (lf 106113677893777) (lf 106113677893777)) (node (lf 112163810721930) (lf 8412679184486756958292) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906676909) (lf 138001998348358) (lf 15906676909) (lf 15906676909)) (node (lf 1277963) (lf 882796790993436694) (lf 1277963) (lf 1277963)))) (node (node (node (lf 13221798021) (lf 1026932871938015243) (lf 7969930278730879074340) (lf 13221798021)) (node (lf 95119165653132) (lf 1573036) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839151123) (lf 1103469878763061256) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 1071931485487022088) (lf 3162371) (lf 3162371))) (node (node (lf 7600842271574581133446) (lf 11544002600) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1126004372998013082) (lf 9150593966940080570422) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272277) (lf 1103500665894404116) (lf 15101272277) (lf 15101272277)) (node (lf 3326257) (lf 7231790286609372577804) (lf 3326257) (lf 3326257))) (node (node (lf 10404368998033136959498) (lf 1008923974744932438) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747289221) (lf 131954281152602) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181459523) (lf 1103489671851704356) (lf 7181459523) (lf 7181459523)) (node (lf 3457381) (lf 828753600833699860) (lf 3457381) (lf 3457381))) (node (node (lf 12013838499) (lf 112157300195368) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 125358553464916) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080995317645164718) (lf 1130534361105285182) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 125353386082344) (lf 972885277557686294) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 221195) (lf 1117009264881107028) (lf 7969930279830390702118) (lf 221195)) (node (lf 11745452199) (lf 1026943871886327904) (lf 11745452199) (lf 11745452199)) (node (lf 121510330785941) (lf 1103492968507588616) (lf 121510330785941) (lf 121510330785941)) (node (lf 3211529) (lf 7305649318299359805448) (lf 3211529) (lf 3211529))) (node (node (lf 14027071633) (lf 126455381196902) (lf 14027071633) (lf 14027071633)) (node (lf 7084410014100092207262) (lf 12886425706) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832738461) (lf 134703328296982) (lf 14832738461) (lf 14832738461)) (node (lf 3195205) (lf 6125039685380314759180) (lf 3195205) (lf 3195205))) (node (node (lf 88521223348365) (lf 131951865233514) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027382981) (lf 1117024661869101168) (lf 14027382981) (lf 14027382981)) (node (lf 15369543845) (lf 1130507971215212582) (lf 15369543845) (lf 15369543845)) (node (lf 3408241) (lf 8781505944386189901844) (lf 3408241) (lf 3408241))) (node (node (lf 94569074278532) (lf 1117010363385823272) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 125358687682646) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 1130525565549002822) (lf 2056437) (lf 2056437)) (node (lf 125355869110283) (lf 972878684917268506) (lf 125355869110283) (lf 125355869110283)))))))
set_option maxRecDepth 524288 in
private def p34306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6440d881a901520f041e1917f0062464c0e9801f0ca60a1433d826100da020413b91c300ca473433646b38ef21aca8e6c239239601e464051cb84ee020420085ad14f2090436786650d2a03040778d1709d2352a336cd191a6635c46b3810901de19b28e4c28500da194418482b922d601e48e3cd59238b08e463851c38ca60a1433d82610ca246fc8e0c309057233e28dfc031232600d406d81b10782339c6838d130b5a13a453c517fa2fe33d28dec653050a021433d8261133945ae32880c701ee45aa8dac2770102351470680ef2353101c8c1517f9a6e34746d98da901de09c403f81090cdb101c274866c8cf719448da43038ca6194433d91a9010a0c0c8bf828504c246d60f18254a357160c1ba517f860635d48d4917f1b3246ac11a91b4a3570c0c6ba8d9903aa019c33d86530ca246ac05880bb03220984140830923770aac8d751b59922013487f51ab860636648d480850cf6194c32882610502095401891931a5e01fc8d5919701de35348cd8dcaa357194414091a9010a0954013917f07e645dc06f81b11c49465e13686c180ce460a181d1a922fe19ec12b80571b6e0204135919701a606440d881a91c4a34546a6917700ca03bc1818d99230608dc3604a6f94de1aea181c06d050a076c1818228a32f46a48da8c91235635348bf9197038e05fc8dccce5027e34528cbd1ab232d46de0ba919ea36b46ac6a691a900ae44028d9c22b2363167c10251af8522445c10d51ad8f3e1aea8d5d1a900ae45fc8be90ff192146a68c2867aa34f1e8435751858ca61944131826701120a048c2517f8cf6194c32880c3019245fc13191a584ce46160ee8254a2ff19ec32880c701920c148b880cb0186026c07c80f701ea0ef470e8d4d062a324470891850572018c0418d9904da08dc8bf50f7878644741ee83d91c0637cc70e806907ee0c648d08e25082614742908523092643da8d1c79f0e0946861fb8069033e030434986970cc219a43908709084e14141b647158f421a52336c15f0d5e1acc332866d0d2a1c5406080090769467e328919d810e05b28cdc65103520c2c182519981ea01e28c9c1ad22c145f60a18d148d8301e464846a38d461de43604a6f8f3e19f233dcdcb14de267433d8651040235d41198d9922fa0ae41844a6fa32629ba8bec99d0cf60a146cc8233040235d2537c6110c0e06c40d68e251a2a45f4708911d1c0612e424e8a6ea32f35341858dcaa32b1e943c351938c22181c0d881ad1c4a345469784e91c22447470184b9093a29da8c8c65104130224104518f87b20ef2885c08b2215463633786c2a317013403c476d8f461db28c4c6c3018219bc34d420985020942100c201003e082205cc0bb0172461e0ec821aa30b065468a51838522460606086d70f3e1a4a8bfc0f305221b5c330869301820fd41fb9174a2fb34bc328917b89d228fa8bcc055014945de20183ff22eb380c88e8e10a2e7456c6ba51718ca245be06380c9061145b6036828522b7076c114467b8cf6456c3268dca8f0701b414281db045519ee33d8a988ceb19d43c1467b8cf6456a8b5c3150609459e329860f0bfe014402985808cf72a5425d83a10b3e3244547899d0c4a156432087910cf61d9411b858aa2b7456c8b35169804200d40ff51678b4e2a628b1c6550c2217fc8b1516581f601e28b1c35709114586328915f810e05c28aec4170a41456e68a8e230c22181c54a859f151e156431286430f2219ec3b2858906ce126c25a8a7686070ae46e543018606036418046f18c420d4427d84888cf319e437851598c42135c327515783ca079c30d51558272454e10a8fc4a2a311d439886450cef19dc3cd409981320fc28a7c7930dc71e8c371514d8c6a1874165864ea297443401b51498a5e114c3a9872d08e9451e0ee805704051bae3d286eaa28b1cac3d18750a287115423a514182720ac23c5c78b0bf51cb63cb872c8d5719dc355513f8e521cfe3d2873ea27b070c2a6513b8e521cd63d28734a273194416e82df0546093a89bc61b226b00c4019856ca26718bc262813909410936140824ca26309fc127512f89f616f41ae83e6a25b0d0400b86fd0f3e197a895c6410a5a44a63ca87970ea5449e2298472a24b077c0ee82e0a24713d4890c1cb039206a4187511f821a04921dcc327077144760458411064e0f0288dc1250062081288cc293222f1aec3cf86d685c31944170511584de0a5417586d70de71e7c37951138196036c0e451118e161de4351510f81a2035c01b510d83be078430d510b88260f02884c41b01bd441e087846c9f0f10348824f419f263d0424d8f86a20b06ac28c510387ea10aa880c0fb21ff01ac03c50fda1da43ba0e8c4f707e1072e0e880c7039543ee2e0865ca1f3194459850f786da109c87ac705096f1e7c39043b9811610441dc44b1896e182c25850f38a821972878c5350cb943be64084e9191943ae0d581c90a6e197228dc08b064243aa28bc51b01b6145a876c1ab0a7a103428e50eb87aa10241dc50e98b82439e308860321cb13fc32e45b3875e16ca871c6430ae643863c9875b8f461d6a86fc6110c06170486ec4f70cb9436e1d784f2a1b3166486550d7886a112406f50d58c4e131c32250d3822205aa868c6290c89433e2328467006d43362e485cb0181432e0f1827f04614326282845b09d9) (ReplayFast.packedGroup 6 0x19b406086970cd21afc904823718da2a440ec85870445482603391870442161c6d246a18ca20c2c18082ab23360a0403382710d4232046d480eb046e020406091d1230d29e63c786be8d43194418583010556466c14080dd0352019c1388083243646dc35085ad14f234ee905823718b23174084815e94f303ac1f18c5d21fa29e20afc0670182482c8e98695046e124c3328c5d0a421abc877815e8d4333d469d92090d41486e04181a900ce09c490880c10d2a1994367921b19ea34ec35081732425486e0418271242f07642d68240a42733d4667813f18d9484607580e518a1482e336806701821a5c33486bf230e33d469d86a11b51471e119823718c934ce0358d3303520c2c07d81c700f247c400e91609a6701ac03382711a6601e407a80fd1936351c03e91c49a67195400e804d00a2464c8c2818b1a6608cc46f46818f1e1a028c5c06704e21a4c35d80c108021014548823723ba173450e4a919902447463e466f815e471c8c583030ca633cc3378191032a066c0d18d351a3636548cd808722c246dc87680dd050200cc8c285ed1b1a35e41e085e51b1216b454851c78ca201ec03f80811a3635e40d691c6a31703840758c6900d6462a337d213015e33cc905806506064854138865101821a6c337877b242e35e490d8d350352466c18580c901ba0c0415591d3092648442908d85039e365488e84991b1236442d685431b1a17942e9521b8286051463483a11b2148662d68d88a42f1944044828104a209548c2801f004e07746a88239233231a2909c0af19e60194181921504e219449098d7901120a0412a9207006234d48c980ef032a346c03f9216a42702bc6798065060648541388081242634d40778195242f030434986610dae0a5c2f28d8d073e050c6345215880210146c4911d1b09484e04080af24160c0c13886510352466c18580c901aa037418082ab2316484c90a91d307f6101c6c690ed1b2948560cd81a31a3636548cf81730a3a14ec66681411b21474e03280c123a604ea909d2111b0a44746c485ad1439462e07580e518d2462c651520b820604249055211892612742908d94a41f03cc060520d81d603941f1918f18a1482e8c98d1a87b3022c88e83bd19620f646fc517f81de03ac63046a1810645fc68e80c10d2a1a5c33286690d5e1a840af813b09d2124c2908db2a413464407080ef01e603ac0728d371b5631b465281a90616013404280a90876073a903c6510c26181c0d4919b058a0c22902cd890b0e37d28ebd1d70125480e3d08688a303460414952019a36349c2c3911d1a4943f687e8c60a32b17ec8ca8758a3ff020403381d923ba090435e91fd8f421b3a8e8d1d10d7d47ee0e18314a3f3019c8ee51f7832647d606080910d261e7c34351f38ca22cb28f8c655009a013c0c6518f8812463a8f7c401080a37d2339c70f018219cc34e467b8d761b0c330866f0cfa1c3433d51ed8cd247ae34b80c0a3d3030434986970cc219a433e87090cf719ec03b51e781820dbc34b91e58f1e1c228f1c25704a1478603380691b09477e0e98254a3bb076410e51db863a0dd28c7c085231d473e18e849d06e947262c3836ea38f4584140803104a923ee1408254900744746ff40af815e46148c8830311f6200c6cd51b387f6101c6d590ed1b6534ee081810923263472401c303015e23ec142806d0ca2200c18a8305018e33e469d91b3027a01e40278cd09953349488e8d2690070c0c05788fb230a0a1432881a9060a0c2415588031951471607983fb239135668e380c0900733e413b808100da35640cd8109100536fe8e783fb1909200e03280e504ee020440191c501be0fcc06086930d2e198433486d70d420a5409d85e51b8a10342058dc9093a36fa8e2c65301fe17b46e285e5152d200e04588030b5a37026acc06d1a3e45848cf801d006206fc03c81ff1ab2039402291c523b3023c14891d78d121b663d086d8a39b013c03c51bf811646d620480de91f746148c8828500da194415c919b22e20c2411480cd01b606440d881ad003e00d40e981db078246fc03288fb239601946b391cd236923ee32a818b1a3a36a46d984e911f546fe0669191237e33d28eac78f0d41474e35091d18f1e1a5a8d9cc71028634ea057c285015e076c02b806d236546c60ed91b0a39f09c41f18c85239303042f291c78d3646f614a86dd8cde1b728b5ccc91a5a068c6734cc98336067c689467b800e0dba336c07f010234721f1c0f301d63212057c285010a19ec03683030ca61944309861104c219b4057830506120ae48b5831501be46dc66491790226366c67c8d1f04ee066c03f83f3010a18443078065230603cc0758dc518e20134204840b0152443c1f18330a2ff34740cd8cf4a2f302140bf91788d3f1e7c34f4cc9850a194418482b9239201348e340af8cda0a1403680c70352332405782290572462c8e24cc980da33bc699813d02863324632805500f102be1818285010a19ec336917f03ae06a40d681b10322036c329826100da46f48e78085015e03bc07991cb1a8e463c6a251cf84ee02048e786d70cc21a4c67c8dc900ca101c06051cf84ee021414985e519f2371403291cb231e37028e1c28500da46f615c8228a2ff0a1403682290572366a336c653050a021433d82610606007c0188035232646f48e480c701b6)) (q (ReplayFast.packedGroup 6 0x17842ee85830bc60a5c36d878f0d7e08748ee91dea50b101c8cb5283835606c469e52818c9a0b423c4c7a30f1217ea93fcddd240e352a93dc1431a6a06ac6ca80d9240e184c30382c90d1e346c3288611154a2c6c2748d890272447493bc4b9162d49a602d8124a48f1a0436d522b81b2033432881d303b248aa662c4930a46145a64dc5830bc11a3e0d3868f24d249dc93481a7035e036c06c80cd24aa49ec4468c9b07fe101c1fc840322ee17842ee85991bf237d421e83bc911b19543038611010201f40418d37194a36a469d911d231e127425c85491b5614a44464c9b993649a40d39255028634da64dd269034e06b40c88063198a491c0a18d3d193609d401d927d81821a4c3cf8687011d33160d3807122fd326e64d921d198949ee0d79269034e050c6a552798b32178293bc1431a69456e13e8db69aab49548ad8d54a357036c06c80d3019a374c88e83c11ba200d418b849d235608c2939c1431a89456e06c80d322b545ce15580d901a645ca934c68f21f2069c0d781ad0322018c6798ceb19fa344c92a80e924d633d4040827501821a5c3c7870924e60aac93b8d070b5a49a293bc0db01b2034c0668063223a0f046828035062e08c42c1836ea4eb160c1155273835e344c93581ad19fa1a3c679925519ea09d40d38ceb01d20644031808124db030434c87790dee0bb2934cd1524cf036c06c880f8b2a1782347c1ad0d1e33f413c81a719d603a493386130c0e082c1648063062608dc407926c8d1f069c038917f046e499c0d381af0322036c066806324d209e49238143198a352c90e8c9b00fa49cc361874d0d1d49ce06c80cd0ca2461c10d91dfa3be34da938c40722ed47468e882209a87351488e8d42a4df1de437b5267a4ce069c0d6806319d633f40748279062608dc429926d835e344c9358191230549ae1ff84031a0e44746825267834e06b41569266a4d306b40d39267828634f2932c3ff01811c5600b80c10e2a198a931c69b047e1b4e3a686d2a4c30f046b347018f1e1c0292fc20524bb0774131525b8df21c3a92cc05704ae07740ff52578d2a030225bc0c1085a12dc34952558112482a923c13f248d48de0ed91c29a9348dc6a44cd1827e3342929c6810d15494622d850509dd493e2828c26a49b1154239524b810208fa924d1610216063a91ec14d028e330a90dc65304cd482e328923c8d1f1a6c34780c107f20ffc201920b1a8905b6043865102da19548b0810b031e023490d8cc3248f0524675524580d6013c8b252438e120dba920c7270df21a4291fc6d30e9a1a3a91ec1e304fe095291dc11f12a91b263c286c8a4730074026818f02dd48de91b8ceb029e316291bc147028a31826a4cd0f1a92050c64451cd818e034c8e65235863a0db2919c455099a454233bc6770e6144a6894852ea46308cc6ae47418f461d02917c52f225219123cac7970f2948b634d80c08e571e8c395522b84aa3672914c65115fd2cbe2f28b2ea44f070c18952259ba610046ef5223835a0c22910c04100ed487e0d391b6a43b021c328810b02f205ba8bcc0f722f1486e0a1813f198a46dc64a51cb851246ce20791918bd617728c5cd1d0b5a349a877d0ef18b945c620780dea2cf09ac1368d78a1fb042c8c94d618bc216842ee4d338bb617842f183f31ab11a866a281951a0d19a669b819519e9199612080c10e2a1b3a330c79f0d9917fe3288a4c81670c0c337806704e202cc07786650d4234cc04180c10d26198434385ff007201340288053230a26741198c9f1ac20f2404945ff815e181c30780b30cca0c0c33786a11a66019c0778271010603041c7859b0d2e19a435f806b0366194c32886110bfe01e406380c9019645c407a80fd060a0aac8c285ed059646441d085ab073212d42c0852103fe00c40e991930446161c8e58da49a671994059838f00d602bc32a86530c1e181c2cd839f0bda34cc87e808b07820ef4010832123320fc287ecd07028a0e847054d3380d6194406580db01ba01e4184830522ce0b2c2d546a18c22181c1f983fb0802101c20286a11bfe37e40d885210a3a14e425a46a1a23a0e24703466581660c0c33786a10cca10042028a908ccb0c0c33780b30d4203bc0338271015e34cc636808101821a5433286cf21fa019c18182710102030434a86650d9e07643078607048216b46408a91223a161c2cd8a8ea1fb0764040806704e2461412085ad1902463c6df4d338ca20224140825104aa461412b8031238e464c8cb807f18b91a860778651046e1a84044828104a209548c28027006200d48c98d33232e01fc0a18ce69a670fcc1fd8401080e0f047038e0d01f206c406f46a18d4234cc200840521fa050c68350fda23a050c6824d3b9b5244746d246a181021a82699c23701de465a350c14319e902ce3378303015e183c3038d33016645fc63082370d42351488e859b1a86161c50c46a18106057e2009196816734cc13886510352466c18580c9019e03741408301038e0aac05986a1230a028c8db83bd02be34ec07583e318da317487e85ad16b934ee3368d3a82bf19b46938d0719020424075815e816702cc05b83fb0802101c20291b31522462c33086872416381c8768e0ca4170ef41ec83c3241300ec04846a18ca20c2c18082ab23360a0406e80cf00ce09c435083a5223a0f0490680332326) (ReplayFast.packedGroup 6 0x482c12a8d9503a607746b88235007e01dc33e879f0cbe005c0ad9290a53b10a4121c3af0485490e2c191f78bd617628bed1f7083e45f4141828704d2037406784e9033e01fc950911d077a0f0418b92a501d610f403185d90b0647b46c28237253947b6031840323da018c92152a589d2067c03f806324f634ec6bc80e30076100c11b8c98a5430a0c143826901ba018c6d48d89046e17ac94e46cd80ee19f43cf86cd047d4a760ec85d90b06087435f878f0da208fa8fbd17d051209a406e80cf09d247dc8f48dd31bae0ef41e083c3062e46828fbd17d050e09a406e80cf09d2067c03f806323ee4a7488e83bd07820f0c18b83212542160c2ec85e3254a36346fc8de9046e03ac201804119314a960cf807f00c603b41fc92a381821a4c3cf872108514a860cf807f254236346fc823701d6100c6a152a1833e01fc03180ed07f246846c281d9253f08dc680529d80c6381c6c480ed07f2076411b929b81824a4e68086930b061e7c2ec86d7252545f68be8d60a53316549039272a2fb13a420c841522fa37d294ac08b078200a494351f789d2067c03f929523ee022c20a802907814a5e17286530ca203fc07c8313251b098c51c528781164a341de527580c6074c00a81d906de49d46c451f789d2067c03f9295251634ec94391f6a52b381c1fc9284a527178c14b52919c320fd403f9196a51f16842f0528d888a037a945c651251302241418255006a10541e05287880613a403f82e70caa194c942808b082a0ef41e083c3062e0c841f8826f01ee468406f82831b554a1603186511b52381c044920b050603b494251f7880613a403f8063250e107c20791911b5234dc93d808b077a03a401d83c304de47da8c8c40f05064642943c40309d201fc32a86530ca24a1c0458415077a0f041e18035062e0c841f8808d04de468493d828304a9468603f80ed23414a1e03186511a8a36a4074808924160a0c942c2551b12077413c8b199ace030411a803f16310b9e07582e6a50732ec8c78e18a4ff32fc8c78e1ca45745f47064cad9bba375c65684e9245549ee6d98ca51b5613a48c78da8a4cf194458d469d8d3a0302930cd150802341a8f4cdd11bba44742748dd2a35734ec2748db29aab35541e051a987860ef28c5c3c3084d45f630885030c0e0d9c25c865116362c5c274849d1a0d456e87c918b1a5d433613a915a9aab1a5c3c78709062e00d4031927506dd267e2d68242876709d4009801502c20ecc12242e7933e499c1734d4380c647a2347c49d080619cc1b942e79aaa1a3c4cf92550cda064403180af23120b9c9418d211bbe37746a18cfd0182042434a90cd0f4213a4357816085cf267c92a80af23123554173917d1a8710046a1517d8d1e267c92a866d015e46240c8917780c645ce06086990ef21bdc17542e78d1e267c92a866d0322018c6a681ab1c4a45dc06086930d321e7c3bc86d70dee0b9c8b982390521350e6a18407080a06ac40150cd8322433406086970f1e1c246e991ab223a0aac6e8849d23a535568d4899f01b603642ee80af03660c4c93f9255231249ec8be868f133e4954336819101b6036406980cd00c64a148c18239250e08a46aa9229006a076c2d69260a50f1a3c4cf92550cda0644031928501821a643bc86f705560bb2942c5c916f949fe4cf80db01b246a42ee80af03660c4c5c051a983661a3c4cf92550cda064406c80d300c6194c2f191a9015e17b4189918914be098413181db231e08ac2cb91ef1ab149ee0a18cfca3df47bc70183fd1c2149ae34980c0a457463c6e951a9a4ce267a8c4c26b04de3672654c3ff080632a2866c3ff0806374c88e8dd099df33bc13d827d1afd33be6cc82791bbd200e4018e0c9933030458cc6930f3e19f403b499fa19a267c347819101b20334031865119ce33cc689807f235249ac58c8cf504aa00d40ee8cef046a462468a827b1932036c06986070c22160c2c38d0523bf0df41c584b2a313267c3478ce7219a344c06680db0ca2036458c8cf504aa33cc0ee8cef046a49ac8d4807f0322018c2f0858301d609b4680d18904392c664cf90cd1a2649ac67991a90d1e339c03f819101b603640318273163234542f08583046e326610e86c30e9a1a6c07580c09633267c6798273219a344c935868f19ce194464c8d0709d216b458c4c99a3521a3c673807f0322036c0668063223a0ef41e08d05078600cc01083170642161c680804106de1c1438387090f3e1e843c786fd0cc61a5c1a08017018211bc08380e901c6330c6758c9902fe049a866c99f19e608dc4cf8cf3235206c467e82790356018c866821d23521a3c673807f19d603a40c88063062648a49428d150b9a48aa8d4c0d9019a19440e981d904aa33d2866c063133e06c467e868f19ce33cc0d58ceb01d201fc13c819101b6036436186bb0e9a1e7c34d86d706260a5c91485e3219a177468a4d43880210146a1499fa4f646a415686130c0e0b9416482370ca2267a88cd119044146a693d823723be050c93d80d9250646a493f522b84f6018c07580c10d261a5c3cf878f0dae1afc14b821d0b8e2df28d4c68f1a4201fc915819100c603ac13692852352377a942c26d01b603642f085dd0b06178c88c821ca3bf03640a1928324fe49ec903823704da1a3c68b807f0322036c06c80cd00c6194407592851a9a))) (q (q (ReplayFast.packedGroup 6 0x327c58c87090f1e1a5c13780c099370b9c20d852104de326c64f84a7195a36bc0a38cf4993f327c6fa8da507ea46446fc4c9f87fa0fdc6d491911c0d326e173841b033a01fc03180c10d2e1e3c38486bf163232c46d28c9f0506326a658c41b0a42124c0ce807f195a35e441f8cf4995b0a0c2c985e0993f018c3288d851b4a02241418255046e074c10e4b1985ce106c290849300c648d46d49191250920fe084866f855a474a0adc15b0cde20fc88e8dff163232b464f8ddd199238946a18277080a01fc03181d90b0e4a7a64fccad00fe067464f4cad81c603b49414c9f9c4a09dc88e8dff080a022c03180c10d261e7c3438def1c32463c2048c9f19752c660ad866f1c4a20fc88e8dff080a022c03f8db32416365413d858701d62c646ee819d0116482c6ca911d196237fa41fc0eb02b619bc7128e0d107e377458c8db30b5a32b46a1c0af1b2932b611b8a1c96330b9c03186510112482c1408d9504aa0c2413d81d303ba0aac6b88235235d20fe0ad866f1c4a100403f8063033a09f406086950f421abc367883f24aa36cc2d682450022057241fc66f1b2a056c712840100fe06740318237107e179470c8b19070e37fa58cc60f0c0e0d9c2c3859b23e520fe13e91808cdf056c58c866f1aaa20fc07180ed015e32b241fcb1902b620fc3378d551b4209dc0459271033e01fc03180c10d261a5c34d879f0f1e1d3434387210e121dec05791e90ba6375c6a18cac8ba717942e9918b8116018c6ef85c72315377e04580631bbd462e21684290a0a0f0c1b68317077d35560cf807f1aaa194403a89bca2ef10fc06f4def8ca2194c20f91b29bbf4a941b983170a0a462c1df4d55a4e209d48bb4d438812327e8d492088cdf03ac0ad883f1632327c6aa8da1011603741e0831704d24474938819f00fe018c06086970f1e1c246ef8d4323da161c3374ddf82b6368403191e9239235fa6aac23d05ca0a2a64fc0eb02b6327c303883f223a183c2cd9271033e01fc6a18da10ca237bc6bf866f8cde35ea6a1d2ad1b09327e0ad883f1632067c03f8c9f0ca22cc4303911d0c1e166c59685c71666194c17385ed08124a5264fcc9f01c603b493f4c9f9b3209d4303911d0c1e166c938806301821a643bc86f70ca22cb4177821513792c660ad8b19193e49540578d9c993f056c58c8da124e2067c03f8d55193e09a414091e91afe161c0758cb1846e350a64fcd5502b62c646d0883f01d609c4045865104aa00d41df83c3078210240ee82510c0e4474307859b24e2067c03f806301821a4c3cf86872412327c1ee8cb09b430c0c6ef4b19907e022c0ad9271033e01fc0318b1901ba09a41de83c107860c5c190922124aa46ac6d091a1008203ac8fa927aa44320fc0458b1901ba0f0401a82690ca2355412980eb02b6181c41f911d0c1e166c04583c106420ef4938819f00fe018c328861101821a4c3cf867d21ee32c45988b2d0b8e2ccc2208b1f0a0a49da658c6550ca632c41f850f780c636646f98237244135560ad90f71b6d2c6641f808b02b649c40cf807f00c603ac58c806d24aa46ac86680c1245610246aa522ba4aa36ac9438db69633056c1728cef107e44740459271033e01fc031865101821a4c3cf8687163243dc1288255006a07741e083bf08120f0c03180c10d261e7c34386070c1e166c3298095193e32c605185ed130626042e3897c993f328c6588c9f0b0e45ce11a8d42a1ef056c303883f223a183c2cd8651235635e46f7c58716592c66045807f05ce19446db8255006a07741df8d75078643dc01f8093197d20fe274815b24e2067c03f883f1632374c14280eb255d2c6641f826902b649c40cf807f00c603ac8b9483fa542056c2748e1124e2067c03f82e700c62c646d48277245620fc6e980eb01821a543d086cf015e37ba41fc651107e20ec94b80dea45713a4950840b245637d2955ce110c1e181c32892aa9633056c2748e1124e2067c03f80eb16314abe6c492ad846e465a955c59b240a2cb2950c4e902b6381c70892878ca619448d9c5ed22fb17945994def9b12076413b807f047d2c6603186510112482c12a8d8903ba09ec58c415b80fe0b9c031917d02b6022c88e8415077a4a2c1e08dff078636cc18b83211bde01048d98e19231e32ec071924304d20a1c6ca81d9046e1b32921c08b082a0f0401492870bb946ce03f806301da0fdc8d98269050e0a246ca8ddd046e067464c51b387ee03b42ee85e10bc6160c21490f52549056e8be807f00c638340ad91b304d20a1c14482831b2a37746d980eb03b208dc0ce92431bfe4a841d890f8a543018c06086930f3e0dfc33e92211bdd490e20783fd248634028d9d1b302b745f4706807f00c6386407683f502b60374134828705120a0c6ca8ddd1b6608dc0ec819d25354a762ec85e32301056e8be8e1902b64a746d98cc925414a9e11b8297222e461a950c5e10b0645f470692a1254e4aa61fa8063063a0dba953c5931bfd4a96031836ea53b45f417386530ca20224905825104aa365401381dd01be35c411a8267012e23820add17d1c1a386406884191bfe0c740ad8db3199245f4706831d07ea03b403f806325420dbc2c185db0bc609ac1fa80c10d261a543cf87a10e421b3c94e52a19c1a0fd4076807f00c61c243c792918d2e09ac060415b8ca23864076807f00c6) (ReplayFast.packedGroup 6 0x376a110c15b05ce024c28e801304422c6440780af1a86053c3664b1984420d9c049801302b601fc031860f0c0e19446588da10b36101458c82710e121e3c34b80c1032635148768d350b0e08dc4db4d458c0e0d9c307859b1b1a161c8f94cb1812608846a68cb107fa056c1738521092614740098d45019e0a246eb8dd308760ef26a2cd4d00c617742f085e30b0617ac6c68d45046e1c3c1b84d4d84d217742f5826d1b191c3e38782970df21b7a6a2c317063a2cbc7034d439bae14e46ed4cb18442056c17380930a42124c03f80631962030434986970f3e1e3c33e870906da0c5c003831d165e01dc11b8d889963004c0ad81931ac20a24366cdd721da34f2110c15b05ce024c28e85230a42124c00980631962088414386cc9963056c17380930a3a148c29084930026088464dc3f700c61b341348289050636746bf81d9046e1c141b68317063a2cbc6e947058e0a1c343cf874d0e421b0c216821d0bc6160c2ec46cd87ee17742f085e30b061b3258cc40506ce0b9c290849300c62c6418b831d165e48141b94b2f81160f0258cc40519611b361b9823fa1ea10b2049c01302b6194c20684170836368411f8dd1012617b405785e51b0a08dc50f423f8026056c20d8da1082e10343078607047e375c0578d8d0b360f662c38237143109162d68b2e847f056c20d8013044337bc6d0401381d6004a049c40d082e37e2009c15b0ca61944110823d04ea004c1d28413012608fc12286cd07b2023441fc26314991b361fd880f22e90916045815b08260f04190911d1bc601fc6c2823703b2010403186cc847f024c0ad80130826088420283f7047e203c045841307820c8418b82e70a3a0ef421d807f00c636346f481d9046e010403b867d0f3e197c00b81091a1508fe045815b08260b9c28e83bd08763872049c15b05ce004c209851d0a461484249808b07820c8418b83bd078644741108275033a01fc03180c10d261a5c3cf878f0d0e1c843848c9b1bc60104213809307b1004e0ad82e700260fcc290823f107e37d425382451a0d267e1439278907f056c009823f07ea0ec417383f30a420b94328883f094e2bfc18990ed1a16051c70a483f85ca19446fc90ed06262bfa11fc2e707e614741fe83f71c0e43b429c8d45029e382a009c22104ea06740ad807f05ce018c06086950f421b3c009823f133e37d420b8d070a42129c122c1471c1508fe009822104ea056c173823f0a42124c41f880f1ae209141218d06907f0b9c11f85211c06345425381471c4509160ad82e7047e147429185210926088413a807f033a018c06086950f421b3c349879f0e4235c40ec8245075e090c68a86af0bb2178c88184471a151abe0318583253d090e0ce807f107d08fe20b841b1c05004e110827500fe067403180c10d2e1e3c38486950f42056c173823f0a42124c1b686af00fe004c0ae423f844209d403f819d00c6030434a87a10d9e090c4cf8b1900da1a5c3c7870901ba49d411f4b19848617141b3822104ea01fc0ce806301821a543d086cf2556267e13a807f133d090e0ad8b1904863844664c41b101f0a1c4074b198ca2350c6c483b3846e26f2121c22104ea01fc0ce806301821a5c3c787090d2a1e8436786af0d261e7c390815b076633241218b189a87088413a807f033a018c06086970f1e1c2434a87a10d9e1abc349879f0e42056c1d98cc905ce018c58c836d075e124c122852103b2106c6cc4cc985ce018c6a68cc5881a106c70e4b1980c60db46628426844306740ad807f04420e94045911d08260ef41e083c306422c646a1920b251635548ba8d851bc60fec11b804107b2475c6644d55880a0fdc6f9927f21ee010492980929a87022c20982e70a3a0ef41d28d3b07ee10ec6d54b1985ce104c290849301160f041908317223a0b940318b1924164a2c67780c10d261a5c3cf878f0cfa1c2487b8c9b1a86361264dc06306d92c6617384130a3a148c04583c1062e0ef41e183a500c634ec65887050e121e7c3c787210d2e109c0608dab04d2490c866422182b62c6464d822107f61004703926121da49ca110cc9b04fa06740ad807f05ce018c06086930d2e1e7c3c787210e12088492a8da91aaa369420b8cf50a42129c0a38dae9aab4954031831d196210346d585e5085a33141b64cb185ce018c6a642219936056c658822102b6067403f8d551ae30b9c6c2841719e6148425381471b21355613e8d5180c60304349879f0dae08dc1484d438d261e7c36b8237199309f4148422184fa01fc0ce806301821a5c3c786bf06ce33246c49205046e08841568d06999301fc03180c10d2e1e3c38482e7063a33246a180dd1a9b1484249836c9a870224349879f0cfa018c328825503ba354401f823900ed332618e808900c6030434b878f0e120b9c328858706ea124c29080dd04aa074c94f4cb184fa01fc0ce806301821a5c3c7870905ce36a46bc8cc91b4a105c6588cf499930b9c031831d0b0e0dd495484931b5610342904c9b82b62c647088c9b07ea387468a90ed0286353264dcdb70112482c6cc82e519de067403f82e700c6030434986970f3e1e3c33e8709046e326c70184171a2a32c62908109055a124c8e94c9b863a022417380630ca20db403b8493007600fc2908cbf1aea03748f14b19833a01fc031841b1936495414392791b4a)) (q (ReplayFast.packedGroup 6 0x19bc20484131a16363470c84b9055a1274568409384de1a941d2801300c634bc68d9201080a03ac11b80930cf6003410e46a5a23a004c1738063082a4a2c5978033064245846918d251a3619b468e804101d608dc03b867d0f3e1a4c35d80c123ba0fdc2c191f71a510f6635283d924aa43d4328808705ce05c40858cd90d4a0f6492a90f50ca2021c1738171021643e492a86be87b30f6435282e70ca233bc382808702e2042c44a81a11bea341420b86ae912b1a9467787050ca2021c1738171021633643528cef0e0a43e444a823d19520ffc20083b107ea271470e4ca98ca2021c1738171021603ac66680831aa1225688190f68e0b004c6978d271a36020c20087050342339a382c23701d6004c87c806319ce0ab425b85c723010f6635283d924aa43d4328808705ce05c40858e228d7f1afc66785ad19c91afe6ed8d1487b30d9c35283d90d7e37d4661866f19891afe35283d90ca2021c1738171021600c430383670c221afc69a86a507b2021c32882e702e2042c66686a519de1c14075836723de3542382c6110c0e0d9c25c860f0b36020c7088d071c1a481424e88948d7f194406e82551c450f661b386070c1e166c0098d2f07b2346a352cd33101e1afc69982e70ca21c14043817102161a940d08df519861abe29084a7247a343a352cd330d7e1c1404382e70ca205c40858ccd1a660b9c65685210a3a1afc38280870ca205c40858ca90506195432986a50bb208dc66b84a7088e15348db826313391a9669982e7195a148424986bf0e0a021c075865102e2042c6548283020609bc0318583046e377c8ee808103b21b0c357874d0d4a338468382ad0275338687c83f5076237a46db4cad9a661afc382808705ce19440b88025006632b46c2859319c132b669986bf0e0a021c17380eb0ca205c4012810b19520a0c019826f1bbe335c6708cad19b13386303861123bd32b60ec80810d5e0ffc689813f19c132a62f0859319ad1c16137801305ce349c6928d1b0e0a14842538ce7028e34aa382c0131a4a32b468e81d9010608dc07580631bea34b46548d908d7f34cc4078d3306ce1c1466180eb0ca2021c17381710216358414186bf19b1330e17386070c2206840cb8df519d6148428e853b09691afe18e83fd010609bc328808705ce05c4085806301821a5434b87a10f1e198c35f8e0319863336679813f1999330e328808705ce05c4085810300c6076400b803d198608dc15691868e0b34cc0098d27101e0c741fe801304de03ac1738d1b046e35841418d1d03b23534290851d0e0a1364695470585ce147429185210926004c031836d0e0a34a4876814f1a2d35360098d1b046e35841418d1d03b20ff4041826f01d6018c6fa929a9a670b9c32880d1083235340b8810b1a66335e682813f19ad382e2ca822a9a67194406882e71a9a05c4085840f1a6636de7058d0a9a6709bc20d8df5081e3854031865101ba03441738d4d02e200c412a810b1bbe02046998db69a9b004c20d8df5081e385420c83f301ba018c6938d291a4a09bc0418d4ca207194404382e702e2042c87c85ad1bbd43de328808705ce05c408591b8a1eb004c8ad50cd8102474a662c0dd01a2004c87c82e70ca2103466284131a52381c0b885ad006209546d54e23a1f2377c8dc85ad19b1377e03892129b6f03b41f9867319b3341c09f8cd88cdf194406e80d105ce05c40188255021643e43098607059219bc2098db7034234546838ddb8b5a33d26dbd0cd21f2377c6db8ddb0b0e46e2672c13f19c9377e1b386070c1e166c07683f30ce636247118d068cdf184c30382c906ce194406e80d105ce05c40188255020600cc20f83f31bea10741df83c31bbe19bc9334ddf86ce181c307859b1c4a365468985871c4519be86680ed21f2018c6ef8db70102030434986970f3e1e3c3908709084e462c2828d150cde36626dbcdb70b0e35e26efc3670c0e183c2cd90cd01da018c87a80811bbd43d66bc8cf51c470ab45754ddf81821a4c34b879f0f1e1c843848dde9c2b004c17380e901c603b46a38cb9236e34a2705c13f19b9380e67a8651010e0b9c0b8810b199f04fc6674dffa34619f26fac1a1034a344a339c063010619cc9544df380c64a9a6f4d0ed06262d8a4e2cdb71c4a022490590ed1b320c4c11b89c4993f0fcc9458cad193d355603182371aa9378e24985209bb748646cc4dd1833a064c3668712953f0ab454f4d918d5e4a726b8c5e5183d355606e80d10ca209540e991ae9a9b030434b878f0e124aa4699c5831a6534d6290851d09b212d258cc19b19f91c4e0ce819f1bb912de8e880c0877b09cc8c34221855a2b520afc7a10e25056e04583bc8127018c06086930f3e19f403b80051a01004e93380eb012634d425b822102b60b9c049851d00e2004c0af90ed0a7235220afc07f1b1a37e46858237223a066c0af8e06802712dc11080930026368458c8d451b1a09b46584d45a396368225bc093096e34d640780af163112de20f815b05ce024c28e85230026194c3288d351b4217b413885e5096e066c6798237137512de2f283fb00fe018c25b4d438bca287a69ac221012634d413485e10b2609b46c24d358126088458c8cb185ce018c3288289061217742f082ab0bc6160c2c98d85046e446258cc22102b60b9c0498521002637442538cfd028e) (q (ReplayFast.packedGroup 6 0x9bc1d8865321da17b432882450d7609841768d8d0bca2922176d0ed048a1aec0358401033a01fc0498067238a32e46b5823305d90916009865118da091464243b1a1da004c6488e1d0d760fd4079866885cf03ec03580890ca21aec360807884a7004c877926684430e240b6826f033a01fc009822119023624706806b0d76019c9388d6704660bb40498cb484430e240b6801307621b0c1298c691b2a01ac27488a901260882129c6c300ce08843f1801321de281492c91c684431004044826f033a01fc329865104a2035406482210d76099c173825285db03948c14221a422030434c87790dee0bb415582208d8709bc0ce807f00263244712806b0d7649c43618093197d1b0e07286688d83007c026921b04a50ec61c486130c0e0ec416487e3044119a66cc8d7500ce08cc8c142518112194c32891a504a110ae2f28b8082db10ac0b682830cd110ae329816d01120a0c328825104aa0774133842b01ee009c00f823d04de067403f8c9f01be103c20c91e123321944141808904aa07740098c6907c6471c8c1442b885605b2334c0db1ac110ae329808905061944128825503ba099c013801f047a327c137819d00fe46640098c6922fe471c36043b18762194c13186130c0e0b246bc8db319ea13a41568a2c82db05b406d83d981b235820b6c01302da32041c487e30ca6194441f438986261944582416d885619a4876838907621f8c876816c876309bc0ce807f0ca6194413186c301ca28fc3f78a4709d20ec41ec8d94901f004c32890ef147d0e26876826f033a004c6368d791b66019c1ff84e90fc6004c63690ed1b6603fc03f8ca501ca030434c87790e96203c0e485230a8614346d7849707123692407d1f1220119a6189842b081e19a428e865115fe2bdc1d7843b15e51afe1c983ee8d4b1a640604669862619a438286530ca24a32334c0130ca243bc57b442b885619a435287e31b1a1954329865104c60fb435f8ca28d4b19a432a865106262bdc27486a51b2919a621586690fc61954329865104c6200e1f68a47147e0ebc51d47e3809a4402382c04d00d64662361c65304c619448bd8cba8d7f0f1c51d46bb80a24402334c26f0caa0c4c33486a58836147429086a189b21532334c067033a01fc33481d924c619bc6a38e1901de4992337c3f5241d19a632a85491a6e36cc6d584e90ba714a45ac442b84de067403f801318d23214636806701e60fd41ecc1d924c60302110c01318d2316487782208783103406f43b3893a2e4a173c01f00f105b630986070592004c3288c6918b231d48778a9e8177111c2a640b9873e1532058c01318c203c46424093809a4662009c0b100260f6404940b18126004c1738651050a0c2415c8305016219a418a40b1802649540b6916b199243d2009c09305ce194405c808b002605c401983c101ba104c90383b2802702e4045816d016202ec049801305ce194468d842b1a3a0a041848255055600d46aa83c08857004c68d82370172447469283a502da02f405880bb0126018c2158303240219ec8ee442b82da02c405d809305ce194414484150612177415585e31be502e604982e70ca202e40438171006223ec05c82e7012610ac18185d30cd346dc2ffd1850bfd174e0b690f90cd216b4350442b81260b9c0b680b101760b9432885c505120c2490382ab0cd20ecc20d8d450a3a14842ee8cb10a46124c2f18c9b1be636321d9c16d0766050c0d18d4a876733ac0cc8d12817305b405880bb0126004c17380630ca2346c11b80b901120a0412a830903a646ea05cc2370026349c0b680b10176024c173865121ea34741448309055637cc05c85e30d8617742ed874d081e10642c1870d1a524aa4692416d81260ecc075816d07b31abc057416d8766022c173865107b205c401983c101ba05b21ecc3b3223a024c009860f0c0e346c692823704da1a94181859b080a161c3f191968767024c1d983d921fa024c1738651050a0c2415c8cd101260b9c328828523810f6604983b305ce194414283090572004c68f43b381d60b9c32883b304d20f640438171006209548b343d9802609b468d43b387b2024c328842b06060ecc90a442b87b20fcc04982890bc232c41fe92991a0d0f661ec809302da0a042158081010636a2215d0f901260f640b6828105120c0c70185ad255d05b61738093240e05b21ecc09305ca004c6938d1b07b210041fa8d451a510f6611b80131a4e020c8cb40938026024c67e8d210ca2021c1738171021604fc669409387b24474049925523121abc337911d01160e9400982e700c6181c32986510c22174c8ba8d251a7603ac0b8808100660f041df83f30812104c1e180c11bf217b440184b90d2617946b8879f181a1c84282842a8ba7022c17380630ca2174c0b880eb0066042c1e083bf07e6102420983c323721aec060808100fa33d46d98ca5236e223235dc6930f3e1c846db869b8bca10a22e9c01305ce018c673866d1a5e03ac20280c10d261a5c34d879f0f1e1d3439087090ef6174c597831706da124c24e85211a59174e0098d2f080a03ac3298409082634a42f68d2d0ba635c2357c415101d024e1ec911d012619be6fa84131985024e1ec911d0116004c1738651012634940b8810b19ad024e1ec826f0d4a447404582e70c26181c3288611012605c416480330782) (ReplayFast.packedGroup 6 0x4ea628c2890bbd0c7e18f80c0982b0aac8e94b9384ba19725acc4fb0cb92cde34080769633014487f4aff86320dba57bc30b05991cee39d85fa953f15fc1004a9183061972192c3250646186a51fc04f21fd28b61368233058d2716095899f89fa062a163c0e5008a223215fc2bf0c1a0b1a446c07d23b11e9603e91f48f47019c68044b780ce12da34dc0f30d3519ce1fe86728f4309b46f9467b80d219ea3cfc0ed084d1e5e281888c848709e4121478f87fe473a3c6c4fd22451e2e02d911a8f0f08f464f478587ee4a923bec07d24111dee13991fe8027004c877407780c601da0aec07f02b9086e033821a84830204120416180fe05821b8c06906e10dbe034836e811f01f404743b781060eda1b6c06906d90dd6034837486e701a41b9421f80ce087a111c06704450876033821c8277019409d43b581060ed2048c07d0121025603e80948ef3108c1e647758f2e1e2a39cc7970e711d763cb875c8e331e8c38c46678f1e199a3abc79f24d5197e3cf865e8e231e7c3ba46fb8f3e1c42374c6fb0dd11b2e37d86ca8d5b1bec35647558eae1d523a3c7570e8d1cee3ab873a8e631d5c398471f8eae1c7a3b8c7850ee11da63c287688e3b1e1438e475f8f0a1d7a338c7a50ce11dae3d2876a8ecb1e943b246f98df21df2393c6f90e4d1c0e37c87028e9b1d343bd46b98e9a1ae23a5c7790e95198e3d086628dff1e8437f45fb8f1a17ea338c7870bf5005e33880168cd719ac00b46678cce005a331c663002d197e32f8016877b019c1de4669832619a24c8c63322b123ee0449130849b022412648a980b6447a054c0850151225603690d8845301b411443bb81160eea1dfc08b077d08c60368230845b01b4116422b80da08aa117c06d045d09560448254849f022412742dd8ca20b72245c6210915029e04280a6814b021405240ab810a02aa2c0c61f0b0112463108490891b188424644898c421222247c621091d193e30e864e85c7194417142df8ca20b7a16dc65105b520fe04390d282d7021c0b54169810e05a20b7c08702dd203e0098a90900701b486547ef802632423f1c01319191c260098c888def004c64246d98026320236bc01318f91b3e0098c788d9b004c63646c3802631a2360c01318c91afe0098c608d33004c62c469580263152349c01318a11a260098c5c8cdf004c63a466980fe041c0ae442b8b8209821c4c26f01de0a421bec6d90d9d0b9e2e083e682e314f47c340c180de0df2049c1ab0a4101e62158dc100f210ac6dc4079812610ac03c81a70c26181c16190f901824954328808702e200940188229050e1a4a060c0930c26181c21582c321f20c3c03c80c1034e46dc32a865305ce0e2435f83ec80f3024c21580790d2d10ae04980870026194421581a702e2009400e9165190231d4060c083034e467c0b991b7002631649088c5118aa09bc03281a10086023c34487a10d2a19bc0608c8507fe43b4646442b88564954189809300f2004c62c8c610cd204f462a46698ca6194490e928c8857184c30382c906260b3203cc6990cd201ac32a80792332031c2154699821647348b0438987122d8a173c2e719f11a5e0098c708d27366c2d68dca8cd3013c04386550ca248e2215c18f233d0e261d78abe85cf0ab46bd425383ea438a122c06500ce33ca049c389048a03ec049925500da194c32886bb00f209848f888f4848b0e2404992550ca2091412982e715ed0ec60ed83b085cf004c66490ee84a7024c1d8801f05cd09160098c810ca6324412990ed0bda0912173d25505ce03dc042801300da194c32882870762076c13080a5147e06e488490ee87630a1c176c06d1c150b9e0098c810caa194c3288263101e43b4401429783b60812110c37b096905b620c899e8127024c0b68d1b0026317432986bb05ce346413082331339024e0b68d271a4209bc1898d1701260a5c1108d2f0ca617b42158d28852f348468d829707ea0ec214bc0ef032e019c04180c10d2e1e3c384829705d90ec61108d2885db03bc0cb80671ab10a5e20d85e30bba176406c85830b26148414b8d24812705b4189801318ba0e7c049422180260e7c62e40939a5a345c0098c5d00d6349c87c86550ca634a42a4852916b20ebc59b809307d905b603f816d1ba635fc11081b30762368491282ed0d9a03cc2f28b19002631d435d8d5d046609b40339180876306cc6bf801318ea0bb436683b10d7635721d8c41b00fe2c6411981d501e60fd41368067252619ba176cd7f1bba13a40098c750d76357411982e70ca609844c8422182da374c03f8d3d0326088491283b11b72004c63a839f1a7a03bc6bf806704da368418986511bae1794334808905da09540ee923123010bb606c80dd05d919a6077806704da030434a87a10d9e485c6ce43b19ba6004c63a8ddd09d20e7c6ee8da11a7a195432985ed1bae152429485e5182908866dc801318ea08841cf83b08ba70a0c2f043d9896a145a1d8c41b06260f64176c6550c26181c28e85210a9a136c16482d4852f124c8ed42218442004c1cf8c74844334f46ee84e9062619546eb85490ba505b603f819d04de05b41c4822121da0bb46c48e111c0e019c1fd80f30bca0304349879f0dae004c64082970d7608cc6b342ed82da0e2411090ed04de067403f83b105da0b9c0098c6900ce36fa176c07f033a))))) (q (q (q (ReplayFast.packedGroup 6 0x52479e47fd83ea1ff2416c11f105948063ec81390f8547fe036806b1d1608e481e4ea180de01ac11b8ea0a3ef1cd43a74b598b722d6289dc45323ea44ec89951f5823e36da33dc67b043947ce30a861903d947be12a829d05b947b613d821ca3d304ac09291e389fa12228efc36f017e08728eec427166f2cdc39251db804200a40178035219e12328ecc5972061475e06d80cb039d1ad606580c90bc11a3619083ba80071a340ae80030022381a346c6b50d661b4c346924b000a023a0b0c4e902c1381e1358e06a3a3066c084813aa39f0c2c16d51c988d20cbc30d51c5803e04923bdc27304451b560d0813a8ba301a42c380830b5a07643bd82410daa47f437c9257051e17428e0c4d90a8a386486b51bb838a110c2a451b98ee21d124a8c11f12a11ed608f87b4a36f3d4c7ac849b1e6146ce036822b005a037a8d7c7930eb615c28d5c6510cb946a63128640a34b118c31d861aa343138c37845f78bee0aa28cfc5530ae1466627c8548a29f46643af85730bde17dc321914f055146663728799055217cc3215197835237ca833c3030512176a825c1f505521b94373875f0e6215cc2fa84749e23062c0c480550151367638f8760907318ec25748358aa636742d7482b8aa61d643b585ae9017171c2ac85ae8fe3170405182628f930d241ad80368f57021404482628f03419c83685ad20e90eb63ae878087530ea43f880850036022401682050b7e098a1d4c7ab10161fc43d980cf0186022c042807b0036022401682650b8216fc11487c921fe20ac41c883503ea412c81e8f111f6639ec1d683a90422083409a813101c600ec38a5191822a0aa2658ccb100ed3f7608a84749def137486c4ef39fba3bdc1e28ef29fbb0f1c1e48fdc9af30ccc6bc518b89b643628c4c43b0a99461e3988472a2f70214015801b010e04ac0c651758e6217ea1f6c4ff07d91ece3d982d2a2d7021400d8089005a08141325165810a0224131825f0b7e43ba8adc4df091145663af86e4a1eb021404490f4a293196c131511f810a021c88f42218c6e08828a0c4f509a635d21d5c5d50e9a48b21d3c3a707561c52898c5530ae5447e27c81c303151ece3d9808b138a0c2c03c861d223e13f432e87f1003600b487c85bf0409448e1d785aea23f0214015801b0112021c095818d0cb6098c3f8511b875e13b288cc4cb228544463179140a213114c2608474a2070ebc2da49c5810a00ac00d8087138a061a87cc0850112097a87bc65b031543d62dd8262a1df006c01682048cf318a415886450cf21e7286cc6330c9d434e13f81e3045507a60f481eb0c35432e30d81eb05c142f628287410ea214ba858c08104d648b2818c1db0455400629d851e9f3f100418e858706e93e6e7cd90bf0a5240ba7cdc5250a5640c20b4c1ad05b205a27cac1a901bd3e2e87086429f0f154c2ba4f43878e0f1476f4f3b9a6e16c279accc31e6a04fc0a68ff10b5a3f2279acf3b028e3cd42d68f429e773dc42d68f949c4b3b9c0a38ece9c4718cc26d8e1d859a193a70cc06f0961385607f80f71dc938461fb8cf906e5383627483b49c17016c0954e07811e48fc9254e03833604240ae4df9a4a6023a6f9c0890502037a6f4c2850451377e08281091da1377602f857f0409376e02f80369baf18e430d4dd38b82026c131437d84d60a441be924a85ff06b416c828105fd093616c824c9b970bc414e82da9b8313fc051818e86230b941884dbf897a45226dcc5510ae536de22984bd08e936be3b287589b571d6c2b9412f89ea1222094c12f003a04a26d2c3510921368614083069b3b15c46cdc75d0edd366607c80a89b2b1cac3ad85710bea11ca6c8c61f0cb9363631d84b89b1318ec1614d8586ae35fe231848c9af70d5c2484d798e5a11ca6bac463091535c61ae85809ad71d442964d6785020c126b0c6ff0e4535763c986448ea71d443a9872b0f2a11d42f886449aab048c2474d518ace159401b4d4d899211d423981150666063c1f881b3083e14c26a5c1c10376037a6a3c4df0a893516041807d1a6934f604180811a4534ee3208d378f2a1dba69ac423079d34ce0d983129a5b4944695cd290e850c460d983109a531e543224d238aa616d2690c45509e5347e14082d924453466033870d23ca46348f5800d0439345e04280f701bd345600e81fe9a2701640534d0b82b62cbc19081d09a0f016c1024d059a0e066c6824d079a0e3e6c0d190009a0f06840ce81a51f3d34160cf819d1fb13406901870699fb0dbc67ccdff00ed33ce0d580ff07811e3e032849d0f1e444409d4ceb8c3e0812673c26f24d9339627c818e99c313dc0b5801d014d336602680a699af17041f74c6d81ce011c6364cd38a7e1972668c03f00ed333e66783f9080642c2667d0bd07ee42ca666c56d0c35332627d8cc58c421972661ccc3027e05347f34cc39e76051c7c54cbf89fa197265dc4ff01510cae0d481c686530cac194861a9973020413a8664996329bc10e4cad8eea1d0c2764ca994de086a651c4170181327e2dc865c993706740ae4c91860a0c1c646c29d05c1322617a80de98e306c46384c8589aa118c3784c818a56109a63ec31906d931e600a836e98eb106c6284c7185124422636c3cb012131a627d848a98cb164c0604c618eae1a7433e925b00ee3176003836c98b3187432e4c55893a) (ReplayFast.packedGroup 6 0x20c03e876f0ee61d7438f8d4507a20f3c20f87dc8f7f1efc45e47dd8f7e22cc2a992670fb91efe32d92730f7e0cec0e1888709be1532424c7950c851eee3dd8849116649de0e19198a4eb076c1145273901216fc46447f7a4e616fc2de87f6a4e749cc42f85c10ffd49ce93985c110c234f42a9876f0eba499c3ea5273900234f42a9876f0eba499c3e05271853a0b02935c11f2211499e0fa8572a4cb196c244860b0c9d34ae69590c8a4c7135424452618bde16d2923c23b1b721d6c363524380620074102523f856e08b291ec1db045948e60758338a46b1864162467b86320dc219cc3390cf548c620d922b836214723bdc1d90ef504b602d812ca4470cec7c3521789ea122a908c62b0c4e311a5d7cdb90ae6154c5d7515d895645728ffc52b0859336607a8cd8a3f315ac01b51ed85c20c2247dc1e311f540fe11b903e9ac3104c28e4b6b91be07d447e4b4982ee05aa3f2c4f90fc9176e2ed8b3f097e2daa2edc4bd09862d222ecc5d901ba176a37fc3cb008e039c1fb83191ac231f438391e50dfe1c941a084cb084d35861e5804701ce130426283411ac2109a8d7c07f0212066c38a4bd7898213142638bd6a3370c641fb83cb008e31b43d2868b026e47941b64ff58c4a15448d786428fb31f643214f6b8b0e47b265dc0c5003232ec0524ebb89fe063a749c4fb091d397630185fd097133f60ba80a6993f1af410d48cba31a087229cc5390a31230e0ff8580916b492c36990b091630aac17f48938c320b22448c1c30f69222627b8c9e90ef185424748738e4e005a42ec4fb08c6123a009c50301ae034c037806b0052009430886070d322cbc8b084b9093a004c44448438f32191a411c6270c8920868cd8078901b09cc8fc47e58b7619723f0c0250032188409547df9d7e0f2471747db8c821f6633887908d931b94364823a8f9b185430484b48f8f15fc68347c38c6e3f1a3d4c1951fe910967e58143203d0cfe2e080a307e104663e6864d0232034c06280250032073c10984e302550ce600a800519f9085e2a8857082331f3426e8118842701ac90841198232084c3e6864d00da0afc17880d701a6147c7b58019004a04ac03587c7105a08dc723421389c61f3208cc7cd09c61f6408c88430b4e1f3432684dd0b52168c1ca92190fae1f9474984250842085c91187c30f522084109820f00d601847298e9f026e04cc19f83390e291f0e03581391ca5085e03592011ca5046642187d90b4e1f3425d806101da1f6c2d192190fae114c749880d008208dc3d387c30fbe1f8403b91330672085c33e87370cbe1cac08c8db68fcb208c3f247d790ee1f5a406c45308e61cbc394875f0e6a44cc41087c3103e08d46dc47db89ba1f323ecc7cd0c9a1f64036802500323ef409f812b1ebd1f66036806b1d151f4e10285bf0cb91f362d387d30f9a1f640368019004e081411b823920811f4e3ec8843083e01bc03587db074616a42d385a306661f943ef87e1084615443e9857106a21d843eb8731023e11ea3e6c7d900da01ac00c80271d923a44449880d0b4e081474282330f9920360358e5b004a00648a6880d24023f1c09587d7023e3912406c06d00d63a4400c80270b4e08141198e848fb320343ed84c51cba18cc3ec481d80da051c0a78fa2901b203440e864b242d20768a6881d116a168c75d884b2431203642180d3018a0064013880d0c6a073c2d4885d0b4e0814465889090bb107c037806b0746169c45888c3084621741a884cb10e5232e0fa80d3018a01ac11b8e4f039e0514734480da3fe168c40648239046085446551ff8b4e0064013820523fd489624d8fb0a3ff0b348ff503f847240fa425c6331f8d203642582151019488e40f8215117d40e692382929cbb1f6c72e84c51f8e1f62448c019004e08140129223243a40e40958fc7112213143ed81f51161488e036806b1d223f140a19018903b009400c881d1f8e04ac90ec06d00d64874728814d1e654876036806b028e050471d503980da01ac81c5209853607d42a88db90c5a465240ec5a711220064013820500da131440e87db116204e40fa8fb091230064013820500da01ac3ec889103ea40e673c81471f613f1e0378fad88c612d245ac5a31cba22d4265887790ee085440948b5903a085445a4e5d8fb6132c3eb489381ae034c319851e9087210c06b80d30a39210e90e920900de01b400c80270962210c4498e5d1fde420c7d682cb240208d491090629f5b482472e8fef1086224c06980c5039e050c81c4e5da412210c72e8fc71126034c06281cf029e3eb27e3c06d1cba3f1c421921d0596168c75dc4c51d27207445a82150fb539764219209028e224e037806b1d92397424d8eba9087482490e8e9300de12c442182cb102f1f6440b82150b46224a421d20900de12c44214e9380da01ac8418e93028e3f1a910c5a7040948769049216a433224c40b82150fb1485e06b80d3242e48740a392191fa1487606b80d32142486686c851ea42f035c069806b21b2147c75452159d4e051472952119e92484471e806b242704f472952119e9201ac7364f499e92050c0a48f369e933d24351c13f1f4904ee11186a30275483e72c813d1c85482e0a19026a413035c06984dd0a3e48227b5c06d00d6009400c8e931f8e04fc0958f6aa41319341cd909ea3ef47dc89952058286)) (q (ReplayFast.packedGroup 6 0x34ee27d8351024a123a222cd3b09fe028c2228d4d1ac2457c0c68e0b04cd3586018803304aa03745974d4d81b2036c8ce48d5850222860d683048ee71d046b547479c16457c0c644459a7611143a38b4b0e8e235411e92a511411d1e95388d5048e08f41d287470ee62fb46b0876f0f2a190c3128d4c9ac3202c6a6c59f17c91dce11e8bdf0aa6348c3b7875d24ce27ca3a3c0a3253e46d41d287731a9a1d1c6b0880b0b6a17bc94984c90b3e30b2949c0a309fe4ab26b0cc33023e4a4a6a6c0a3074a305c2648d610c8d1dce1d287730e8e16d42f792328ee7028c27f8c19182e154c26485b50ede1dcc3ca872d0eaa19042f88d4ca54f4a9c32884ff18b22fba450c3a511422d8a953c8d50ca213fc11e8c59254e30843a383a5189a202c2cf8c46a54f194427f8c59074a4a9c3a385b50aa6310a953c65109fe316461051bb85360aa246ad1bb16fa091c5f480a3183a235422a92a6a53f00a495548d591aa46d4618487988d200da222cd3b048e08f4952887922b64a7c22252b588821512956c455255948ce08f9232a53f2d2c1d288a18e8e16d42a98b74888b091c22288a0a2b711148ad843300522cba450c8ab22b62d8a43ccd3b048e1114450929f10f2456c5a2529f89fe4a7c22a91bb2563028c61892a789924a9c32351bb89fe194462c8c4a9143091c22288a122b62d726b0c793254e1db46b0474788aa028c27f83a50ede1dcc39687471a4205640c6811508f20ccc19f8409256146d627f808b038646ec0c5919902c646d2959c333233d111632880a309fe022c20a8b2f00520c8419f844501be19740b18605031606a416e52b1965e0634957c033004204aa956c6450f261cac3a084751a4204540ac818ca557035c59752a789fe1e4c3cd872b0eaa3532952c4ff254319446c8529f88824a7619f929b872a15128adc0a309fe022c2f6843307aa11148ad816301bd34ee69d89328fb3156431287d8a52b11e4943c7310ec149ee8dc84f2a33b095401a8b2e9a770e948ce927b250e256c30f8651130626144c090dd252a34ec94cc59f12f934ee3128d3b10154a5e2cf897aa52b13244b9529388aa132423a87310f36191a945c5f908e94a1e93d83a5047a4a1c4c0895b251625b422a89770aa616d43b7872d251b047c23a528b89ee12ec21d8544a50f26044ad8973130a13244bb85530b6a1dbc3ca8646a50b1e4c32351c9a3922cba93dd19d0b4e49ea3bfc76d0efe179a93dc3a51302168c93d52838aa6499a93fc1f51b7149ee4bb898312fa154c405876f0eba499c4785279840a099a939c037054a48fe235861aa40f1154690913f08e547766ca8792a34b017c102519d87ae2512844c0f32545421e2a982528e9f1cfc3a7459d804208121ebc247011610cc59780290066008419090872112099c8ad83d704921674102515b8ca219741f88605088a322416e508988661944045809b07be037c32e82f50c0a0b72843c2d902d6069c18944338866411620a85eca00307d48a74f93804e035412a4f2b81b2073a789c5c717c93c3e06a80369d2f10ec27285449c230d4c2c04e0786c237be0fe8580909321243b74d618bea16d2697c1e304fe0952693c3870b3616aa2cec5ed050616742f04d259e9a3e342948f929a3b004c32e4d1b81da47722e8c26b0ba1000e13780029973067465c488d81ca2232670c415165d30560728e0691b303b4708478f83461e3a177c27505dd22961fd869a8ce703b433947a181d61e8244bc61705b91a8e0d38b48808b0114048419f82921a8a0b0c19f02c1212e31091a4908b06ac800484189f23382402c5c51bdd1ffe27a915a8ff7079491f47f7835e358219fc4ff067d1df6071877c8f8301fc0418d27223a34940408d1d24aa346c9458d2f0c1e181c422466d8ca205bc019919d01b62cbc0d680788027194401380d504aa009406991610cda01ac34c8689021201bc36b802901ae2cbc36c83fd00da1b0c13680130fc61484249819b00f2481c8bf8c1506110f4626b884a816f06bc41f40b58b7616e405a80cb0ffd02d62dc815a815b0f44041807d0ff6210444b88a51e561f04402807d0102020c78e87f7015a000405b80b50b7e09644628f131a7a07d414987730db61b7c38f86810e4e0f3c03b842d1c5a14941d08f288f83225c452807d010616ec2db87c104023c4a3e0c5b70b761f02452c3d1114a20142db83d1114a225c3fb83c300fa020446c815b01ba093c01a83be91b308043e08f0e9167161c19c489787a21fec44b884110121fdc32d86570ca602b400080b7016a020c03e80810b7e16ec5c9825b118a42248228d3d03ea1dcc149871f0db61b7c1e786810e4e01dc2168e970a4a0e84843489787a21fdc1e188970196056a44bc7f7078622943ffc89701511f063e081f50ffd22962dd88d8912f00841df48478cb6351a3fdc3d10a061fea422c5870b36233a3fdc84100fe020c42288050b6e1ffc69e87730e8e13c43fd484580fe020c2df85bb118a34f43b9874709e22292420c8d10b7620023eec4230a591efe04188972192228a1e8c3d111ad19de935867721a91eee40085bf11810f463fb808300fa20242df88b30ee61c7c6a283d1079e107c3ee87bb06761efc32d88471a8e21023eec8090b7e22cc3b9874700fe020c28187dd09e22112459cd3d11911f763fb88090b7e) (ReplayFast.packedGroup 6 0x43868708646a687076445ac26b11691f6e31487daa6831904870d0e122614cfe2dc8444a5bf1cd43c852718c5e04e493845fb8c5e0a6c2fd5271a5be13ba7c3d2871f0d230e14e88c324e129de53b8a82a60300c498046fd8dfa30ca969c5a90b8529de08d8a8d0236297c53b8a950aa64b4c30e8a3705364cfc2d48a950aa6170c8d5934109fa047c536533f89fe4cfc9a0d2d1133a0aa48ac9266a67f045408f8a6d09ae35d253bc11b151a29f428b8a5f023629dc96992d904024b447dd4a778a0a29da99ec4bd224d4cee27e92f2a673307c9288c0ca66f154c2d850cb8ca2432c19753358ab218b42e39333842a162a96fd2df094145de2179176a66346e42d7532f806a11b296ac479250e467a1e6c3af0799481e1d7833b249a481c39781590ee24b541704ef7859a3bda39cc45b0e714cae328832f05c200c499547398a0a1ce4928532d86520302995c03508da07a2994d2870aed4c9e25984b5082e1472992c18903164c8e02a812a9a5b189c69643cf8a520f3a424c6251092202a8fbd1f70a59432696f90c8a643104c0ad531f88d2186a98ec40902b54c6e1d2833307cd4bb639f84eea4c3007c018812aa233116c28291329b4349445cc8f3b178d34a647d8a6585720b6a403c3af10151d161708da105b9046e2d3811a8dfb171c61646d188260eea359c15925d919ae08f911882372a6408d8a7c8b6f075c33386d12495046e97585b702362a0a32fc65f0dfa0d0a08dc4c908aa297c3a28a65152a0ebc4038a37053618a469486450f261cac3c4847308ea157c2b088090e860cf408d866b24c213b4359850702b9498622a90db15291d1626484552586372c0ac823d152a29941d790db0e861d14694877124c116de2db8a6ca63306240c680f701513cee22a90da9baf187c2b18dd686c33cec321409f89fe16f4010809f06c246d298bc4cf17b14c5615182daa6270a6c31482aea273033489c4023810e008c9835311a5420b6a125c02703da092c06f530f810e00b4197530d8c521894575530b8ab2171c2d8474f8a5a1d3c2785309a39e063a983c2dd05be02249504a75898a29d2982c08701120b7a981c0c3019a073c4e2530182ca0cba97fc0cb0a314a8615182a5006d498e0c4818d01ee073a8dad1b507dd0cc619880368ee7118c27e92628b6f2a0c1ab92a1260229f427e85b70976122423184c514ed16de27e85b7152a2a6454b8a6525e6108c1d7877314ed16de27e86510b6e4bfa980d2a109fa19442de92ff98b22a62950c357152a13f426792a125d62a5c53e8a6508460ebc3b992fd14ed1dce282877321914bf62319262a5f706fc18952f985e24bde14e82c8a5eb056486d52f388c6135c24452a189fa16dc950513981b206c489c52f182b213ca977c635053a0b6c47d82c8a5db06cc0c452eb8c3e1944974c5bd21c91ce63a1873922654b8e19083bea5bf1ce43a152dd82b24b0a05ad2e3016a056c20a8409256102d605a8a94a56f194496f40b58b5202d24c9c1f5132502d6971815b082a102495880b51531266e0fa899a918723ec16d43df8c2a182c96e432f85c20b74140824e816b02d419792e1077e00d40ad80dd08121054958824f1b960f7c9588a8d0aa64ac495b432fa5c60efc197832d016a188446185530ca24ba431186290c360a7455952e984a62742461d2e3077e02d4310894509fa230c973c5bb23554b9683782371d49230e4618a56a5c702d4970c5b9253d4b7e14e884aa5bb089c2cd52dba1c2190295bca370c52094c4ce4847888e211a956c6370c35230e2db88c2a2b71874328829d0c6a186a1efc5b725ad02d695680b5256d0f5e06f824f05ea0b6a05ac3d7016a29b21ebc5b922b60f5c1ef515b8b72456a95bc0b502b6102420a8a6d256316ec2f652ad816a2d2a7c5cf8b233d34ae2618d2aa30f461c3b0529d89f205ac170498b88a62fc23cac1f51315026627f809888830cec90340b5888216ec2dc80b502b610243ca40b58b5211042dd80b50b72196c1d2815b01ba0efc01a824f14be372c53e8a831532241c2648a370c524ab2220c5a908824ac494e898124ee2df2958c441152a110496b92b7183a312c22a92b0888b194487244418b52111494e84410f294a7620492da8f2b241c8cc81c314bd110622292d709ee110494e92b6888b169422287948fb70a6c3ed50e7867636523caca7d1532115488e83a525ba2a0c264890721ce13fc8d585fd25be1d0c3ca91a90b422a3a96fd0c9097229da96eca8d15062994264833b258f4b1c3978472888b4114222815aa2b71fc4123915a888b4adc22287f0a5b711040ad52d9946e04e453b4f5d9e9e3d742c38f52a56b13dc95a52d7a08a056a96ac23d1a454afe95f8760a5a70a746e582f10c6a0b2c47d82c0a5a307d44ce52cf8eca1e42966c5510c4a438a965c29b0c5a19c2964c63905894b1e3af919ea58b12fc2648bf4918700d401088c2a5870a7417882dc91870cbc19088c2a583015c05340f981f2029a95fc73108f541162049044a57b10241dd52bb83ea238a95ccc25097a2ff2893c33b224d4ade22283df8ca20984131843307be2e4c597860500660b84955c2db035a05aa953c59f119d4a961968111221e2cba1eac4fb07aa10242448465165d4a7e27d92938c4246aa8dacb2f08120fc28cec033165d35ae3b7875d233d))) (q (q (ReplayFast.packedGroup 6 0xfba648cf871ffd10e604380850186033421c4023810e022406680cf1922008a001c0e500053c3e0678f0e99cb070c672536588aa11e29b1c46722bd4d860648f2aa6bf069c8af535b831e062c0858e0aa6ab056c03c531f806e059498352118c764c7a1f0d21107c1484e2678b8694eb29d45404f499e9239b49098e3ca6a71944125534d83520c140e75349810e022417052ef81164bba995c1b105b9492632e924903151d1e6a68d610e8d4c060d6915e9a2b00c468a4ebb85e20b4a5f8cbf11d76301a87ec0130316063c0439193021643f402e807925df0c8401b4f4d877e159419085809c8b4b4c7a68e4502863cfa969ce751cb605247d54e75827a04fc73a52b3a5860b4a91fc28104a947262d68240a32700d4018915f2326036c8c4cb2f00f1457619683baa27f3a9c11b9070a273031c9ad4f7d850a08aa5e5c2890bc1262e9ab898b17952fae5f58f7ca13718e47c3861a9c47388c73d823720790c1606480c706093ffe31d923e9f0f0a7c15080369e4b0a1c11544738be211ca756cba9075e305a711c23904663a2a70ec8bb1156141444e4e03910a12f444e4c8989fa433c01b81210915302e05183ec97d73f5c09f8eac90e701740954847821a043c30d474583520c1235bc4ff19ad1a8616b82c08873073c0c343e58c9a423a1f0c62518090a961798c88849713e432e41c1803200a4035806f06ca0e8a0ddc11b09f2010c25d8a5f03864622082cbeb0982302a021c651023613e40e086210086197408285c309be046c0e184f90175041608d84df0ca2046c27c86210cba070c2a6854707c20f9489f84890316118c71140438382092c021811b09f2186489c8489091618fc14e82d10546048c1a882a50ca20d1c88783bb213604142f18447017642740b9817f07ea3ffc7928fcf1c06039c1e386b70e4e10a2082c62109f21a82021d1390382188408d92d30ca213e432e824b00863e1c21c81bb108e111c29084170c8e1e4c3ad92b323921242021d1390382046c969824b09f24bbc08d8621267e194427c865d0bc64c0431f8523087206ec70e82d10e8a485c2488f79108e111c7e7817508ca45741ac81050a4242740328f25077e443c84983f300fa039c021909b03a60c74439842ca61f2abc09c8b529f0f188408d84f92282118c31d8f86a5674acc52c52efa282387405d52d38382188408d84f90ca21a8489c81c10236481e27c835108761bc4248846509f215342a2817f22160fa289cc1c109be046a865c23d22713e1e90390ca849729742d4824a8873046c27c85470a9a44fc21c85208497092c52e4e2389f24cac7114e1d837605cc3a2424b9f0e092c306829d1c39092e08d84f90ca231642e18f870382092c9a492ef05fa4c3c08d84f90ca231642e192ef05fa18d431092d326a54d2608d84f90ca24d5462c530fa656151a969c3511d2e10ec248915d239349141d1424b823613e43288c590b863e1c0e08621049647248a092f302e60f842a651c98236070427c865118b23e1c2e186210496388c0b18521086247242a65139874a16d2125c11b09f219443a291390376092a938c2d70589481e0b980ba9c4713e471181730a8d47260b98da4a333011c60a4fdd8aa616ba7c3c11b0382138452e4ebb875e2e5a711c49107c215120e0ca9514be0704549855326992a4e08d8a7b838629ae1788312888704e47e7424b9c46062a0e0c1c10c0a110c75d933f14d62a4c53d8f871336092a7c3c33b17753aee0e084430c0a046c27c86510d42046c27c8fdd14ba070c26c91889c4713e432e83e52331110e22192709af3070c6bc4443823613e49af84429af313e49ae444382360a7430684e51c3907060e0927108862a4a529c4d90175110e0e09271088629ec9038a628d43170c32e4443a5a607066bc81c114ba046c21d811b07af070c27c86a084973e1c92641c1a6024c3c08d84f90ca2316426d81c10386151c2a6851308860f9475d812b003e00641eb82f3062507065278e2314b2046c8c582010c66136c30e843b023613e4328854d0a8a07040dd85132392092c0ba83e90666467c3b08731249a294a125d30f05ba0cbc17082b903d6092a711ce23023535e66bc92712692312c610920717754d266bc92d394d649c6969811a9af335e47ee513f82c644e27eeca5d0236070c27c8c0f17de3084229843b24ee140c7ee8af12586056489f926a9fbb114c317813924e212840ac873703121cac7ee4d79823613e49af8d78a6571484218854c9af335e452c513fa27e13ba6bcc11b26c2293c995863508aa13e421d8e9726ba140c0d587450a4205640ba841309de0fa46bc8742a657046c9b08a4f08aa1874995816309f210ec74b935d0a4205d42099349258d4d8608d84f914a64d7e0e1935d89ca46229adc0cb0a414d668ca8db8a5a713e432892d318b14d5e22a845b178946e627e848a97eb131c5fa4a77a372436a08dca7702362a325dfc4c3177d4d369a68a6c89e316bc8dc84f0a6ab32142e151f98c6e186c2b4c56923f129de53b8a828bb7176c5a6534f8696123a53bca77099e2a549a78a76a6a7122c0b990ca9087210c2b94d2d898634b29a8c4d51ae94d3e96890e0a69b29f422a87db146d29de53b8a98a69749042134779875e1de29a4c33307d14d1e943924c90871d7c4215345a1ce1e4a6b5cd6b266d) (ReplayFast.packedGroup 6 0xdbc9fd93f6a7fb03cc13d823711650f061fe83f71dc63b9404583c0996300040068cb0a7f7065476753f9992a324c32e47f78bca03cc1fb93f906de4794392842d0a461fdc768819b1d9d4fe618b910aa7ef09c42f2800f01e60fdc0348d58a7eb1b4477453f38b0e0c642028374a7e3075c92544a98a56149480744a58952129430d44ad895612b48ab5025a04a39b40a38fa49e5f051c0a6814f1e5d4fbe31d84b29d3f047c47c4425884a3a7a9f6cf431f054fae9f58f8907923b929f5c3cb078a3b8a821c26b04de410a59bc0ed166e30929c0cc77064231fa2ccc4190b310a5e30f82968b334d742cc8035018147fe1fb91fe98b7017c1b2432180b2187c310832087bb1c8c0af83b686430c841ee4c25878a4e0253fc61f0c3a29fc62d84bf184a07d45064a7f8c3e187431084bd098629fa9f4c61d059e31ba920d2410851362616b8d88a7cf187416b8c6e835b0b840d682daa2d7047c4a9488f88c64ab2438c5bb22d521b643684bf0992223a436c86d098621c29f2c4230a614f8e22984bf08e94f862de93e0933f0214043899e8177137c05d53e189f60d741f7533186ae4bf26bdc4f509be35ea90bc4df242d13b61d7933109d94f7e30c9348a1cb170487253dd807622329edc0c3003643fa646c089010e32329d2c46309a612d2364c6c9055136962718da4a5b74b6c8cf4d918b7e36426f7c5bf06c637ba6cec61f19d316fc8d54c9d8676467a10fc1d5046a087a53fcbdd03ea27c24c6c97703ea23c24acc99314fd0f4e1e98d9d0aed1bce30f8621131a07d453342e98282052c67482e9099a133c0a6814b022a195c37987050d76256462d8c9d04ce187c5b54c9d8e0a18740e193db05ae329c1cf838f1b861bfc6de4c5b8c3e18845e781f513d1256607d8c9d18b51bce0a6814118ad0ba60a6814b0282045430f861d0c42256408f89f117ba07d408e93df0de606fc1748c5b18ee318c100805f040a00d40ee87f106c9316e87f86bb00a6357a379c65927ba063a174c6210c3a187c5ee89f103ea32746378c6305a60c2c1558c7305d205d492c8c5b274a31aa174c26f189e039404786870de60ba264ec7050d7632741cf838f1ad21bfc6b153df8c3a0b5c67b4959823e25629edc61d27be0b5c9ed53df838633949eec70518bd4f6e6dd839918dd4f661c38544a7af0a9c96653d58386151a8cad1950ae1232e38681d504da232a9e9c1d527a309b410e53cf8136099a1eec3dd06c94f360ee9218a79706c42a351c18a2647025e8c4cf17a1256630e862112b14f2608f8958a4f718e416444f189e20ebc2d985f524f513c61d784f0a66718b499943618ab2171c1b04cbf8c4232fa856c32d165d0f961f290ac9b2b36546ae53c784920b829e2c17714d54f0e07d81c8a78313ec1ae84889923324401b532b835e4caa9dfc06300ca01a472b53bd8336064c72653bb83b6341a9dcc6270a0a44aa9dbc4f902d54dce27e9372a76b46241908078a767017424453b188b6446a9d7c6290c854eb627e848ea757022414191709167101445953a981c601da9d3c28304a94e9611e815905be2c329d1c4fb0921485614485dc9f9f48540a781431f9d34b69d1814f1a594e8e74281451c9d4e86117822b057a455a9cfc03102494e764238124a72f44346834cc589ea33129b4c4f526d1081e2bf82069ccf4e5c73381431f394e6e3368688a7330c741fe836ea72f053c0a28e4a86fb075c1be539587261532381c7030d214e4e0f1827f04514e46027812aa71f03ec0e7538d88220c9c06047a3801e00543d1538b86421b42296c40707f614b22ebc4070bad4e26032806705654e1e2dd8260a70b0a1c11753838e5649aa81cc0eb207201da9c0c3f50851081e02f8206a6ff13d42238d46875b179c1d68570a6eb13ec1f85373a19e122291cc46b09691dc62a9875f0ee24dcc2b9477f8efe16ba90cc05f25dd482e1369238a2a71d6c395857722670a9c23c4c9980c6326286ad15704591b7e079829308521c9c36f507b8ff603049968035057a08b270ec40318f938661fb849b18f90f0607e806b03620f02701c3fd063a0db262ac1a318a934b60a18fb8919b03ac03b489d8c92233444e8d2d0c7e20ee03682d710760b4a696c0d701a6147c69681391c3a3f42696c85100da209c41dd2f91075233646d8e1d0231086610c858a91573f449058ea88c93214445d8e190c92233444e88ab08b64354696879102b21cd48998827258620ea466ce191c3919269ba88db1c3222ec08c86490c6a209c318806d004a00644668869243204ac265811f1ed12336036907b1c0623348a987e8a6eb3864037806d11b6046431a8631104e138c44e907b119a1fa410a93751f8941ee037806d093a126446687e9042a41ea9bec2ab05a538669be80d701a6135428e8e18a6fb18cc46d88850c464dee91988aa9f8f13547e3537980da185c30482c4a6ef137470c5375892e3f029b9d33703de4dc611e826090ef16fc43b8580a6df18e42cd535d8b323c9274bc4f71d2d0bbe0ce82ee8d6f028c35b519b89ee4d72703c5c11c0d35c62de8d70808b039402251938ca2464a673c06523350e9e04183a687d7065c67343e987d6196c1f4536d80a2452a9b5c75b0aed4da626f8546a0670f14819517181fe45c29b3cf791d4e04fc7e74fff812e099a1f7c0850116)) (q (ReplayFast.packedGroup 6 0x66c916941d0b0600543478ee8802b3dac76e802b0f1e00940c8941d002a037c1c68ee11d9e05841fb83c1193505867b58edd00561e3c0128191283a005406f8159006600740b082ab06124a8489c416180fe058476b8ecf033650749168583071a3b84176810323a612dc24d823721623b9a7b5c1611dae3b3c1568f6a802b00547758ecf033601fc1c68ee100ca0bb41f9841508361a747718ee924b65002916c0151dd63b3c0cd807f071a3b8403282ed283a49b434e925b245a105420d8ee31dd2500618e849d06d948b60c880151dd61e3c0158025245949b63c780151dd60094015819107e648b635a80de9ed71e3ca0e926d071a3b847678025005606441f983f701be3b9407e8c9b9c2a389c63cc1431da51e3ea0e80151dd60e34770803301ba0a2476e84ad19350056a0e838d1dc210140b08ed70b0e3b3c0cd807f00ca0bb4916869d231a496c3c793ff1ed6005409c83748f1f0e3477084051d9e066c176807f00ca1a7492d922d231a058476b858704450f76916869d231a496c111cc79044508c61c68ee11d9e040c012802b032203849ae80df1dca10342048ee90f1e3b8a0b0d41d02b2058411883dd050a326c76e43dd82c20f72118c38d1dc20094015803103220fcc20284031dd63ba4143823101be0a8489cc11308d644e20b0c03102c20a14a00822882c350742c18edd0b2a3bac0b0838d1dc21014936cecf00fe066c176806524d9326e767807f0336040c176806524ae469c64d4161871a3b8477584051d9e066c03f806505da040c019803103220aaca0e822924ae1a7406e91a724b62cbc771831d02c20dd46f18ee89e870fec2c98eea99c3338403b4d1b846e50b4670c00504350e36767838d283e389a1c6c2ff071a50a4769470ba3a60aac11644ad87fa2cbc77144a599c23b8a1eec03104550bb61ee8269006208a41ee82ed1dd609f438542ed87ba09a401882ec87bb09b476b43b7876e325464984ad1dd207940f384a51dce149477581e31db20e0c76f911d07f6107c77193eb285616b418d83dc876f00d4060938d28160fcc20b8ee31dd63ba41db8ed703c63b642d6838b071e0e0c7738e271dbe3d0c292831b07ba1e7a1dbc4171dd20fcc1c5838f07063b9c7138edf1e86149418d80410f3e346c391823502be3b541db81dd0b5a3b62a17c3fb04fa47aaa16c237119950ae9ae841f1dc64fac1fa84268a373b7c28d8ee2a39309dc8e45429828a3b9aa0fc38b1c494d7607680f126b906460c88ee1283e0e3c713541f9c4a507c0c8c1911d9d42c61d08e268323064476981431c4e50a48584191a84a3b941fb81911dae0bfc0d381ab0352389c7688ee91dba03b424e8242a853509477283f703223b5c24d81451da60bfc0d381a91c4e3b4476e80ed04855096a12839f1c4d509e1c38ee0a84b0e6c7125423a82e3b4aa0ec0ef01d64d7676982ff1c4d06460c88ddfa8423b3a385d4011db90b8e2cb822a83230b8c77581911c4d0b8e38580c7003e43fc17194171c4d0b8e0ed81e303ca377c76981a703520b8c12f89889bbf3b3c06c942305565084713819102863bac769941d034e06ac0ed90311bbe3ba49ae85831dc2315424e84030d4e496c1b95423818e0364114801f03b643fca0e8e26a8430bfc769926f828a42c2385c0d905d9143e24b8e1d0a1e1d2c38541919c4a505c769926f034e06ac0d48ecf1da23ba476e81911dae03ac121849d283f0e2c770526f9c4a10141fd8ee105df0e14772419182863b4c712806501d606a476e827d03563ba420381a71da201fc0c880d90d4a1a7493786f9283e17542c1822f21a60aac1778ed8a83f17941cd8ee4a83b08e476a400f801e3b641ba858321a5506e9c980811db150661558228a817106406051ff87ea0c6c1db511785fe3b4c07883a107323b9c76f940b0bca47fa17fc38f1dc20bfc767413b8b0609fc76c806504ea47942cb83731dc100460d08065055a04ec8f591d314f20044111413b8016003409d474d8bca03cc134828505023b5c76c93fb27fe3b5440691170e9942262f2908894df29bc03b541782863b3a44ad1a3280222544018ee10b060dcaa0ac1e904a9504e16c8d2ea8233b6c91b8ed4a81f065c137875684eb020413a91eaa81b103c29c4ddb864a376aa05c72523ca3864767540584da03cc20d84151dd23b8c04183f700d250148f291eb2813068c767540781e608e401f80770d061b7433e91a327ea3bac20d84151dd23b8c7019403893a3b3a9fac23901e609c42f282928fef1fdc21653f181f638547138239235f00fc3bb43c188060f0477442ffa7ea3b5c136806907420e647738edf06323b6c35d91011daa00e41cf81d504663b941fb80f31c3246bc383870d1da247f48c6821b05560ab476e93f106160bfc76c53f5a7ea3bac14385950456007c88053f581f643fc1cc8edf2806101401083a11dce0e7c63e8ee523ca17940798725085210b41e193eb0a4a4fd2a02ce0328073b3c24d90b187423b9a3bbc0ed00ed1d3611982928e234fec76b80f30e221c843bb91e50e9a1014034842d0fee160c86990311db20a148588edd27ef068476747f7880a1e14954837327ee3b8c28587f71dd142b620990aca8030ae476d53ff846608dc76a8e2727f60e7c77253fb8b0e101407985e527fa389c1d086bb1dce3b4c8ff872523ca) (q (ReplayFast.packedGroup 6 0x44476f82ef04723b548ec903103233b842c182308277385463c41119d9e06846ef8e270022038406280c3001e32546498edb056e0af40888ed5007e08e464c411183b6376a05ec2ab1d9e3b740d0801101c2377c7138e2502863b4c70a8237017a3b7c1c08ee1076e00040068ca9285902f602082ef193219f400691ad0435021e00880e11bbe389c03194251dca31840008776802304ec7708011010e105ca048ee8810f004405e8ee502763b8403781111dae377c71381911d9e06840cd81a31dba3b447748df3010e31c476c8eeb0bca09a43d04011817a3b94008813b1dc201bc0888ed704da377c7138237283a064419c8ed907ba3b7c02082ef193219f4041800d235a3b8c10d84111be60f6a1eec13b07063b8219cc01102223b5c1368ddf1c4e5074031808123d6377c71381111dae08dc05e8ee50d020bbc76f813b1dc20e0471242ef80821dda05ec13b284d00466ef8e271c4a04ec77080111dd20fe4177401182763b841c084a71dbe0bbc6ef8e27008202f409d8ee102223b5c11b83f50eee3b8c33e8011271909a609a8ece82c304dc767413b84460d9c0888ed704da377c7138237283a06449fe816107ee3bac19c858302763b64044828301be3b3c13487a7076f018c8f58c9918c229e40028139043509a60d082691db904ee0888ed71bbe389c11b826d07ee507419c858327fa3bac1b3816102762f2c76e4269801e064464a8c930336068c0ca8ed11dd23b4c63a85e91692197209dc1111dae076404083f71bbe389c1368237283a018c9fb91eb14f20edc10d411182760a1c77594251dca09fc76c8081050a3b7413480cf283a377c71381d71daa04441fd941d1bbe389c1ee81db00da377c713800f0072010401b8edf06920812088c38d1dc2129476f8ddf1c4e04ec1438eeb284a3b941fd80dd00c60d9c18c83a3282e3b4c767811123ca0db4249849d108a3ba20ebc03f0472075c03b867d0cc2492a252cddf1c4e08e476a81db1bb90f769fb8c98827704ec111d4251dc904ee6ef8e2702763b841fb82230b06165477582710bca0f7425282391daa1c442ea44a5a83a377c7138777000e1c3c3c243dd8bca0fdc6ef8e27283a19f434291a30e4e1fda111c13b1dc2377c713819120623b5401f82390eee1a0c36e93f50456088c8d9429384d60a4a09dc5970276165c0c8841923650f6e1db8edc8783010459b43b7855a3b3a0fcc23503aa00fc3bb81f90d721a0a10fc21f06d300fc53742ffa2ae08aa176c05321fd0a0613891ea84630fdc57f41619dc23b5c0b08ed504623bac9fe91171c4d0586136806926ba0fcc9fd8eeb082a106c7718ee901060c740b04231a80a501c71342239dd61054771841b1dd20c74041806926ba0fcc0f18ed904d60586a0491eb23ca500c1b6413b876e0b8a088d35d050a09fc1438edd1db23bac0d08081285d005624d8ece802308dc136941d00c6160c6588f430ead003e019838d1dc2003c1f984ac801f003c0b08ed2801f088c008813b1dd60f040078ee90462044400a8ed7071a3b84767806505da0bfc7138c6105021c3492d918d0d0a04d468d4281871a3b8400a8ed702763bac0078ee904460bfc713920b0b063b3c17680650222004411883c118c2068476e8c750bd2106c0198e0306da3b8c18c83bb1dbe0f6c9fc4223802a3b5c107c1611da60bfc11b8e2682c33b3c0a1926f1c4d04ee1c68ee1002a3b5c2c3800f1dd2004411881111d9e0bb4012802b27fe05840ca8ed305fe33cc1078e268023044400a8ed7071a3b8476782ed283a04ec775858700223b741408ed927fe1d344068ee50d8a496c7cf93f30a3504ee08880151dae3b3c176810305120a0c76e8ed903420ab48664111801e3ba41c68ee11d9e0644249849b1dce04449ae82311dca037429c4111871a3b84767849b1dce124c00a8ed7001e3ba4012802b0222065476982ff06ea389c775813b19e6083e9fe8ee48277037442241119d9e04e409d8edd071a3b84767849b1dce124c0078ee9004a00ac0c881111dd650341ba8c710742040209dc38d1dc23b3c24d8ee7002a3b5c03282ed055a044477583c123d6495c3408a7902760da41078ce12161083e00a8ed71d9e0194081820f0cc601cc858413b9d9e0bb403291eb14f2479400a8ed7071a088c7704111802a3b5c1c68ee11d9e0194176858707ba003c77480330106442c7714015802a04440078ee9283a3b3c1428edd034203740c88de3027504460078ee9002a09fc76c808105da507476782851dba068406e8103006206446f1870a802b0054768811100660074012802b0062325464982290456164484d43758836211213ac413220908c6012802b032203849ae80df081a3b92007c03106ea3b5c007828528320dd476b800f050a3b3c0d1838d1dc2127400a8ed105da040c11891d30102504c76c4231806208c42c1822a801f3b741c68ee102063b3c2528c550d4e496c8ea83751dae068c24e806505da50748e98275001d12961ba8ed7283a0aac76781a3071a3b8424e8031045a04ec11443c180660f021bacecf06ea50847134375a83a3b3c0d1838d1dc212741768033046e05842c38eeb06ea0f0604184a486eb3b3c17681a31db60e34770849d0206474c0a18e2505560ab47698edd06164a020b0cd190f460dd200ac38d1dc23b3c03282ed00fe) (ReplayFast.packedGroup 6 0x90a71fce3f028e3ce271ac1451c693b9e869825e9dcb047c4ad4ee380560492770c223050a365276fc0eb06f93b760ce819b1fad3b6e231812e9db3185c17f4ed7899a484a76ac0e50f493b4e30686050c261864a0a449f8c4e116c282864125be127a5acc62116b13b463178af09d9f189c5f944a78542129a447c621111d3b3632890fc837715bc0dd40438ade010a757c4df240d000e0ce80029ceb0f148ff4c7589ea31d228fc4f70a3d39ae1fb8c7c9c63095c8a34e2789f64d3a6d2c4fb1b49389601d93a89c3b125c70e4d8589aa3612011c02f00450f8631f83e09c2b16ec13345d582fe17522fbc1730bed3836035936c87d703bc1f54df38fc234722e8c4050ba116e60a08e748047006c01144338b7210ca6f1c201040a07748a44ddf81ee344a67ec0f719f9376e02d914a82f706bc085817b02d536563059234875706941d54d4789ea13842a24569824604842b44d1b850a08ba68cc33b0992365267cd1dd0c8d33862a8933d250e1292658c5bb197d32a608d84458b82111232fd41504bd15762a8855d0cbd326e2b785aa904744a44114c9583ba4e9a649c5bb090a099a126c1ab049931e605b84b4844f089c0f64c7589c2122a638c4f9227931861bd863708c612ba62ec4f927a9315627a8d46981717048d54133826e04cc38a4bf78aa24cca221c4c708852f5e19d9127250e15c25e8cc47189a171c6254bbd8c6e12d25a4c44709cd2cde2668bc695ff13ec24446658102199257bc563255929de117828505b50bfe16182c5050a0bfa537d01114db3ef40a18e8a94a70ebc53b85ae916315442524895899629b243cc6e9055121161b384b48fef0fdc2144703808e0d0438180908f8b047c53347a789864d023d1c4c31045121610082050b764972198c123090a0cc23c7c4530c4e45423c2c41b17951dde0a181451c611d360d8874d2462106c2908a5324291d3627c92308e230e342b6913523891c3e75883c71d5d1c2e7798fda815703dc05546d587724af41d146b987fe3832353c05b00ae06320e6ccf91c05030e06180cd03991a6e19d92d48d1f043c43c4661821605aa07cc05501f117de08585e9834e05aa2eac0f70a730154053451f8bfa181c87d451b8a3608e41198e6a8a3739a411b9002896f108c2f344ad8eb61b8c2fb8572894f372c17890d30591129619d857087bb0d7c74943db83ea28121dbcc170c4a306c3148ad50c4e2fcc50283db099a2f348a08115076e400460c43b78ac60eda1edca050c4a306c3148ad50c4e2fcc2f786470f261d6c39592671832158c1db8bcd023e0ef62f88474876f4adc58d43b38b82099a1d6c8fb24f50e36019802102490dd608f895685c72f5c17184cd099e2ef219cc4cd17a10b8e5eb82e317ed074621d81d085c72f5c2658bc4857b3f347bb813f1d490ab62828c0c8503069c9e14275835e457a134d36704d23cdc0a68e5284d3051c0a08e3c849b444c28f42238c161864161421b9fe63b3409f8f96841f18d416141918aa20eb20b4cfcf204905861a893a2827716fc2c04111897e449a05fc1b10a3d02f63288cbe810f1704605401587f206943ab401185123e52007c1291e9100360778280801713a41d94005a23a0fa2000cddf00020044a128100800300041378edd04d63b641388eeb04da3b5c05f8ecf071a3b84002867d112a124c00a849d1dce0dd47744005802200041378edd04da3b5c9f8941080030004002838d1dc1001676780111bbe0fdc64d4001800a3b5c0008ecf1bbe389c0a18edb1da60ae457b40059d9e001476a81d5041e003433e91ad04363b6c000801101c2377c7138063028609a476987570616002a006c0051daa377c713803f041e088a002c20f1d9e00440628ddf1c4e003c0a18ed31c2a003433e82ef1dbe00143628a7924b6021c04080831db24f3477140879bbe389c0088ecf02863b4c70a82ef1dbe3894070806323d605841c08ee118ba1dda002c20f00223b3c6ef8e2702863b4c70a800d0cfa0bbc76f80051c4a086c1348139010e0e0477040059bbe389c0028776801b00046ef8e271d9e3b6c0a18ed30616083c00880e100c6003c64a8c93235a002c3ab82690336086c1de8ed103a63b640b4824d02ee096432e400b810201fc0068ed91da222c410d4001802203846ef8e2700c63b3c76e81a1001647ac53c87570cfa000476b82ad1a3500060008ddf1c4e02f401f8ed503b600440648228817b00047678edd0342377c71380630022038400587570cfa032493a82bd1da9002e0008edd1d9e004406480c5001e0204041800d1db23b8c0058ed503ba486476f8111017a19f48d6813b24ea3b5a09dc2ad0435044600880c91bbe389c11b82291dad02f60088ddf1c4e0bbc70a9422801700047678edd1bbe389c11c800b1dae0ab43e2400ba83600067678edd0022377c71380bd1dae04440c88edf0276003c0408ed903c6020c7718011018a486476a800b00020aac7678ddf1c4e107c0808e25057a19f434f86d509260e047708c551dd214ec13a42bd9bbe389c11c82238022038403b41918222020c77180811db23b3c0088ddf1c4e04ec11191a303c6004406490d305c60642111c01101963254649872121a63b6c2ca85910c720adc775861b0d360f0c8ae41119d9e068400880e10192377c71380630eae47ac33e91e50446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc27a806d0922002c06b80d3072214846a3406f80da01bc428800b059601840128019025601cc90e80bb0982168c40e40bb902e002a039c01910a2002c0378025025601b41658061004e01ac72281c30f6a3cfc23b920080df01b48ee806080db46cc00540618016046428193771139009e0058019004e4882014c3190681002e00587e88027424c83885872145002e00586491076002c32480bb0cb2196c45d801301ae034c062806d00d601840148025003222747e3812b042607240bb8a9109fe0eec29d806f104a21fc43288a7023e38f47af8f371eea01d40398211041a04c409a83a680df035c01483bb00d600640128fc7025609a425d8213036601bc33c90d10f261e6c39587550a5e140c25c8451251a215c3fc93e510fa1694649467980d609a425d82130366204c40c811f0ea63dd47a384e90a5d14ee06b80d30a3a474a299c4c32771146e8318ec9046a420a05dc0bb001619247e3889c838308cc63340bb8176009400c81270f6a070423b42bb8b820eea05dc00b0176146c06b80d30a3a0aec413451b91b618a49bd888485772144037806d113a474c31d8d8d0616224a101c135034a19e205dc025003202ec09582d30425070600c80270f6e07fa05dc025264a2144069802506260bc48af400b90a2004c036806b0576002c2dd8cc501761edc6f9865d08ee1ed40e1886881771694062801909f213dc0538c9280170aec2d2802501760aec22384f709ea070426c853309f232ec06993b7003200a41b280270406009409380d7077601bc3da87fd1e623d4c7a88f571eaa3d140008f5b0796002a05dc0bb057511de036806b0a7608e406ac2331c7502ee00c80250176049401381ff088e035c06985a50ffa14ec3da84df1aea148462a40bb888e214406b80d5004a00640e180bb025647fc32b928f0bd90aee23b87b10f5e0aec3d68115004e00640ff885103860c4c40882f109be20b215dc027003207fc42880250f5a070c15d87c30256146a3e1c85101ae034c03784df274a1fb228dc06d00d621440e1851b018a0064672853b103e02a43fe85bd1a391ec642880d3004a4edc27c92c30f611ebe23b88510f5e004c036806b0f6e1f0c32e86050bfa1f84164830b10d3146c40fc06d00d6207c678823718ad207e0a1813d18a51f4e1c8854c8f8716fc42884770f6e034c01285ab0fa6070c18982f10f86457c992481180da01ac28d8d2d1c8a08cc90e47c390a2035c06984df0f861fb62908c5c8fa716fc03685ab0c72170442880c50032029c12f92f91f251ede0098019004e33ac3e947af88ee004c3f688110f6e19742df87ae8f6f204427c87b723612046036806b0032009c0ff8e228fdb01b430285fd05891ebe9bc80d701aa01bc03685dd26de16aa23bc477104a1ebc434881f10a2070c009806b0fda0b4c10981690fc212ec26f90e50c8e204c9a2881090d313e4009861f0cba16fc3f647b7804e0064675801300d6009409282051e9209a42df8cd28a7701b40358f4f046e38e223bd37d00da01ac8ee84d909be14ec23b87b7113114ee01280190a7604ac10944778976434426f84d900da01ac23b87b782723ef411b8e5288ef1e6c35587930e56148c43492070f6e22ac23b8ea0915704d47e8819902a51ede428806b022a3d240e187b688ef148c428806b004a006423b8f7b23d622aa903c06f00da01ac7de906b1d1641cc09a813f08ef100c23b51dd90a200640358269004a47740b451ff90a2004c062801919ca1f9444480a8a3d7070c093481d8fae21a440e8812a3cf01b490e8f68903b21440368025003204e47e2921d23ba01b40358139103a39428eec1c30249476672882331c9d1d2628d814f028a34b41198e508a1b46b433e942c88ef450c286874923ca31f41b6845708ed47562df8cbea14b0e542c04fd9a14a3f621d9c0a3076507062d281c0a3a701bc0368d951b194716318864ea3671374272889ca36301b40358e22a353111c2f6518d89ea15122aec5c70bcd156e2ad855c9d2308e47485151a14a3f5a8a5c0d701a6148205dc4f50175451e27e84908b5f171c2d785e6a27b188442384811bb544e61e3877ca25302bc8c44efd80fa020c77e5127882645721b9c40506e5324631d84b50f9a184430c8c9088830ebc2204f1d810201f40418f1ca22f137c88ac4f5092142a6867848ea14f0c647794c91a4223242852d0a7093a126485250a7a14e126c8544ef58b8e2872779c069080a479a3d3c6270f4d27de07985e522291c2e779870b13ee3bd27f2c05121fe03248d8903093ef0f2c7f241d18b8207421fdc4bf099227da1fac3f707f60fd485a51078836148287ec3fb0bca10b287dc05104094336087812c9f4715340d585449f33120488344ed8ab2171c27643bd8e560ef21b0c62506c1398602b82048483076413982408f531ea40c9819b1f451ea63d48f989c974ef473081951c9540ee0a3903aa16301dc712803d000130be37e8c2e9a0339ac6808c6c8b5f0f142d74d37a35234dc985508987f64222812cbef099630d2801c0812521400619d92bf09490aee18a82bb06253f5624b84991fa906be0d78413233a45827f9c0a30b8246d27edc4150d193e7e23381249f2f4f0430a8d709f2b0e7c1f84f6b8992450a7a1c4d502513ce6827823320e13bae2ac93329dd304548a0424387ea) (ReplayFast.packedGroup 6 0x1e4c3ad80ed1275117631480d30c821e4c3ad80eda57644c2069c6290c821e4c3ad821901da2dd431486410f261d6c10c876d0aa644c48cf81ef0666034c10ed19f0666154c314877304a6270408c89be8433295c3ca913081db18a40768b750b7619043c9872b0eb644c48cf8333043207d415389c127c6270a10cccc50c221ffa101c5cd169d03b62d080ec83e718a432087910f261db43ad8d3d2262467c02581b58aa61bac314829b0fb6094c9c4821d138503b607689cb16a22dbc5b381f50f4d03b631486410f361d542ac829b043206d4917853104062dd431486410f361aac0f993d701da055a10cc9c704a62d920dac629036e06d45ba81f38f261d6c898919f00961db469e87990ed208642ac879103ea4b2c0f987cb1386117c22e836b0e292ab65568ab126e234da5afd23316bd2d6e31486410f261cac08f914316b5462e2e384b6a1fb06dc8c14677a682154c96d85cf83de0ccc06945cd8cee2d021b5c5590b9a0dac2c442198ab2173c10c503389b609248f94f9989fa367277ed03311ed059e015816682631324098421389fe084a768c0f321f932063138ed0893f130c24f40f181e23202738c4811ce10c8e1918f989d9b19547664e2780fe3bf2198c4651c4d01368f8801d0cda1954328804d009e01b2099c06502650b2e23e8330841f0b2c10747fd8ca21ff20ebc26b03ad4226138908899cf039c67348b381de503a287c4030a1d087e11a821e84f709ec4594c8187ee3202865c23724151fa698287e881a7034c86586b6a30f131c49251778b7633128b8c021014201748da514b864a44f602e8364843b117c10e511b8976153417150e78d760c525fac2a5244d110e26f844281af0ccc06b46bd8236290a2afc4cf17e90876375813922220acc0ea8279043a1af4331855f08ba19c25aac44316a923164688d3d1189318626a8c60a1af303422d8c1ea1a309240f64bc3898e13345e150cf9bfe4e62551c29b1545177620785dc90d3194443450a989aa35fa81cc26d2071426e1a883f0a127049401b8347104538ae2668e2a82cf00cc00e87e90f5e091c0b380de870312cc1c084b8977f4b145df4acb8c4a2b2a729c6151ca62042847c455223542362668be4968713345a15033823628e231bc63706f613547d6503188d212d2817cae109922b22814c1b109613f1e05b84b08757101c1d54b11898e2c427d0c33b16792b2e31386291595376e6ed82609f2703dc1314f878b82332240cc62110313dd60e1811a9e8f434c1304f3f80ae016c0c74f21806e20449084f1f8b7e4d4a76dca45023623fa5eac4cd099e2f52524c90302362922760d2450a9a112451f4eb38c8a1e4c39586e31d434a2c1544e71821e21ca737c2f105ad359e6b3826093d3032406e844e87f70fec4f445ff8bfe01e2729c121275938f626a8e3d09652e5626484bf172938f60d893269c5b03240534e2b97b2130c5e34df3a71a0fa26edd2c104c5366631d84631a2d35761b188109aab14146164d51a26a211a6a5c3470f85351e869903104c13476388939c9a33031c97f43ad853a0bc41d68dca9a2f188430d865509152f3e21b844b01bd2efe5df8bce93d3279426189e899e70bec17e80de997702848da4cad8e0a09922b4c4fd0c2a15a42454c939f9a050c7524c91853a0b0a644c2611cc2098a59bd3b30915236e2638b36917f131c2678bf891770d1c01b48ab853a0bc416148a789fa18643db83591aa9227617c80de913304549d64893866622462698eda910b0b4c8fd487f814613fc0c540d789fe035a43ec45b195921a6658811a8697130c1a5486588463f3242bc7590ed64cda40cc4631031214632d8266838f032c06d81c6907734b441d900d028e3e8241dcd2d1cd120d641a8147028a39c473783c51ce520d641a81431d663b0c1e28ec0906b40a4819902e8fbf20d43ef83c7078a3c7a3efd08d07963c8200cc0190fbe0f141e58e2c906b3c8c84c83c9211d20b67d982391ca501b6036818c904f36642a64825a21a4692052c0a507d1002e005913c9047002c854481f8016324240ec00b1bb515a600585688663002c198468f80161a3a40cc00b23f1205e00591be8023002c00848138016426a408c00b1aa11ff600592728ff3002c9b947ed80164eaa3f4c00b26211f8600591708faf002c98f47c980164bba152c00b05491f0e0058c888f6f002c7c347b5801645da3d8c00b25411ebe00593068f5b002c3e447538016465a387c00b1a2d19e60058d4a8c93002c67940df8016037a29dc00b21ad00de005803689b7002c86744778eda1d9a1e8c159074f4bb43ac434b8a0a208a109cc0b037508462a8862b26b108362fa84a48323170462c4131867634642f785f1230e15c208cd0e71ab901ce266807281af028c35b818d074a4bc2069c5c101460992062c3af106902ee018932e80e7439c942406f88460642036d35f031d01ae0d38173038d018615c9392804f0d2c57f40258baa05fc0928129021e1bc200cc70f1c55002e3f4807300de01b400c8851001600941e8812b00c2462c16584db004e01ac2d185a70fae22fc08f81f51c723cc40a38f5880e701bc036800b00c221448c582cb042a209a037c06d00322144005802507a204ac03084db00d6479c90e889125a501b6036806110a20064012806f024a452c62e406f80c2)) (q (ReplayFast.packedGroup 6 0x1864233813b024a007c3309186912f18fc16983571af6137c3ff86150c32119c2cf813b024a007c0278b1d045a44fc47048418b7e187c8d58ddf037a0714185813b1082225a5afc92d06c224aa5aec4cd11f12d6e31d84b4958b098429c80c904a916c652c85b1158a2f8499989ee8dfb1bf46094b53899a2d4a5aacc5d073649da5a9d08d17d20d845f64a37936a28da532d0d314c91f36266895a864b0c94586458f8b1e1f3241ac8350e1529d6382839f07d107b60f6861a805f00b4017856c83db07b426d4a7194e229d25a8c70504c5014e029910127292d3e41f84b2969b40fc1198e8c90af215c8984b1d865e093c41f4b0da21a333225ecb1d161a12f458a4b11a7263f1239dc62f0e7525765e9842317191dfe2e383af0efd253e4728953266a243a23bc3af08ed25364ae894d08b6253a405c4cf162111de4058477266926d69d792cf266926be4dd89b5137226dc8c589ae92bf133c4af4b478a7615325a0cb41174d2d1695c8bdc92bb1154229895c96871ca437582b28e771cec88c495f898e257a574cb43159e18ac5744b438c5a18bc6014a71899e131c5384a0d845e0a1459f43fb87f628344ff84bd13e12d0625e8b96967f213c1894b0189fe3fca450c8a10e8a062a57cd205241d1a3e34784b295eb0e642444ab18c4e18945fd458b8aa2162a10ec21d07cd1986197824f0cc12abe1a89374849f036412781ac955b0cec94a84a4860f0b6c0d68306820b2f0c0824aaba67230ca553c5510b1215ce6d785729537032406585de94b32fb47898be8938f271c6164a258dfa30c245cc5210a95226e2bb8db906762ec2440d24f183121b64368881117212f444d49cf93d20e8a4e4c517139127365e890669397171c61d49c9938242824e3cc1b0a0a30124e0cc3518421414607460d8c1a186425c49bf8a0a2e6225cc4b3071612e2447d30d0c850ca619484b48f0319543298079276a223a151c2a30f0124f60ca86989277447425a4939a7d64fb47c040d581aa38e249bcef90eee3c2a49ad071028e3ef2485cde90625238e4718233046e3a12471ce912081224e11b8f69027e3f122e8c1a30ba10a8e11b82a2911f0fc40ad484f819203640e4482b905644c2426c40d0a8d0ab661982ad183d113e07f844e8fcb3df416247cf89ea1394231863325e61f2e1c184b48f931544800473590221edc4254715a7c20d7472946f5898e2ffa33bc75b0eda467c98d8fdc8b9f189419c45698ad24ada2dbc3c507963ca22d7c5f508f108361069152888712fc08c40d7a286493408a80d684cb022404282648603008459742eb8aa63e2c2e7913084ef34f47ee8d2304ee16da168cb8709862e12151cea31d5616b474a421da71a0e8a0fbc553232907ce333800c81db0a8c12482e1035a1982069c0ed01a613345a281f301a6133c0768b690c6e13d44488b7726620ccc7fa8b7083e7034c2638b5301db03b455941b5866604548a340ed81a613340da80ed149d06d60da80d3099e131c07681f309ea4cc452841f385d613f449c41b581a6133c26380ed14aa18a432187930eb629444488333233e295a076c0ed01a6133449a81f301a6131c07681b509ea4cc449b41b583e6034c26380ed0c5224dc0da893a83e7034c267893901db034c26681f315ea07cc06984cf098e18fc168862909fa03b417583010c861e643b4933103ee270a076c29b0c5203b410e43019d5e18843f2937f06024c8403c421d83e6034c2678af883e7034c26784cd0c52194410e81f3167e190c3cc8769210e2d0430f859f0fca2d0c99a8b4683e7087432880d3099e131c31f82d10c52188427e81f30c861e643b482eb0fca07de998859f03ee4cd45a842eba6622d320f9c62903e618a48438b64843b034c26689c101a6133c263862909fa271c4e1829b266203b20f9c29b01d906d64498f8a81db2dd432187930aa63e2c3c483330369034e0698aaf01da034c49f40ed81a6296406980ed16e218a491491d5168a48cc5ae40ed81a6213c42689cd0c5219043c887350dd61e4c39586e30eb60a6c93381f526d617d42aa855723760ccc9468115023a045c5a28663275a1bd4231930f16a60acc15884a104f2069417540d381da034c51240ed81da034c48540ed81a607cc0768aab0b7e191c3c9821d154e047c1de8eb303de167c556421d9f322a6a0f9c0d301da169455540ed9342154c0fa884281a7034c0f980ed0c5219043cc876911c64cd42cf893c8433158c44741f789ea137c9988b5481a7034c4a081f381a603b40f986290c821e643b481f713a24cd42cf8b788407187c78f41f78c522d7c5a341f381da13f431f82d503e607dc998844314a107de06980ed03ee18a432087990ed2274499a82031f3203b20fbca5b0b7e02f458041f383e603b477e86290c821e643b481f7266a3e64101c59f15f907de77e8f99135907ce0698b0101da034c7cc8a5a836b11443ff40ed81da034c0f986290c821e4c3ad82190eda06d40fb8677043907de5ad8b40836b034c0da86290c821e4c3ad9283040507ce31f85ab0b0618dc0f98b74836b18a432087930eb608643cc86750eda1e444e787cf1392154c898919f0cee07dc10e89bf0b5e06d205ad10b016917369c285ec88bf048c090881081a71694069445d846e40e2043c33f0f92021a069c0d308ba24ea076c6290c82) (ReplayFast.packedGroup 6 0x8c46d863b09f20b5c46182fd05f614ec2a685450a2619e2330c1f303e2187c31f86610f220eb609d860907591e4633081f983e618fc2df856f072a0e641c882d7209e3a9c84e81f91e8e41c2330c66108be13e40f9861f19d2297a3c4c5bf053a0d6c3d688111e8e434237ec84d0a9919860f98a3888bf07cc4a243ad85ae173a10fc63b0b9d07ce2cf821f03e60d5c1d685bf04ca0cf21d6c1f3043e07c41d682f705f21f6427e81c3223e137c5a343398c2a117c9d641f3843e1e240f883390b4a0bc42df826704c21bf4382823d21a60e540f98b530c8e238c3cc8675135d0ce610f87890b7e09848b28267013a1e4431f92270b4a434c11e870503e219841f084e705c6190447183388cc318ec330813b06921edc16446618c7619823c8c2490fae11642b2813a8f130eb40f882f114991cd688f853b07ad0eb610f92270fb10ce63c989b90eda26dc98589ba843f167c19c835703e2087c17886fd11e90ce619c83ac8dfb16fc39a82608b9f18543078ed8875b07c410f85a505e2191c3c9876d11ea16fc133826119b208f491f8d2f0ace0eb4471892f125a4c2c4db42818c120b2210fc2810b3e07c410f85cf094d087e1408357043e187c47a85bf04c204ec30a860f0c122cfca0a45cf86ae167c14e92c314ca0b2430586090b02196c18985f7091d0a062cf82810673169410f8b5d0b9e190c3c9876d0b7e2f5419c8261047a4c2c4c042818b3e0a02253cdcb21a60afa140c30f03e2087c2d284a70b7e0984869863f0502139c31d83ad0cc3185c16444a78c8e1e4c3b688f51b96240c480823d26163b6a140c5a50c8e1e4c3b682810b7e099c1308cd9047a434c47188ef11da4c2c4754281843e07c447a829d2586299446f88e305020c4a10fc1f1043e12ec25382f705f219841ab84f51af61ffc2cf860b0c32119c37e44a7894e19862cf821f0b4a19842df8261047a2d4a330cb5d043f07c410f835709ea137c6bd87ff0b3e182c30c84670cc20bdc17c86fd824a007c00d8f7d168e0c2c1624661843e129e1ab87ff0c2a04ec305859f094e07c21d6c3950275087e0f8861f043e0eb42df866104c23d3437e923f0ace429237ec31300f2334a1d6c5a5043e13640f883ad120623e448088f50c8e372c3c9823d06c21cac8b5910912c5087e2d281f1043e16fc330826104ce167c11e8d2f19b2238c37e47358276159c91f46fd96be23ba10fc1f10dfa16942cf81f1055623d418783130c8e0a746e58a65036602ac3cd823d0d5604a4481890106c245ac0008f591ed2055c072821e8dfb0bc447a44a791ea4b0c2538313037a05aa1a7c363069e1cd2330c5bf04ce0bc41878841062516ce27e801d024601b21d6c3ad11e9089e14f82268b633d3403c44718f3219d408d84711491153e178923e88f70e543e941f18cc207c423d89131f322a9223dc1f111e640bc0f888f30c8e1e4c3958ae1159219ac56a445986b60d243eb41f188f607c422c85bf0b3e098411e8a1d06c22862296ca0b0846277a23dc1f10b4a287a238ca411db6291c8c58a3a88b307c44ce445787224a6a0f8c6290cc207c4479845908e216fc7a686430f221bac22b447189fa046c998880a88b323cc33081f10c5219043c886eb0fb216fc7a68457923a475219ec4fd0276117c43b41f183e2169433089130b7e187c7a68629067a190c3c886eb123a092c2cf86290c861e6433a87930eda29642f3895d04c226d411e8b8b0b662f220f8c4cd03e10cf60f889130b7e19842d2861f067a04ec307824b17a90cf62d281f1097619840698bd503e70e4463841f192261bf409d85630a9e18a432087990ed21e4c3b685bf0b4a07c49b885b083e318a432087930536244c37e813b0a9e1e242b1861f0b7e3d3433087910dd6247448d824b08aa255c0f88b9d136a2e6a0f8c45908ae18a414d86410f221bac9c4879b0eaa1e6433a87930e561c64371863f08f60cf423882a903e24f9425b87dd1a8a066429681f292af304c4da8c1088f711ec15382d320911bf648d8661122616fc30f8f4d0c5219043c886eb123a092c2d283990dfa167c2ec8a59072a3b2c11c90648dfb0ccc32087930e5649345d083330c821e4c395924d08f60a9c2cf85d907220e54832905f08461bf248dc9130b4a18a432087930536246c199813b0a9e1e2460f845517d9246e31486410f261cac48d491d8c1e01e409d82e50732471c989491b983e49345f64913949a198408d88f38cc2034c424c63f11091f6608d8a4c8cc31694424891d0cc221244ab884912fe0a6c4b584550fb24a5a424c8f31236243448983af0b3e212448c48f38cc225a431488f292d323c4314894f246625a24a7c6290c861e643b49335253123ce32187990ed225542cf894e8cc319844798a0d099e2452506ca0d06ae23cc25d91630b3e1694330861f0c7e2d9c09d86150c124354169895f096a0e3c7114b679202240c4da8eda941b23cc33084cf11d123ce1ab859f0c3e18fc479813b0c2a183c30490d516de16942cf88f30b7e098411e88ef11da0d8447548f38cc20d5c47988df16e2196c2cf80d30c7e283424484510fb63b6c2ac8900941b28345b34b718b3e187c1ab85810c2a183c30490d50c7e237c5b7cb6705a63ce25b3c3a105a6388a58ec2d30629225e82782391d4d198627a889706ae35ec99887ff0c2a))) (q (q (ReplayFast.packedGroup 6 0x8dc91245dfa3ae2a6c79585de92bb053411b85b9828e3cca0a5ce451e5e256c2dc814b1c99256e7978e351c6d255e83182332105252e7ea8fd8923b0e8c2a2841726591d263a488e292373dc474d813f1f91244e5f58e3f029a050472a432fa726097a127c24f02d60cba47dc5bd21b923ce4d08139138523be7a58e73027e3ea2475c6350c9d234e150913691870e8457a478d8f1a0c52191c47d06460e8a139c06704e522ae43b88730ffd1996124822684e7076413986649143138c8a64885a1a63df416d45658c3e185430785650c761edc17f48778b7e159c0fd858090e718546f784da90cf0e348ed48599f26376a42ac44f0745213688684a89093470406f41138542044a420cd5d067120768c99324902313fc2de92488f13076c3c44639a17a4942253c2f1094e18e445547d983ea2662161c2c50f060b0a3ebc619053e0a8459b848b0e6a0492107c29d05e2083a198c38d0661153e131826703ba153a3e9c4d50e6a1eb6091835927590d7e01387c306be048c24847a797760cec5f744a983d209820b3ccf302cd11ae254906085a32e54168411388d6044a3c8c469006d16ce04e85b28f133c942f6477981b2036c2f047359a961fe22f9c6f11f3e05822f7c01701a50f5605184ff1b8217bc0c54355899a4c5a04cc43f013104468ce915e802f005c1aa83510be60d5400b8111067e1adc0da83d48bdf042c43943558be6005c08884ff22f615bc3f883b3248616740ee803706aa2c0228ac59d103906d61ca839b067d044639a8110826303f404c41118fb217ca00bc08d03de17cc00b84bb0262212408885ef0c861e4c25681b526d50446871862902222b82098c0170e6a3b5c04681ef0a2a154c0984017811a07bc39a86470f261d6c8988779176a005c2f9459d806a16723bcc08d03de1cd43238793095a1d6c3bc88430aee15542ab8049022e047c42c885522591de604681ef0c8e1e4c3ad913102611cd631f88850be51c7e5c9935a8df3080404646d389922b6a120c6d3048117c61a885f08cf310ec27b835118aa137c3ff91170a9a42b48bc83e88cc313ec3108907181624ca2f9c981123e154c314856f131a438a2f8d0df0ffd175e27d85c1252515ae2e087710b8a10f49584569861e168418a90f50352213c8898bcf0bc24ac228ad0e3108618a48174479899e14c2239cac504cd117e046894487a70cec23c43ab853646521b5c4bf13e50d6e66c8d1307450cf626f84f5061606c42a6847b086a4bf429042fb8c560daa129c23704a5089e2b58226804f119401342cb88c638f2147c121059509f613e83aa804b0154012425387ee482a0ebc0eb03ad08368cf8217188906260c5818f02164c02046c13b011a083417d828f002e278c4338ba9176a07d42a987a7259a094c421818917322ecc31484bb0ad22afa00bc017137a06260fa8b3103122c7a00bc869002e1fac3f38a0f143a287c26786470f321e6c33a8755096e1f749f285cb0b92066487e401790d213f40fa80170aa644c442190e30ec21d8c25d85f30c4e1c7c37482a9022a451c6ba83331d9e30343bc8bf8802f21a40fa92cd1862312446988d70846453c26786471086045c08e87990bde15542ab828d0cea44ac00b84b70df2175a147ca15164e2eb46138c3d1192231c4348c410846133c32387930f321e6c146828f0e3219d43aa84b70fba172460c83af079a34d49f28199008e49f217dc08d067a11cc17d81f506b62ea45c88bb5099243821adc1f50262154c898884321c61d64314876b205e372c11e85b5099e3ab2098cc3102622fa219ec08d0276309c5ef84c90c8e1e4c395813b0cd63062106c08d11e204ec4bb81f512e626040c4c5530223133c421408d8cf2117c4de8679011a117c33081f51662154c8a78843022a45042638b16811b044404689bc822319e4330808d13c627cc50e8c9d0ec21cc4088833d140212ec62e851506b5023633c866103ea02345c8811f229d02360e184f9011a2fa42a99131229e438c3ac81150be21cfc0c492f51799023619d820d19f215dc3c984bb0ec6190c63886e90be6107c15483d3022a023467246798cc219e447881f51302154c8a790e3022a189c8a089648cf319844a5807312b5198609d8b2708be04ec4bb447396162c7c0988b0e88bf18fc9138ebb23f5116664382391ad908363ad820c875b07d49b5437b9a3e43da1adc73505e6489a1a4ca4d0236241a19ec33b08e6046217dc9f3141e04c44f1420d86760832160c37b09b22ef2111c1f5043f0cec2bb420385a60c3a0fcc22f050a0c3a0f9c289062507c600f822c8277167c22f81f30276080c0f8835726060cf20f8c20303e607c430f863f075a080c0f981f106b60d2410f90f90f6e07e425d813b0c7e0b04715421f840607cc0f8861f0c7e0eb410181f1191a117c0fc84bb02761e24018845905fa38ac31d846b264d07e610181f10c7e07cc30f83ad03f2080e09d81f31df904ee22f84f903e607c431f820306ae137c6bd87ff02460b5c30586150c320b1409d88fb043e088c77083050152228210fc4f90046230c0d682e105f605cc5a3420388be13e40f981f10c7e198425d867922f6080c46d861f0f2204ec16b821e8f230d241ad87b7058318ec2df83831e8e0b5c16090291acd080e22f82030cf307cc51c86610976117c0f981f10c7e) (ReplayFast.packedGroup 6 0x18ac2378551024e36ac0b98fbd0ece3fec0cd90890b15040e7af80630206042c7de89351ff6066c844838b20d60c641fb836f1cd60d0c315855b0ae6162a0e8cf1907420e3c83886ff20d5057e00382731d163ef409e8a3f1ebd03de1e5870281eb3a2c078c13f1f7901161e5934b18d9001e0038e8b008a24d2003c007071e41aa003c0f51e320114838815f03a241bc07b9069051a074483783f701f64044022907101e21c9439191e524060904003836d09363ef2120c0f504a23c6207bc0fb202203d478c81d120de0f2c078872523ca38647de4045874203dc78c81d120de0e2c8358e8b069a011418e81ef03a241bc01d83190efa1a2c34891e50e021c9c735823106862294315858b1b5e36e2022d03d0482494c022434d8786057c07b8f1903a241bc1e3906d07964e2c834428d87860f1c9c5906c84a30384048415f83a241bc839815f0a4a41c4128838b20d5094606380c90196074483790730a5240443878f1904a241b41a680c70192032c0e8906f0a5240443878f1901f63a2c01d80630a4a41c41fc80e10efa1a2c34891e50d021c9c7128429051a1e942858e6b063b0e54834425183a241bc2949011018e0324065870f1e3203ec74583f9063a0f1c89c868b0d0e479437d8e030a0a0ed20afd07302be41ac07b82511e310d361e183cb0d1a41a2181c39920d1094612881d120de0fe41a687250e464794901830320da380c24e8fbc8607074483780e1012a0f0c1e58302869b074483780e10196109c1e183c702b641b2181cfdb20d109ce0388a6c84a341d403e806903a241bc1fc80e104e23b44390875703463ef2120ce8b1c4646bc81e415fa0e609440af911d20d9057e0e8906f07f209cc39287230d021c040af920303a241bc138826b06063c646368240860703d474581d120de0e0c8348041078a0bbc18d8e75068608e442b427383a241bc0708427078a0902128c2511e3203de07a80f714dd09460e8906f20e60fe4070807d1f7a01940d187570e42109c1e58241870641a20e8c0fd1d1603fc808814f073641c20cec1c30146170427b897f07aa07420c6c3b3192a1fc2088c375279245ac1b0923a816323ec057c6550ca2021c1e185bf015e34bc05881fb0afe095c91f93a719ae0fc467783a5223a107c1cf880f23c21b3c9cd86930fde10140238dd11da902c6309860f0c0e18441a98968815f10ac2df82630afe021c1e180b10222463c1cf90ed00f21b3c9cd86cd0db21f8c8e580af06361ae418186c30e2e16b412041118162026c04385bf0caa15fc1f7860f1c0e0f9c088827321fe44748f083a527361b3437b880f07c61b0c3f783f703b21054008866f033a22d2088c5bf0b8a17b412886550afe16fc1f3911d074a026c3078e0721fe1714303860f0b36194437b880f0d8617942c38b2a8163026c3078e07016243fc0c940b1810e16fc3078e070136044432a857f07ce44741d2818d04e6478487f86cd0dee02c440786c307ee4d0a139c6af1fca1fba0c6c18d04a33f9440286f6832724f435f418d8caa15fc1f3911d23c219b43e083c321fe422437b4111a31e0e7c03c939b0d9a1afc36c91cb032603bc3f780af0b5a100413986c2810f187c019c0a3006621fc22290e51022464c06c82550fe100ce05184ff0b7e187c088818d006a00cc010834d010e1adc8798543065a19448f4806c831b044405185bf0c3e063421890f3230a46220c6c0a30b7e0fb4088818d01ba187c3f8825125d106362df8d0a822304448eb8b4d09fe028c30f8ca921ca43a49a68b2f013e4ed40198b6700d9044605184ff16a62d740fe857f0d6e0cfc2048b6f037e06e406f87f1048e04440c68b7100660cb45b34b7196ba15fc5804b6f96ba15fc35b81fb03fa370443f810b254a2d9e0da91e896bf19446a6916096bb13fc05185bf0c3e486c32e4b5381162d361a986b696834d5432e45af848e098a2bac5750e6216ba59fc17725cd21e63b1829b10f1298e9908b548c73131431c49698c3e1604329861a903b490c79f871f103a081238fc71f0401252e5c185ef16e9152e4b488e2847f252c8a840ab8a964ad48c6854509f22cfc11f8b4d0252196c5a080ab04ce21642d4838f05061c3c0de82d704d102ae2a292b50a96463427c8b3f047e2d041dc80ab0252117c2d48a6296832d342d2812908be196c2d483a3279203ec66c90ff003a008413386a30776266c7a289391eb62d047aa4b4d8252117c0658419082a16a41ad8e1514c74f2449c8a62968313a45cf423fa56a15147ed854b09f2377c8c68129167e117c32d85e30a46169413385a907320e0c9e4899b1ea63d5c7ac8f5b1c723d5420180eb092e08fc7014b3f8a8a13e432d918d256a152c2d2859d0402168462d885903ba081402883a30832174a57ac01f273d2b1618981bf01bd2a2e09184da9337266c5454a498492046a51dc61f1e41287614e8a6525ed030e98180c2941b0d5481249c396822e3a4dec0f725811fde34887270d161c048f2831904621fdc1a185830bc6326a4ddc18f0316042c9c847958f2a295a4dcc05f00b2099a4dbd0c7217e420c85c8ec90802161c865488191022ffa4d7d32b0a41268630282e0933316f470848fb8c3e23ea4c6c4df02c125fe21d909a92d702ec886496992d225ac1198b4d093639424b5ce7f0936393a4b4d03f0472)) (q (ReplayFast.packedGroup 6 0x147e9218e0a840f04bc2d3914d238a081c2a18a150aa24364500829b11e247ec50784eb14090d4e85b90c30b0e41fa103c5a7229a2b940978551040e0ccc2b890d9229a2b442af91c507320e444d581f90a3e0d4c570451f8ec21cc42f18db715920d4418192e4840f04bc2af864f0c1643648a6820715a2169c57285511356499c3b0873106a62b846db8ac9091213f448f4353a3f6247a103c12f238a45342a188f1229a4714327812f0b4e150c30582070c0e43648f18a150c3a0d4c1098487a1ca26221a9ca0113c633844f94207825e47148a68543141e47ec478412f8b4e04bc8e28a18825f47148a68aeb025e157c8e2835303ea46ec372875f226230a41a981f50abe46ec372875f2262081c26291c521b23002103d04f2486157c7bc805b040e193c30591e886a7471461d42a3898a308a103c2070abe47148a685a706662a1451989970536155a103c64f0c0e187410385a705464abc89e90e502510a8e097855f238a43641a94207a38a04bc2af864f0c0e436410384871b21081e2d491c5143247141ac85d9040e193c3038f870d1a0e648a681f9025e157c86c84870a2e271c151800720a208d475442a3a29a47140fc82a30409121e24383538a2e271c7bd42a383ba193c30591c509160c5415185f7224a2ca2103c64f0c0e3e1c8e2812f21b20d4c28b92e3040d0d4e32786071962444c18a42078bb20e441a9412f8c9e181c30591c5229a47ec28f8c75025e13d402e8125040e00c46c888c30f1608b47118a18840f193c305851f025e31d48fd805d024a00c410384f5238a4534760822d1c46237a28fc5a723f6157c32791c521b21cec3b087310f4a1bd44b188ff08a6147c1e989488f4b47ec8e289528e7747ec8e2895323f6193c8e286f523f623fc28f8949193a25e237ad1c512e91abe19d932907a5157e2af86af238a047c5f2455f8b520454327860b0d5e471463a90d9138e31a48dc86f50abe25c44a4896712f6108c22d87e48deb1abc32781150c16471486c811f178246e44b146af823e157c32781150c161bd48dc86af13e51bd62af91c5229a150c47846af842a14968e2914d0a49157e8a6891f0c9e04548a6860b2372047c56444c79cb63b2424e8eb8883b236c39d841d0abe12ec3d283570c7e29c44af880b03f607f427e873527be122220ec8db0dea107425d84f522c6364220ec4bb0f4a10742638357025e186452886af14791bd637a873b917e17bc2638965162e29ec2638b568e7314144b644eb8e7210c4275873a86031bec18090fe926b03544ae814123b1035606a8239046e3d3a48ac70b028e006247dc173025122ae7e185871fc521a62658b8a908739dc81d8fae878b3c0c78483c51e0d1fd62d38ad70fea210a3f9c5a70fe62b5a421c915103f20143f98bd9103e168c56c481f956a0cec2bb87630dd2154408f8811855217e455648058c3a32a458f47f38fe62aa23fac1f5134d1fce517801715be269c2d181f515b224543108adb22621d643b58b1f10d2111456e8ab50b8e166c56947e5898a47da3e9c0eb01e6039471740f581ea12423d2cf9702751e3e08f88e48efb3b0c7f4813f0aa91c8e3108ca88057007401547178c4e34aa197d23d065d1c0e1ab88aa86bf13f41af45cf8c12173a37dc39914e91b3e5658ae888d312fc3c7432988d20ca2165c8910595173e30085ce856f0adc5324091808e024235ccc5d23f60cf491346af98ba31c420689ae8d43132c252833b268d1a4e22a917526c916b6921816a8b37156489140d78e561d0406b457388c61f4a2adcef5143d155e0fa857722b20aa22aacf770c9a3e321eac4fb07a9150e10a852583f2001a28ac2d70fc9038e0718df9216111c6482811b149510c68649118885335c409d442789ee302a10bcbf71b5e085a20ec35709ea35ec26f805b01e90fc61f883ff080e42d21f8d0b3080242ea1f6c60b0c320b0a1f3c61b0f6e43521f1cf0d1e0a127477643d5815e36421dad05304723aaa1d4c63b0d410dd630f8af686db4b445464353870610721a6c1ef10ad0d0e27e9330863b4f948a2926a86072afc2118aee85bf091c17982de851b189c2998d2b083e0e94897427380aa042c0bc812484a3085400340d788aa035a08ecaef15d6171c576411784a2297452d8a570f2a080416b87f314aa1fd4267914f023e191c421904f023a045c3c985570aaa0e6c9b5904d084644b2128ca5d0f2a0804128827305ae413c2668a4e84e709441008a5d14ae1e5416b904f098e453c7748a5084a3297426f84bb0c8e1e4c52784d927062942120ce63046e3fda0e8cfb31cf6050c802419b834e2d3a0afd3490751049e312864308e223d2015c02b0062207a087c70501a6311c00387df13c2085455e410385b248fa048c3f707960242014c9c10bde2202003c0291d16001c49a40f5825204940878488800f001c1cd906e8053001c1cf906e800f001c01487051f7a03d47458935027e3d7c26f8128800f057c8088007224203d6014815f202205fc7af80f50e0a00a6014906902063a2c1ca8934820700a418140f1a1de1452048c0e724820242014c1d11d163c64078870103a23a2c78c802901e30f2c345877c80533a2c03183cb008e01f48f286811c4a388c11c80f11ebe016c081802920d60e2c49a40299ebe057c808831907ee0dbc0148e6b0686) (q (ReplayFast.packedGroup 6 0x4c8c1c3923881bf037c4ec8a0b023e280c22a869b0b4e281a06fc55f13e502de04d8d791009026e31980050c3a148c2af80b719521bbc4d884cb013502de2d48a1f0abe169c2d180df099627b44f589d30aa2108c05b40df8b52169c50f914d0abe168c06f842313a6268c4ed819d13b9037e2d385a301be047c0cd8a1113ba40042a98a16833745340cd89a313b606762a889d70cd6115496587288337047c3e48a1481bf16a42d3855f0b4627ac4f68551143e274c05bc9ef0efe279a04dc709090d00162d1800480eb04fc7dc400580ea00144b1914d00ea00142d389110ffa258200cc129009e17ca002c0750c6600143e78c8501363eb41bc80190baa02da00cd14d025e18cc002846300ea026c7d6838325e6037c32a865b190a0e341bc83bb15ea08b41c3838f0b4e1e2c30e80190616238c13384b921d6038448a819b03ea29820cdc24102f6393c7408e831cf2090c73e417b828e08dc7d840df82f612e205bcaf50c66021402a876b0d1d00660028c850c66453403a809b1f5a0e0c1c6837907762bd41168387071e169c3c580b701be00640cd814f2016401c1e583c48337417c2db905681bf01d42d38005229a321448689470ffa252205bc0b7003208d406f814f20263bfc1e4901481bf41dc2db907e816f07d44a3409b88c618cc4054005813601d4094814b000a01d409488110b4e18cc8a6870507320e7c1c78001096a1844434832f033a037c1f4409b80ea04a440885a70c6645344be80b70e0a0e641cf838f0d76440407d84b1096a007c0d5822d0136144c180915d1272066c12f819d0ba608547ae81f5156d066e094819d042a289a05bc075000a23d403a8005229a2044094897d016e48f42dc80df842a242206ac5b9046e019c72490891c8502de06a8803045a08bc197842b003e38b204dd3c3109e08bc06a401d9bc6099a002c12f00ea04a440885a70c66187404d82f3016e0e0c1c3837706f2066c1859305003a0bd40b5930505be0b7438780df053200140e283b912722e2c3b28baa85eb06ac0d3860d05b9066e09482f3016e0e3c080c129029502de8a6812f103e169c319861d10c60b7c0cd82f5016e03543828399073e12d408090ad0961066e319819a87d3254c4ba8919053615d44a485c10bee0642179d14d025e207c094887882030fa449c894881374534097881f00ea04a44088633013621143198101033712d430c8fc705b9040632885a70c6618741c183870626040430c84ab03360b72080c59d03de443458682050532015c15480050dca0ee43af89391b72251a04dc0750b52169c408812f0252226c8a6881f0ca218cc30e830b05ea0bcc8b288c32486167405b838f070e0de4152810100ae49645c9809b0f624a7428040b78ca212d42588619016e44948f68ddd040a096402883a3081a43c491548c381aa1c141cc839f071e17640ce82331eb9226e8a6812f103e21e62d3820101aa1c141cc839f071e0004434c20116d63d647ab8f510dfe3d4a422c84505ba03541c7886398f212c2422c619096a0e3c06a481f90061fec53b481180ea04544088d7f1dc9204603a8ee50c661492405c7cb1afd1f9608f890e8ed748ac18945b99c7616e47b4457583ea0cec15486e50dce1d7c2ba40758b4601d2364c147029a3cc22fcc6d1096111d649a88e280eb01d423a85a70d9230ec8a6855f03ea1dac5618ab9023e0cec2abc6af0bf2155a3b5c55f17ca047c14d81f50aae46ec19d86e50ebe2eba3b2c55706762e94434904a8df72b9c61c8be303ea047c43c889a8d9318cc36486ef871e1bec818910b09611b26319861d0b4e35e43648ca916411b260fa8edb21ca1844360893b0402028c2ff458d884634cc298447580ea168c602437b83ea29ca172cd1b062501d62d4812f229a01d432585a705ca157c1bd8a3514d22a2410a811f0aa21f648dd84750dc10dee2d38075229a0b942af861d06f628c42c686e50ed24cd4543458da29a157c2d38a67023e28c41b691ba88eb18b43b292cb0b1a1144422437b8aa207d493387fd0ec628a4374811f1022288c1098a2685cb28ac3fe8a72830f0c2c0c781871a3e4522157c26706f6097a0cecf6700023d8c6808f6080eb16a4097914d0c3a192c2d3880b0abe0674620807521ca43a4051893b0bfd01d603a813583ea2b1c316829b042a1f9203ac1f50aa201d455d811f1b7245644084075842a0a6c31681f50aa2047c25691bb0d921bb43b386e500c601d415982af17ee16343af826f026a101425288631ab10676097880b0abe169c32585a9033a1ff417284750ed50b9610a829b0c5a0b94157881f0ddd1dae5d6876b183122fe98287b28ed72f7c3b5850318ba309c335872f103f1da499a8c3c8ed711542768c3c88eb187487290e9127601e20ced14d15ca160c8a6855124ce1d643b58475033a2bb456a8abf023a166a23ac1f5229a207c2a892670ec21cc4564811f099611d42fc904a9017169c40547e58fca36e2405d14d15a22ffc3fec215053618b42a881f524ce1f963ac87630dd61b2c37482b3047604fc8dd47a58e0a2c64133401d8062007489a87fc8e7704bc18588e324861bd6705814a8abf18cc2af45f784ce01446f14571838631c41cf814a8abf4cec292c3831f59081e8428233046e419435d8eca825f16a4103812f229a287c292821515dd) (ReplayFast.packedGroup 6 0xdc36a80570d460e8c6828e2728163b9449c80d4817313d429a85a70b3a316c01983a28043006427a84f90201006600c85a70172008492186f50032151c097833d0625008600c85a3229a0b9405c8021000a06462a580968173006405c402180320e1c2a640198b4e00640e1914d000a124c2d180971d820e3457a878b045a152c01993d8803304bc185914d000a124c2d1861d00324e3403c80a5004200cc06084350a89008604b80210b3a440423a40a5845e037483d4019838a070c8a680050b46000c04b80190e0a4b0405381f10a9500668a6812f061606f40e180050b46000c04b8019091644542288619107e0ccc22b85a905ba140c495862b032202945928aa303ed02962e380a51612085c54e41919542482459140a589da249a00cc5a3229a006419781c3014a4534097830b117e06f400285a30006167435d8c5b009a0e8c2d48c590a7609642ec828a814b45341978097000a152c038805303ea25440528139122d02961198f3280a746dc3f2916b12a208549234019837a070c002820100322dac0ce4019a29a001424985a3012e445402984570a4211d406e822e8007000c27b8019032210ec0028493025e15142a68fa30a420c2c20980788033001424980030032169c0cd85a31d2e466c21d81c50cf22dac108938d194600841a280a4842304a40cece9f236d066e6bc8002809b1c2434c849b0dad000e001819d0033169c1004003800a124c2d1819d0336195430e8019025e192c4b585a71bba081402b82430006170410881ef009a0902121c3871be5090600284930a2e0e8c20f814b0366090444089c71b721d84398875524d62f64262853084833b947a042118e0a169c2fb419d809a000c00c8097000a453412085a7071e067400284930a2e025c1088f4103ea2202120c04d0006006400284930a2e169c04b8005092645340ce821103ea220411c8e46842300147ac81bf898213145ec419d892625443f2923b03ea18bc14d855322621d644a686708337170402680030032025c00284930322145c057819b033a1a5436081f512a106762e0870507323e520cdc59d02a21c141cc91b482a31f8c38484990d310136001861d09fe32a42d3804d014601b492183b2809b025c00c85a7229a0014001861d195201340a88201023e2f642628fb9027228a20a8c1f50f890136100849302a23d6479884990a2e3d6a019c5a31945000e00c81290c3a00cc1d980051952000c2628a408007006409484ff02f6169c30e8ca9012e0134001819102a105ee0948705248a26ea001c61d0066000c09440338252382c68a80332485006627d8097000a453430e85a70b46058437881150c22064410080191952037c0a88003144646ec37286e10ebe1bac0bd82a322621314614417b853618bc10a8139056505460fa8a4281bf1c1492291cd26c6062a001c12f229a3ee404b8e8502864034185817f02e641544718f151ff24e4c00190468033169c27d86f10c2206448a68161022a168c00c8af5045a037c002914d15ea08b4262820111c6025a06fc5a7040200148a689590fe646ec37386ab1a5a04e40a98097000a34b409c817b02a1025e4788005012e13044f98005012e13148a684fd0b4e168c06f819b0916451c22883330ae2281c4d38a090aa20eaa0cdc005012e168c262819b0d7228220cdd14d025e00140918097098a066c18581c302e622fc39a80350f5e2c7a0cdc19d229a001404b85a301be169c26289c505ca1ae40cd845b1405066e503829b0aa2048c0df819b232908267d3814f1cad06fe14d8451042207bc4c99033163d066e19991e2812f169c04b40df8c5618bc4d44097833a037c04b89db000a06fc0cd8fab0412277c2a9829b000a275c27586b913b1082614d87d10faa18bc4e98453023e4e0c35486ed0e6e055488882b30942128c074819704f2100c8c14097837e066c8a68fab048603bc16380971f720b7c382820904b60df47e44097a29a06fc04b916d16323f1472d820904da097412040978192025c77c82df1f7249d47e2826d111a011c01d8fdf0732396a16fcef903de28b4588825e858f06fc100836d1f71090e0cd83128413066c0a581bf1a1e037c65f8c59255e44f40c28fdf1df20f2436a8fe6837f001409c819da29a26aa0cdc12f01be00148a6830b037206fc0e1819b000a4534097861d0616067409c89aa833b343c7eb826f033a3ee435d8e5b041209069ee8ef884130974548419d84de343c1638ef90e0a05fc548825b1cb63b7c48d419b892608040cd8fb91fae256413782c71df21c140ba80a91cb63e7401c80eb00fe3b7464c83f30a1214647f7419b8272261a06fc61d0b4e013487280de8263082418940df9312084c4ca404d8ca61c240268399026243fa002c00501360674002809b0336037c30e8213136508d6427822e8337001404d819b033b169c4fc419b813600144ea819b13ca45344d289fd033a0a6c19d811f0aa618b434989f4833b168c4fd419b800a026c8a689a50536037c2d48a1f0b46169c4fd89f90c5a066c4ea89fd0aa2171c0ce91e3066603144fa419d88a21dd44fa876f0b35066e002809b01be1bc4874898e81bf0014473809b800a026c47840b7894a17d41e9409b800a026c05b85a9229a157c319861d01be13e40e18c710ae20e7c6a4824b0b4e1c7c2e19227055e))))) (q (q (q (ReplayFast.packedGroup 6 0x48e2026ced304c5011e2b181fd05ae1592022c05f00a20e8a010c37924721e4425a401983720c4a005cc81181d000e2d18002800b076c7304003800a0064249851700160e3c002809700060064005914d001206fc2d4802121fe007c1168b1912ae169c1cf87050172011c1b682df0272127418190b68043453409780050032002c00487050926032406580fd01f634641178045009a014c2d38005003200240df914d0926002c3828003012e167462d80c1004234940234053818e032497d818702360c22026d3910b4e490a022d14d019208bc00280190926346400580fb01fa0e3c2d38005003200240df809712ae453400180b90466011c80c852920fd002e2d38005012e01340298045000a0064004914d012e000c2d48047009a014c2a881f5001604d493387610ec61d543748b91000a006400481bf229a108c9f28ec3159205248dd4053a29a001404b8003003200242d48047001606fc03a8ac11712014c5ed40758b523104593800500320024935872b0ea2453409780970006011c0df881f0e7616345d6404d9876453400280970006006400485a9008e1bec00581bf009a2b0c5c580538272108c7f4404d83ea114c08f904b0d5e0a6c55c404797b2114c0238c23174a07d408f86ae808f18ac0228ad724d60a6c09c82151685011693f87610e6249aa005c5a9003200240018097000a45344f4822f00162f640df926b0e5e1d7c0228c2304462e92022d27f22aa2b5a005c003003216a4004800b2486382c022844f0295011600284c5081a002c00492431c1600148a68003003216a44f4822f070e131c4498096801700148a68003003216a44f4822f070e0642004c5a900a6002c8f18005092611948a38123025e01148808009012e453400180190c22168c2d380470a960e1c47186d50baa114426289150fea2e949048ba2808f06744e7822e808b168c00480530016478c8a38123138a1fe48a682e523e60064524800900a6002c8f19147024627143fc914d05ca47cc3088cbf0262096c15783128017014c0028399001615ec1c1804d197d002e8a6812f0016082c1cc864b0666002400284930032025c30e85a306b20e0c1a382e5103e08b4117804d0f66079c06e83e7220a39c402281f511020a9c7a04045a36e01141d686c7163e08ec2628074808b124c4408c27098a418a005c3990202002602984fd0012002c2bf84888017002402986110afa32fa004c1ef00a6001424984fd08de0064001861d04021674877800b23c6451c1df84510c222a2c9dd8b9303a6077400486bb16320e7c1c785a30626032c68c8bcb02e201141fa8ccf08024312022c08f03ee05bc0238045182a422a047d0c11e5a011485740098006014c1df8f1d23c6184465884510032025c0028493229a168c047836700660e1c06083f30012271c440862b24120474553400980a6451c097846f012e03540f080091d8a08dc8404009808a039c636830b02e603dc3438d0500120c6c3ab826d20f9078678d82371c65035675a823720f10116073804501ee0c6c7cd408f8b46014c8f191471516074c3088cb108a200142498019011e176428b80d502e226dc0f081f79fc2126c85541e1808e305480e814f1d3905c600c8097000a124c8a689c71102482456a85050fe90356249851707c6035449b8777092e082206ac16f136d023e00c8003074627a42d18f1d00a6478c8a3861908a2453409780050926025c1858173037205c48e787e1089e08fc68283f301aa26dc047816f9df6126c79340d5938e22049048aa4811f4efc072826f24ae480c047804700763ad2005c12f21de1674100924300a6001427e861d00be08140ee81df03c2192c1cc8383009a002c5c9930900d9014e06a80530e0a01442d38de302a30e6407a405381aa04bc0298019012e00140a8805f0afe1e2c921820503b6168c1c885a903e205bc0a5830b122634142ec8b1f098a1df44fb820683e3077c0ee92ab2249054600284930006006406a88670b46169c3c585a90296444c060885481ab05440298019012e453406a8491091a196c30a858103e211d40a5884f0b4608ba0f8c019000a1c141cf838f03e2099c5b541f18336418482e90631e2e1bfc82c40d582a2014c04b8005092645341c68af503e21c1451f804f248a032406580fd01ea168c2d382290182196c1338b6b01aa02e48048497201d07c62d381f1000a124c04b8053107607dc0fa80191102146c262896e83ef2bd48a6890a83e32bd41c680050926453400c8097109e444c11485a30182152a0cdc73912e505461cc812f00a6066c32585a3229a00140a880190c3a43541178e71109e052a0cec61d0b2e02920cdc3990203025c00283830a9503560298019012e00148a68b6b017203543fa81391f76125c7da40d58a4e11aa05dc491009e03d205cc9571f72127482d4053800a124c00c851680431f948b5821502723f147e08fbf1dde1bfc7e140198032196c05c85a7229a0014010870500e213d427c81290b46025c1c7826716d6014a05cc021000a124c35d8b19018e032c22488b88043008400c84f509f219542d18005092604bc8a6861d017208b43fd81e70176192c30d40b9825211d404b4021825e006427a84f90b46000c04b80050926453405c80210616150491e81290caa187432585a712d6167492190ef18b6) (ReplayFast.packedGroup 6 0x1ec08e88c50f261d0406a807f010602b404080ed00fa005c081889e80fb020c03e8dcb25860bc471882012486167418980b5034e32cc59f816a81031e4c3a0876d01aa02040978016810301fc040889f10662304970885f21b617d4881412f815a1db469e88370ca24b0c400924314d632c42f440ad8eda1d04056812f106503b63a0807f010603b441740ad81aa01fc0418651015a34f4451808d1a422d6443d40ad8ca2035403f8083113e348443a8b59015a117a08ec7930eda1694041808111a216d42ac92a681db3484418407b90a601ec3c9811d01aa005c46080d5002e20243c9811d0f76187c076813104961ef2098c7930e32020c03e88b71a6a1ef40438860823b1db404180810b6a17d43a0807f010613cc456407b8f261db4429807b1a7a1d0403f80831002047409888a31a4221ec53d80090f7e22da098c79300f61db4097cd3d106d0476429879300f61db469e898081ef04a4310939c81db03dc076407b8f26232446b874101aa01ec03f808301020d84467883d1012194414e8dcb0492375c43988871a4222b2089d1311b3634f206ac0d510a5043e31a8a1c8207348443a40f7810601f404086510f82040c65280f71969040e3e091930ca2028c90f810f0206095403c80dd02b5043e3e08083010233d46d48797035e36ca080c5d5104d035606a88dd01fb139400140f79ac22d7a076c66d0f81035645e88dd01aa03b4001808309c61374417886b041e10c440a40ed810601fc69087430e5a19aa06ac00301aa137444540d59062035443786510f7202b60568cbe81ab000c25d861d010601f408f926b0e5e1ccc418871d0d5a083c40d87b9027244ec6548153079e216a066ccdb0bca338a062c0191589006e00d8ee281730bdc44e408595f223ba026d25f076500962e080cc801318dc0428009009a00bc01285bb22ee32fc1698568804b002401283570b55025e92e8266810b00941ab808510e216ec004802f06b20d1c26a8463012e02e48dc857302422c0c3d8824900b20c1c13985ae817300244a18097805e034a042c02f004a0d5c0048333190a034c5bd8c4716fe2cec5b98b610b8e0312004c4d5005e002477b4025804a42a404b84d50ee63214017838d010a02e477b82d511221dcc0e584d502d218dc91e8ef705aa321408740858ee6025c26a8025005e3bdc16a8891039605a407e8b18804b009485480970ee61e2a012c4d50926026c3b990a9012e22a40f7811525fa00bc31b8463009a3214310838d05a607e418a90e70f1a009436a80ff0fbe15e430d862301aa1ba43ce8643010a311a06ad1bb121902e61dc85f8812f4bf432d8773190a42a401784d50926099c66c85d502d2025c04d82d302d1025e77b82d4810b27841288abc80b300dc3d893c6809b135432a92fd0c0e1492017c4630c76013402c8047005e321426a8085068e025c3078d17077e01e4110863b0f060e0416284b5082e06c43c5837f0a3a31c416b4097805e18840268047010a18ec2318824810b4bf485487730caa212c31b871080a700bc023804d0c76118c310884b064a1c440178047009a18ec2318621091e19542ce8b0c805f011c026863b08c6188431b8053010a00bc90d861a80a718dc04b8773068e118c3d68053024203dc02c863b0c4200dc05c90d322ae0b5c3298cad0d2d02e607b8059009a18ec938409780a61354231809709122cdc03a409780a613546428047009a18ec23186210cb6195442580d501da18dc194856c80a71354023804d0c76118c3109351012e42a46cc865b0caa0d640298265103202e207bc047009a18ec23186210c6e03dc425810126a2025c32d80b88203188407b863b009a118c31b8047109600bc388857303d24e1c02c85aa81ef1354642804d0c76118c329860f0caa099468b8489166e4b8c03a80791ffe0be417b8849264d03c631d811302060b2206ac4a908e5033627d9170808f013406a884b08c6016431d835709aa1ffc078932705964fbc06681ab0626011a078c3570ee6361464280f1009a0354425856708c60dd42df80590c763d1c2398e6f25ed03c602680d508c60dd431d862105fd035632a9330818f118c1c18b5a80b3118c31d805909ae1f2a03ac075024902e62b68b0d0951016626b804d25e64cec6bf86551096169c2c78710809b013402c82a1053e0a7426a90a90ee60354092404d80b20a8414f804d09f617041f780f110ba00dc09283270d6d013602c804d0542118c078885d024a031c43f405980b20a7c15088bb06ae0a7c1508059009a271409280f726a10166026829f053a03c402e805f00b226e406a865b09ae063c05c404d853a0a7c02680f109aa0352078c4630b8202841ee805b04cd03562318b370cb613f44dc8d7f115211ca026c0d5009a134c27a87d6809b013414f82a101aa00dc3098f87053a18ec2ce80f10cb615cc2318621024a213c2478ddf0cbd03c614f829d0c2618ec2318621197e32244279414809b03543098f8705420a7430b85bf23aa0d3c2c089bd109e013206ac0d50b7e1eaa06ac0d5053e03c407bc65b040a0992078c4d501a2033423192fd0a3a0e0c41c40d58c26450427a8d910542184c31d84630c4203c487c40c785420a7413a8d8c8173117c4984097868e42a2029c3950c76014a047c2a1006218ec28a8d8880eb18ec7a180538706)) (q (ReplayFast.packedGroup 6 0x379c138807b1b860b4c15c8dd503423422030c6570116099c130832100c235a4702803f219e06c2030c0611ae6383c01f81b11bfe4aa2030c2710bca287c11c8d651aae19cc0308d5b034233b2045c05f052d00361cd82f50bfa1874301800d0816103421a84af011610744e082cb1add022e0eb800d081a17f43018409086a102c257840f01d61874310861f05ea35b41838dfb1c12388470f803f0472271c0e68a5917a222049eb8468801b0bd430f861d001a35b41c383070b5500360eb800d05ea08241c3839105be053c045827f02e219f40d8942d1a9d05c632b8261234646b40b8861d0c4208e49e981971b0219ec70e84931b26225429e841d150105c66a78d53046e2032045c3010cfa468c8d6808b1ac6353c17280eb046e09ec1448d72811708e49e981971b020c649cc867b1c3a0dbc6c384931b26101404582f71b2d053e17a800d03ae08241c3839105be05c40f191c304fe053c69c4301829e06c4698427f81fe1d4a0b8c1710cfa04d40d8c239119905c6142839123460b9413f8d9f1b4619ec70e83192732124c6d8836f1b4e06c4202808b0a7605c46da42e59ac6357c18c93990cf638741b78d65092635bc202808b0c920bdc6b9427f847203ac13580770d061b7414842098b060bfa0ebc61d0c3e075c2c185aa83af0e1c63d839118ee0bd46318c87001a187c30085fd0c3a075c6338d270512082411988ca841319ec9cc8e1d14fe31fc64584490362205a0ebc2f518c6003430f861d0cae075c21d8c6f00c20ae413082e5059d075e30e861f0b560bd46318c870c06075a0cbd3d31b0500361cd82f5001a318c6b68135828e33b2044c1a50806078470e400d870e0bfc2c185fd0c060c1c0448c7318f60e440348c77063204d41198c670b2a323c202836f23ca003464584af034a0b2c291850e826b02241c88c7705fe0e1c63d83070b06187c310819718ce4f4c362925b1c3a19ec6458a7f087614f41898134832f31ec1c88c77063201a463985830bfa180c2ca8c8f080a0dbc8f2800d191612bc24b8a00801b180c0cb800d18be14f40ebc2210595065e0cb90ed18bd02261c382ff0b0600fc1048dcf047203ac13780770cfa1a0c8d686dd27a6360c2ca8e0103ae0c046d18dfd011209fc32483891a8108261c8803f00c60bfc1c383070b060c246e6826f047203ac03b867d234646b41818ded27a636042ca8df1080a0dcc1048a7f0a7a34fa181c1a506050c2618c803f0b061874310823901d601dc33e91a306e20dac51043078b06321c6fd8391007e08e40758deb00ee0c6433e91a3235a0dbc2028e210b2a363c0ea91de8607100c0fc4301834a101c0fc42ff8c3e18742d542df85be31dc0258c6285ef196414481b1168e05c217ac2f705e90be6644820085ef187c310839b24860bdc705813f01690bde30f86210a3e33041cd814d1a190bd61cd8c870c3e1884174851f18a50bce4f8833b13c10b9637c899a85bf010401f8d5e85a32efc5a242cb8c3e187431083fb14fe07d45df8bfc858f1c144dd41e1a4b6078204ad34b01290b0661e85c718810abe61b89cb18710aa64cd8cc68547187c1b642a18b06150a072c0e505210a6627c917a85170b444e1427d8e0a097a13cc8ab1fd9066e0cd896484eb03a46188c2d0b362ea2132c07f111d096e6ed93a7014f007c053809684870a0c82285e084831564529423f90e607ec33242298c320a648c8848e80ff01fc3218625045200bc5478229047e118c160423f845200bc54184cf0c8d08a632384cd169608a432386430c4a42342cf8647047e12ec37c843b18e21f3211fc6430c4a191c846823f21be0b0211fc647047e29ac10c423f8c8e190c312908d0b3e02340e181bd023a0862114c3550c8d088e18287808433133458741e783ce327a03dc07b214d085e03d8ef2842301ec13e413380f604ca104c07b1165003603d800c802b01ec00a420780f642220fcc07b193107de03d83ea83d301ec95141e780f6198a0f0c07b0d3906e603d86a4835f01ec92b419d80f6199a0c8c07b2301063603d8d58830f01ec8c14171883602fa0b7cf0f0455055619d81f50aad0526142830c826b2dd47d08b4a815f16fc05785b080230c5400887530b764ac421e885882631384001412f80060b3208ec5ad2585044e2f8867881d304bc610811d00f6044c56a829b025e308425d84dd09ca138c5f98c17179a47d4317813908a6047c89d93830e661cc428585090d521bb439b86e90bf6054c0aa82b32222128c15480e904f216148b94113825e044c610412f94fa04c460c812f12da2c6c0988c19026a2e845e685bf0c3e194460e824b182e132432387990cea169460f84230aba167c60d413582623064457859f0e06002460d8c1717e61e8c3cc8675025e2e842d28c1f23163072098c3db16c6005c09887930c8e190c1db8ecf099200bc5e641318eb644c460e412f810e25b208ec00316c5044e58d820f16c5027e09d809f0e2a10a2081c9990b5503b6567825113fd035627c8f75223e31c437e844d17e902d666f8c53028e3302056c0a319c9020e99f818d256102064218145029e397a03ec1f5143d01ee06a807b0c860354314882901aa1894467807b0c8e020441e8651053a01f446484cd0432221a040c41d01a901fe20e864680fb1fac46b81f5022501ee42987930eda) (ReplayFast.packedGroup 6 0x10400a403f88ba360201ec45d1b0e30946c54015828e33fa006c00d073600340028447007a17f430e86210c0600fc257801500f616841c883fb0596022c03180eb046e01846c18d811afa09bc0444061a1a601848218d5f1ab602246b1408b9ade08dc6c990d300c101ee00680050bd6387c01f8dfb080600546ec81a504de00f40758063001a00142f18e210b42084403d85870082363c0fc90d300c2116200ac6030bfa00fc257800d000a10dc21e84470896005401e8063011617ac2d080911c3e37ec710840701d609c4686849d0346078463e40918c42187c30e82d110da0a2c165833b17b2024426184bd19e60a9416740918c3a188460292cd1789022e30185fd007e12bc002800d002a00f403d84470c3a18841c883fb059608dc6af92371b0101ee1c88dea807f0e1c00640398c4204a200ac5fd0c06005401c84b2802b00340028015000a003430e86211692371a01ec00d000a17f4301803d190e12cc00a403d801a001430e8621169200e600683851cb9005630e8621088e0b8a006c00d0bfa180c25c400d80720034686803d01d6018c00280390bc6196430e862109ce148c2a48cf71a12344416b83f9061610b467d872104de005201ecc57007317f430184b9000a195c2f685c50c3e00e40f78201248600f401f861d0c3e2ff43028657180e20ac42b8b15047a26840d6826302d6028c5f8403f8c3e2ffc2e285ef00fe195c3cc8771181100f600286570bda187c01c859d00be0ec400685e30c3a188401f8e17191637f46c9826d07ee08dc12986df0b4201ec2c2803d17ae27c203dc61f0c42189c32087930eb627cc4588a14807f01940d1849d007d017e20c8c64807f00142f18df718f6360c07983f904da08dc0c84039801a001432b85ed0c3e00e401f807d0b2a434c2cc826106da35bc24e8d62807f195c2f685c50bc6196430e86210b4200f401f89f1188e18ac2a88bd713c2286c33b87670b16162417d849d1c2e09b436f403f8c4227cc2d083e10c821e4c32b85ed0b8a00f432c8443007e117c33b88ec807f26741d989e2807b187c30e8621142627ac558864127061e4a01cc0050b421874006861f0c4200e44fc89ff13ca0f8408c88e713aa0ecc4c74039800a019400686570bda01f4869859904c211641ca803918c635a46b78d531ac6357c07581a307f2400c8f28e6a8073187c1bd400d8cb212ec2a285fd0c3a188430184b305c5001602f803905fe160c002800d0c3e195c01f82011912074c03d80eb007a362c13693d114f21b6c148403d81d6195c30f82011912074c00f9243143e160c310808b00ee00f40958ccb019a094c2c98cd4811719f434191ad0dba4f44148826b1aed01ee01c86570c3e00fc1008c8903a6098c02f8a1f05fe160c002800d1906319c2f293d1191e1b142c9925b0121017e01c82ff000a003430f865700fa0804131805f1906319c6378c6b04da03cc2c1861d05a60aac3bd86c514f2496c36d82950bca323c2c9809080bf187c31082370a3e332c09f8cf0807301ec01f81dd19d6016c02f803924b20bfc002800d0c3a1f4c04582371b1632846c08ccb18da0f2c34887f70e4e360c0a688a50b260e2c710408b801a00fc92c87d303ba33ac02f803905fe18746418c4f18ee31b41e586910fee1c9c63d88a50b26323a03dc03f24b200340ee8ceb00be016c01c82ff000a187450f87d300f6320c6278c770bca31b41e58c8f0fee164c63d407b80f6038c65b407b8b06179403d8d811be2094c2c98de080f7160c177867d0cfe468c901823118da32f42c98cae807f001403e8a1f05fe160c0068657011600fc6418c670bca4f4c64786c500f6164c92d8267012331ec9cc8231270100fe17f800500fa287c0458583001a195c075803f1b1617946cb807b0b26099c6c18cd10cfa468c95482311b0e0c846c0403f85fe001403e8a1f011600fc2c1850d27a5022e2c18005001a318c6a78d6904a617946b185931ae501f603e8c63046e353a03ec239038101ee17f858300f6001450f85830bca0a8c6318d4f1ae6094c2c98d6280f700140068c831b1635a4075823706d24f4a002c61f0c3a00142d540618c3e195c0ed82f8800b003430f8597000a08040308c8318c6165464785e50fb22a22030c597000a003403085950c3a187c1008583072a01ec03e85e51ae6388411c803f13361bcc70084bf11b101f62fe8603143e08e46b684b50c3a1884082407b9c3637dc6b48271047200fc0d8867d0d06468c36e939901ca38141908cb680c3187c2cb80050402160c006859500c2053c6fb406185be03ac2c180611c0237c46b982311bfe06c2030c2710bca287c11c8d6300c2357a002c583001a187c30e8603000a320c2ca8c8f0bca01ec045839518c6321c03e8c3f0442107203dcc830bca09c463d80f318ee018611891bd0e190016006861f00c601846fb85951c02179450f82391b7a358c0458005246e37846578dcf1a060f2c0d0820680c316542c1800d0c3e01840a7807b1be20104118870724b6480c3428c6d036232f40028d7280f703ac2c1861f0bca287c11c807b1aae36ec0028091194d01ee30e82d30bca187c15c807b19da33fc0028091192d01ee138861f00f6356c6e6800519ce32aa03dc5e504e2018c0d08211040e085c03d86731bda0f0c18b86d11bc9053e075861d1c36))) (q (q (ReplayFast.packedGroup 6 0x1da0b6c00311ed020e0018920801b1f7425b840704e20032002c005010505ae0028d1c82cf00146a840a5800a02920b1c005109900ae002802a82c3001440e414f800a2d0209fc005123904d600288d2826700140f6412b800a452a08cc0050425045e0028444822700149cb4105800a4e8207dc00521c903d60028a9081db001486a40e5800a3832071c005108d037e002824a817f001499640b5800a4cfa050c00525cd02460029156811700148864029800a43ca013c0050c35009608f89228027044c01384e300060094166802709c6000c01286610e460d446428da5024616a427d92650132168c87f821d070e05a49b085df162e2c7c5bc822f098a004a013cc8501d202d40138029012202fc0454091804e02d4498408b804e02d401280a1126100a601485c10cf100a64c684fb12fe015426f85f3004f3abc002802506a213ec0138491091e184401485bd05a60e841cd8f4915222aba026c4ef0d6614ba014c0b509f60d44013848f08ce009403680a301bd009e0138005190a145c026802d004a0d4405a84fb0b3e16f419c8d710d9e18f404c82d303b62c640ef86970c3611f410e841f070e00a44e08c4713923f4484a849b01d900a6321879b0eaa2c7c7e78478804f321401280290a2e013405a82d3011617041009051004e266a045c02506a20b4c7e88035024613ec04c90ff1d52050c813817f236901361a8804d09f6022c1f7835f07362aba045c0b50b8216f4048404d804a02d4051808b0b7a0132045cc8502fe009404540df804e292a045ccc90a2e2c7416a80d3011503360028ca8816b001405a8ca91d5e02d6012929f0b7a170405a85ef11f902d694f85c1120902862f7892881230094026c471004f17bc5214025804e013401288f6804f013404885a705ae009a048c025012210f4026843b087e045c6d291a10c3202d40b981cf0352028205ac025012210f4026843f022e3694271812321fe08041b6883a81430b7451c404d804a024421d841f06a213ec64288a1009a02842448161016a046c06f80e90402145c066899b13823a1c83181471f75033658f8533162d02d6100890506da145c0cd841d20c502861cd8090809b0244026839b1f2d01360028091087e10bc9f080b90b7a009427d916923121972013c59f01220d4427d839b09120fb47cb4025800a02440268025073a138c16b869721ca13ec2e080ad124100961a88161004e00942f94027804e2c02026c04d09f60d442e083ef012210bc21f92c302ce372c12382490f6a058c1988cbb2125013605085c1016a028c2d9804c816b024427d83510b820fbc21f842f01720cc48c48f868143024427d85c106a20fbc43b887307361bc2048c35109f6321405a85c1155e1c14048821d09c602841ea85aa817f2c7c146892481430d4427d80b50b822abc05082e70b4a02fc1028005256246ac9449386817f02d42e08aaf06a2028419f80311a7618447c340918b3e02d42e08aaf01420d4427d82e707de0cfc198809101ea138c382911d165e037420a80e308fa09cc06680bf25860b5a071c48f07be208a066caf504aa322205fc0050d2e4b242c88812816b19e41a440418082012c73440ad800a46aa048c6190f6e0154749408b93823722044c009083901f608f807b877a3aca03bc0050cb900363ee93e5001a06640c34061800a13e40e185c1015a4394051887f22e2464c93c403f8542301201ec005111100e60ee8d15049d00560028426801b03cc0db8530800b001430f8657001a01441008ceb03ba2d42006c00507420054174800d000a187c30e86571ada266c3828266802b001432c862102f6195c00a8267001a187c30e82a8801b0034002803901f6196430f861d0cae1e9438282ed05ae3e5437c40398c4200e401e8ee4807318840028659007e00f401c8cdf073e15341aa403f8742001201ec621000a196416340158e0a0012006c00d1b8600141c783a1073236f46e38dbb0dfe1c14653400d873e00160308015000a17f432b8603001a17b41cd84b4801b003401e80050b421e1201ec5fd007a1814164861d040600fa030c60500f601dc01e85fd0592018203dc00d000a01dc223840d017d01de00680050cae17b42d08779220d01860028447001a103488280bf062600fe30f861d129500f601e839b000a00f4223800d002a17f430183d8807b005400285e30c3e188432b85ed0b420ec479285cd21a6098400f803503a60a8c6318d691ac603ac6a98d5700c60fdc13582b919da356c0d0900303d247941e1836505be357c735831902650056002861f0cae00542d083870bda00fc1d890d3007a318a01fc0150716321c1c38c830cb2181430e8621007e317c2a6852b00c20c4c9f483a90bb501861c380050cae17b42d08785001900fe01f801527ce0c2c637403f8bfa181416480150c3a080c9f44015870e00142f186570bda03ac2d0838b070600546f58e13008200fc6b6845903620f043418e090dba0a4c1218dac807f00142d085e30cae1e2422e8d8e802b005417480050716187c310803f0402490c05a812d00c2016c242406181460ee201fc015000a195c2f685a10c3e04d4121803d84c20db200ac383071600fc17480eb0c3e188401e87250d02005403b80b50a3e01f201fc0050cae05b42f6403d800a03ac2f18015007a00142f1803e802b) (ReplayFast.packedGroup 6 0x7bc0ee834903fa040c0788a3a8207107403d40d78c7e040c22f40d3926602c603680ad0152012406983490162021c09d81ef00fe1e4c03e8b0e816301fc3c9876d0e82194408d829d1b964b0c9a480870b3e03a4124815902ca04ec0fe8a3b016202ba069c06d06a902de0368348816b167c02440b1a4a2368460440a9815202b62d28048815301b402480a9128a16fc05680bd160902b6043859f169603a4069807f0f261db4395866b015d02a60368efc811f032c328822280db023c03684f7009216f40568a4c811f01b4058804880db01b404780490b4a034c030800d130626044a7891e811f012403685a5011e167c05080e900fe1e4c3b6874101522e0462490d716664b7486d40a9815201845bc880716f902a64c0880712f9028603f87930eda2ed45dc8bb326162c2c11e8dcb1679023e024813b00da07f40fd808f0c7601244a28933053a167c44292f8811f0124023863f00c20a645828651053a167c0478a3a80db241c036808d94be2a4c526406d920e13e4024813b01a6070c79f8a630afa02b403b80790bfe45bc05440498092005c4bb4049823a012400b8c3d188202340308c2701d2028457293af0f261d0403680d700262f7a036c017184e2eb40c8806c8143005c0308c2701d2310461e807f0f261d0459392c302f605645ef8f3b01ae2eb2046c017151901b60d08bfe8093005c0368afb00da005c0248061148501b602484f9014202d400b86f914ad012600b806d011a02dc05a811701a601cc0748ae5118e30f45d68bdf0c52132422a86450f261cac3a08f6b249a423c79d810700920cd4283815d0d6206742b087da822f01b40468117023b005c5ba41178b7602b49e292c2816f005c613408d802e2c9a036c0170d79012e009845e801b2674046806d0b4a287c02589f30fce13244788647010e1e643cd89e30cea1d54006408d80da169450f804b0a46004c004808d0a5a27f429980e8811b01b42d28a1f0096167c0098009083a191c3cc867513c6108c2ae8a1880db005c50a404b91e2283c02589d100c22a4c4c4404b933a034c4788061141d005e2f7807f0f261d6c08b801708be07bc8988980802f17bc03f879b0eaa1e4c3a0875b00960234074846308ce11440ad84fd0312005c8988577066612b408a9117023a02dc12c825d1b9601b200bc15b002e07bc87c4017811a186402581ef02b606242dd85ef00fe1e4c3b6874101d2114400b856f0c7e061c5be855321b6440c0ac823d05c216cc2d5822709b506260468611197e012a05bc41d016d0476046804b08c6107427e85ef00fe1e6c3aa87930e821d6c0748451226215dc19984ad022a445c0c380b796ae2da4282804c811b17bc04680b703ea274205bc07f0f261d6c2bb8333009644c404684ad113224fa046c07f0f261d6c0258117011a07bc2bb8333016e4eb408a84ac816f01fc3c9875b022e02340f791310ade24b49618a6b034e047200bc0b70312005a05bc117167901ce04e8cb0809717bc039804b00fe1e4c395875b031202dc153821e8313045c046811700fe1e4c3ad81ef22622ed20c3c117011901ce025811700e62cf2025c04b022e2e42025c0e9161e0a7403f87930eda1d043ad818711062fa42a9919f075e440c0258337047a09dc170846125e9061e03f87930eb644c45f4411782b6061c08b85ef00fe1e4c0ad818700261db43ad8b0f0432047c1de82eb1661061e2f7807f0f26062425681f50026061c0ad84f70b8202b4470418980263b920c3cee50bde01fc3c984ad03ea23a42f7807f0f2612b40fa88e50bde01fc3c9872b1ed603a201ec6970079058687790f881af132406b415b94be005c03f87930eb6056c968913082b7297c00b89011526291a059c123275902be51282748147333c1fe83f0813b028c32982670e0a028c329826124aa099c04e83b30d2e1b0c033826d238e02bc0c9831322fe02cc3c38186815f0c2c67e80790d12056c990920d0e260fcc0c340a38146195432886bb06261c140c440a38d2e02bc3378079074a203c034826f241a028c98e815b26421bdc1f984151bea06342f287ee81471954328801301461d1c3f840af8caa194c328830b031248dc0c980a304ae1b0c12291670d9a02cc8bf874d0fc602bc2f192d7031a0ffc36c40af83b2091490a83f311690186030808709f236442d280fd02c2167c09d89cd015d0586030911f0e0613e46c881c326b61c140d14061a44e2d5407e91fb00c2447c19e8161011a06b420681a482c3070c27c8160835b2d541eb80fd09f2070c91391fb067a446c0308c4313161e9c5f792c71895069622480b905a5068e8fd922701fa070c35f893d016607cc3a68c5d24ee4da426c8b490bb902ae0f7808d188607d417940298b7614dc014853f01564ac20cbc4dd000506462498ae5118e2eb431484cf0c821e4c3cc879b0e561d0433a8755096e1f749f289cb0b92172c281819901de31840d781b917be469c3a58511228619a479d417b88de05ec0cb802f0322083c5ba41a181d222049d84197832e083c5b24197805e309c0c8cc4317fe2eb420e862708462204895417b8bae2f7a0b9cc4118922fb4328817323aa25020b9cc8d0e06169c0098173008e372c961823d02b203a4156817b176e2f44278417b80fe1e4c3a08aaa82e7323414e8651047e375a0b8c5c109ee)) (q (ReplayFast.packedGroup 6 0x3c2010d3cb008500666aa8c04801b00c40f840098012008400c800c80430064004834301ad003600680f080373afc2748ec48033135c0148019059a264200cc0470b4e00bc088804700360d7400c804d005e450427a84d3007a0404090911f03863b341a7401b808e006c32d93308037118c017863b008e006402980570b02159c2b180612152014c4488019008e18ec092801b090600ac34780210b4a0e3c28e80b50bb206ac0394061a662011a02bcd1503fe04940458655091d014e448802f023603c200cc04708c60d8c0598018809b00bc0574047805e013427e804709ae00a447b404d808e4bcc26b80c6808f00bc078802f001b003406b4019805e035a006c019008e0032021c04d0a8d0036002800d008612ec057865101be03542e1404d8dfa1482023c005008d012600280a08033046c002c00500c2027a005c32d077d001600280e900da033403f809b003200340248553075e027c96180530536002c004804d020611541e6871b0eba1cb489992228017015c03d800b10f901b60748159019a01fc00c800d00920ebc04d806d00120134506844080db01b402b807b098a1d3a00cc09f01d23e6400c80870b4a01242cf8107016a025c31d8088812f041c024863d01624b0c0ac824100fd006604b8583014e0bc400c40a78b4a0124043808980fe0224054847700a5026e044842300d9025e2cf810680f301e484c408581fa025c04280b6812f04540e18ce501fa1c147a4806105a62a4c0784085822a13d488b847b010a045488b84df06b2025c0e290ff04d1025e26f911709ea15341c98f48810b070c0988115037a0c2c88b8359068e485c41f87af01a502067e6813d204501e684f84e91ff901d6271800280e702044218ff102863b2a02bc06d0a0a01ea01ec05d00e900a6249809a80332874648401188c60c8a002c09f0092169400685bb002210f42f685c5000a374c06293ce800b169400680110b7610f42b5872f000a004c07480190f4a02dc094895b2286013200cc0110032036c2dd843d086600a4185800522261e9401e4029887a0014189807902e2072200cc5bb002210f42f685a10ba616942d08011087a00142dd85ed17964e1c13180570b3a1fa40694011803200a4958839f089610dc87a85bb061e0c54008869704fe03d41314029803216ec8d492b1086e112c16990f50b7602e418980291bb6072442781a7014e47ba014c5a5001a154c03980e9009a01b4350807e803316842d285bb0bc6171400c8097051200a418a8d470d6a17843d283f308320b4c155854f05e24efc12d8073013a01dc0c2817d010a03cc055826b031a392c3d087a88157003442b80ab1ad500a604b830b0b7616842e285a5001a1ad43d2869700ee00a42b480f522923854062c23d0699025e2d086b5061e0c4c2dd85a1018a037406d9045104201dc01481c900ee03d40bb9149012e4acc12a40c5862643d42dd8117013a031407a814f0506452208bc5d31bb500662dd843717960c4c00c85d310b1006604e80770032060c3f69148801b00346214111801a11c2005c00d0015041e0068c46820700343d340f1801a292a06bc00d1209034e0068930816f00349e440b5801a2f42058c00d26ad02be0068a5c815b003426840a9801a2882050c00d1531027e0068b8281130034626407f801a2eea03ec00d166901ee0068c0e80db003461a4053801a2bc2026c00d17dd012e0068984809300346254047801a06ec9758c4280730b6446a401785820aba006c0490b3e01242d280e9001a012403d8017013e01b403f879300722c7c27e879b0eaa1d0402586a7069207ec0438089008e0d2c24f845b0e2e14140d98367009a0e944cf81210e6a2104147404b81d20034024807b00da01fc3c98039163e1d040ac92510026011e58b8047024e291201cc04900f6005c27e806d1b3a046a00bc933001a01fc3cd87550f261db403d846f015201b402480170ca2372c01c80530b7e16940b9841d0096496403e80a1015e066c3ee407d89f60d7419891b48073003403d80a900920a746e582f1094e34a41648609007210a2006c07b01520124006863f06ae004c09d81ef016a02dc2d280090c7a09943c986e301e2027427e822902be21dc19c8873004d01ee05a807b151e01ec03e8049010e25f203dc07d00f602c4024800d015a1694043892f01ae24b2056c5a5152a28dc54b407d80f601b402482650f2604ec0f78b1f00fa2c3a03dc0ad0092040c043813b03de01b42d282650f261b8c06980b1001a041c08891bb0da601ea088c11f01a5041e13287990ed21e4c083811100fb132403e4111985630bc7758adc820f041c61689b515c1041e264826500fa1e4a081c0490b4a02c400680f19302260c4be80d7936a247a056c0b100da003408d80ad1db6240451b890281a701b4069811b11f1034e03682650f3219d43b48bd90162012400685a514b22b24069808701ae12dc5f38eeb17c5035e5c58eeb1719034e00680b11592296413287990ed225547758952816301b40548049001a005c31f82ab00fe1e643cd86750d5602b405880d31b960bc411e859f0bb2434c06b812902222f6452c8f7f1eda019c1a481730bce133c11b842103ee055a06bc0a901a6372c14e934905e2194405880ad00da012486980f10502035a078c63f047a0444094807f0f26) (q (ReplayFast.packedGroup 6 0xa401e803b00a2491409493910e0a147c04b89bb10a213e4019804a80a3014c00d8029008a3a3c328803d007608cc741805b1a0e167492190ef04020144096805903a6077475881791d3246647174053803600a40228053007a147c74182331d1d014e00d80290076009451f80932722043405382c88097147c06281bf00ea00ec041905e806701841c79238803700ec014801b147e1c14064803d2776012c15c802f21a608ac12f93151499006e0148045007a00ec9dd86f700aa002404b802f00ae00ec3fd90d3008a0234761801300121bdc0148e590036033c06480dd044a02fc75b83a309360174062873506b6097a00dc03b05721fec869808d003a002437b8045005208ac0828035262a03a42408011027e00cc060938d0196036c052801b00a64d8c73340038006023a066c00315e500160878004818f000c19540c58006294201cc0030071030e0019360806700cc00240b98006030a05bc0030bbd02d647580048167000c21c40b1800626b2035c00300d502be00187448157000c58240a980064e3a011c0030045029e0018304814b000c8eb40a18006498a04fc00314bd02768ad800481374364002409989ca001204bc64b0009024e31a8004812318c4002408d89c60012045c003167902260018b56810f000c59c40858006072a041c64d00090206327800480ff000c559407d80062dd203dc00316f901e60018b7880d3000c57e4055800a00f401d93bb1d061bdc32585a300ea059c00285a321a6097c02a9261255e05ba02bc0a5002203b2022c069000a00a402284e30b4e015c9dd807880af01140248239000a138c02b4079a0fe051c7e1406d812205ba033c0c101ba08aa022c0450092001401d82390c9a015e82f81471f6d0116022802880a3001432587c70b4e044c0ef80572199011600285a70a3d00a6002803b0c9a169c2d1807900fa01447c4802900ce390c2ce8205008a104402482371ece434c15d8c8880cf0014014807d0b4e43ea014c00500a23e2403e803b0aaa192c66e808b03b607747b38f6f00ce01b4721838f07321aec8568f851f063d2c7c78e1d01de0664201802880db01f40ed8f6700d308dc0244051800a0144721806d0aa90146002807d0b4e01441028005071e3e141fe806923fa01f42d185a903a607747b791c900f501a603e8fe51ece09b435d8f4b01de0e3c7c28069035e065479e407d809200147ab80790b4608e41198e431ece434c13e407b8bb23e4203cc003000a169c10087951ead01d600181f514ad01c600284e3003a12441cc8e43000a138c7c6806d828e3cf2031c0031695018626e800480af15fc09590e90401014e7398a3f1e95012e00182cd0077012c01d8c93204500ee001800500963a9403086350556018c6e28fcd057a051c84e84e509c6072c9b0926111f605fc7fe8f23021200ec02b90910b46169c029822b0632001c6ca92e504da079c08981d52099015e0258ea51f9a051c1c5909c809701b4811804b213a05147e6404b800a015c382806d072e138c26e80811eee013c9c892af025243fc08590f70196026468c804b01d101b69228f771f9a05041d0909c80c3000c038902300ae4d84036806080e301c464940619f9a00140a3909d09ba0182036c07125ca08e493a904c80c3000c4794057800a139484e80571eee3f340a281471d4a4914811405782823f32026c1eb04bd012600189d0808f000c5b6403f8006071c0494025859a000e00280030c9a0014026803f041e009201fc02f007e0124026916b0f1e02143f2804704a101360308005007e012409480571ee6000c07e804d092612747bd824d0742003a030c03f009204a479b4047805e00fc11a804680af00141c58002809b00140cb803f12c90096024803f0049011e0a4822e807f001401f804d041e0c540e180cd009206cc00184bb00c2015c0238abf063a2b2202bc005007e0184026820f062a065c2d181c3019a194402b8049000612ec5e38c051732047c21187c91eee3f345ff81811b224b62023c061009a0c5401f81c3019a015c0248047027221945c84061800a065c026820f062a070c0248bd917f2011c570403f809200dc5f68005009a083c18a81c3019a00dc2d38a1f007e047c0238abb02aa2b8a01fc005006e287c2d18197007e2b32026c049161e0014026831503862c7c08f81970b46169c0308b0b164e33845964061960e2c4c0aa89b2809b0184026808c80c300140248b0f154a011c0cb8b1680af00141cd800280a7001425d839507360f92026c09d01f5012e1dd8078809301d40024047800a18bc09c829b000612ec08f93830d521bb40a98311056100de2d480048057156c50c401d800a13f427a8003039600ac327860b006e00741cc81688057001401584fb09fa33642d3865b0bee00da015c00509fa011c23f802b02d9011e002800309fa13d40e5814a806f001427e816c805700142d3802b005f168c002402b800a00bc00e865b0f561954015863502c60d1c09a8036805704bc002401d89122bfc24691e3005e00ac01e80f90cb6007201ec5a7000900ae00291e3005e00f42d38205001a00aa01ec00515fe478c24680090b46011c29c8cd9019600f2023c851091100f61d1838d018100be59b8359091a016c02a88508057020c0024029a3ca400a002c04b0052001403e40298092) (ReplayFast.packedGroup 6 0xf403e8001000600bc034811912f9000603e800100c6000c0178049010e047c0aa4003807a01f40008063023e012400184cb02aa027c0558047002a022a001c1f524fe1d843b187310dd23a82000c0ab00363234000890700620074001849106b2122c26d8005003600bc055803520650016000800d0155000600d8031003a0004001849108f60d64245802f015602f4059818f006a006412e8a9e8007001400180ab0ca2009c01e8359005e05aa002c0ab0ca2009c01e80030902044c018801d000211ec1a38359005e048400d89c5000a046c02c82730071000e08a8001005e00c400e80ab091211440748007001602f4091801b138a00d426d801903de44940ac8273002e003c0018a3f01c20024009802f00f201ec120808a801300c400e8489002611941df8037003600bc2ec8009000202ac00280210a2e005c05180110e160194044813704e217940c64017806e006c01785d900620004004801d01d202ac0028021007a004c228839f00e6005c0088079008e36e43ac873f24a2436c6044019806e004c01e80ab2066170a005c031003a12242339269000e1864013802f0156006c57a800b01b20bf411582c8801700c400e80bb0746000401b8013005e002402189e904561d244784007806200742448465022a000401b802f007a00241c7838700be000c0038d0700ce00a2003caf5003e00c400e80090912119401780c1070e000402f801307720e3c23380370156001c1398073106a0042003c0cb01a201647884001805e00c400e80270156194400480010912124430c8465248a001c007813f014a0302003c031003a0004244846508ce18542488027006e004c01e80ab0ca203fc0358007003e00b402c85c3017a03da003c031003a000424880ff00d6122430c80ab000e031c16e40078156008c5454001804a00dc0098359068e0d5c199802f0002029434680b7001203a40529105010a02cc3e1801d0916182c01b8619005e001c0d4910100360b240ed800b043600ac01f90630d923a1a003c037001203a400980a9000e002c00e848b01d202140178451002e02841e8820c801702242828046800f002407480a5220a00bc0d9821b0016006466184e9000e00cc31c804680672fe4606806f17fd001e4df8ba8800300941c1801d091600dc233801306b20d1c1ab8009066600bc22b83990356449c29083f30836443c00d81d30002082c0ed803321a64c549b18913000e02c401d803f83ea005a01dc2390017392472f81411d95001e9df8009000e15dc3b186cb016208ec07586c91e6a246c65c8ff8800f2ffc00b91b720ca05347444001803a0094245860b002600bc00480e908ae00fc00d80370356148420d83f301ba034489384670a060e641c885230706186430a861108a20d641a3835706660b24057800702b20b640ba813303de012400083a70aee005c01d8ebd1cbe002c765403b846e005c0a6908480030004038803b078e390411b8f648077039c04a400780b24c62002c005000d00d615b800680670ae400340318106001a013c093003500960038013068e1754018803d0902017400e802f012e00dc0b3806d004e05ac01282c900ee229c0b085c2804f001c08985d5005e009415a8077004e170c026856c80630efc2ff40298e92350c039401b804a001a007c00701060e8a003c0070132003a008cbb31772171c5da400f805e001c030801b0126001c014856f011a0044007859d21de490c1618e0b0c32184c0728f48801f006c2e780110066024c003808d07420e6c1c586970076003c7d2901f1cda4084020831907ee067c7a480e326463c041e58c6d0d161a448f287010e4e39ac1a0879f093a36fa007c0070052023400d8093006600441cd803b07421a5c2e780351f963ecc968800f1e9206d407193231dce00c47784035805200cc0088007011a006c049839b00760e8434b85cf0286003c7a4842503a2038c9689323036a3b9c71480319b2a0f2c04e80cc8023006c04980c3002200dc05b80a5000e02342e7822b006200d414f912908da009a019c395000d00a601e807c803700bc0248007011a0184044806300fe0a6c317813927061bb4159821500f1001e00d80790092001c01b8029050a037405a822d006a079414390d300fe0b6c04d80c1007a00cc1cf803b22fa425c7e990a309362c5a019d23d00520a1c0248897076a20b400b8b17092a4822014c0290092001e0038215016a01fa014c0b5045d006e048808080230b1415f829d015d002e24d8088800701240228029003600cc2378009011a00740018e8f1d8639640058523005e31542a6803700963adc20b80108097126c0568c050e7a161c34f8ec7042a47447328a9b00d5002e72c800b1ce602340a28ec28023007400480c1063e1194244400b9d1e1bdc046801d001200f401d80b9014a009404b87d7005e08cc05f8e830022044a001c033011a00740098009003600a401e803b248a28fc8e6870527b6009404b80370a9a032c00187d70592012c683811303ba03a40058519005e314405f804f202e3ea481a9037205a40ac2e8901a809f013c00c8353028a09e2027d0c1028a3faa025c01b007600a404b80250066023400e93db0fae0b2451f8705248a1534027804b014e00e6046801d031600e412f811a8097023400e81508067)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34306 : (runProg 6 (evenMask 217) (s34306,get4 s34306 0) p34306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h24 h26 h28 h30 h63 h64 h75 h76 h84 h88 h90 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s34306 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4239 u22 22) u117 117),Z7367,(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5164 u63 63) u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z5807 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6650,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4584,Z7624,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5296 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z6008,Z2171,Z2171⟩,⟨Z3353,Z6800,Z3353,Z3353⟩⟩,⟨⟨(R Z386 u88 88),(R (R (R Z4933 u14 14) u22 22) u117 117),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R Z1601 u127 127),(R (R Z5518 u29 29) u32 32),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2396 u109 109),(R Z6204 u75 75),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3635,(R Z6936 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z691,(R (R (R (R Z5053 u14 14) u63 63) u117 117) u127 127),Z691,Z691⟩,⟨(R u100 Z1846 100),(R (R (R Z5651 u32 32) u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2611,Z6418,Z2611,Z2611⟩,⟨Z3828,Z7146,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4350,(R Z7446 u28 28),(R u65 Z23 65)⟩,⟨Z942,(R (R (R Z5192 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨Z2038,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6698,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z292,(R (R Z4634 u109 109) u117 117),(R Z7763 u28 28),Z292⟩,⟨(R u121 Z1277 121),(R (R Z5427 u29 29) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨Z3425,(R Z6841 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z473,(R (R (R Z4966 u14 14) u29 29) u32 32),Z473,Z473⟩,⟨(R u65 Z1692 65),(R Z5572 u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6260,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3689,(R Z6995 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5089 u32 32) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6464,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3868,(R Z7188 u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4431 u32 32),Z7497,(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),(R (R Z5228 u22 22) u29 29),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2070,(R (R Z5861 u63 63) u127 127),Z2070,Z2070⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6742,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4679 u117 117),Z7843,(R u7 Z317 7)⟩,⟨Z1389,Z5467,Z1389,Z1389⟩,⟨(R u12 Z2246 12),(R Z6102 u75 75),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3503,Z6870,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4988 u14 14) u32 32),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1734 u36 36),(R Z5611 u32 32),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2495,Z6322,Z2495,Z2495⟩,⟨Z3735,(R Z7050 u75 75),Z3735,Z3735⟩⟩,⟨⟨Z799,(R (R Z5117 u32 32) u84 84),Z799,Z799⟩,⟨(R (R Z1923 u109 109) u117 117),Z5756,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),(R Z6548 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4123 u22 22) u84 84),(R Z7220 u75 75),(R (R Z4123 u22 22) u84 84),(R (R Z4123 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R Z4539 u117 117),Z7558,Z88⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5262 u22 22),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u57 Z2102 57),Z5972,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩,⟨⟨Z334,(R (R (R Z4907 u14 14) u29 29) u84 84),Z334,Z334⟩,⟨(R Z1498 u94 94),(R (R Z5493 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2280,Z6160,Z2280,Z2280⟩,⟨Z3563,Z6894,Z3563,Z3563⟩⟩,⟨⟨(R Z625 u29 29),(R Z5023 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1757,(R (R Z5630 u32 32) u109 109),Z1757,Z1757⟩,⟨(R u57 Z2525 57),Z6372,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3782,Z7099,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z847 65),(R Z5146 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,(R Z5779 u117 117),Z1962,Z1962⟩,⟨(R (R Z2877 u117 117) u127 127),Z6602,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4170 u84 84),(R Z7269 u75 75),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4251 u22 22) u63 63) u127 127),Z7404,(R u1 Z11 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5173 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6658,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4590 u109 109),Z7675,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5300 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,Z6016,Z2183,Z2183⟩,⟨Z3373,Z6805,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4952 u14 14) u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1605 u127 127),(R Z5536 u29 29),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2406,(R Z6214 u75 75),Z2406,Z2406⟩,⟨Z3645,Z6941,Z3645,Z3645⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5059 u22 22) u29 29) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1851 100),Z5711,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2634 u52 52),Z6428,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3835,Z7158,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4367 u63 63) u127 127),Z7464,(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R Z5212 u22 22),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2053 u36 36),(R Z5843 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3022 57),(R Z6721 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R (R (R Z4645 u63 63) u109 109) u127 127),Z7791,Z296⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5436 u32 32),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2223,(R Z6064 u28 28),Z2223,Z2223⟩,⟨Z3433,(R Z6845 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4973 u14 14) u29 29),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R (R Z5577 u29 29) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z6276,Z2463,Z2463⟩,⟨Z3707,Z7023,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z739 71),(R Z5097 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1874,(R (R Z5737 u63 63) u127 127),Z1874,Z1874⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6472,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3915,(R Z7197 u75 75),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4447 u32 32),(R Z7523 u28 28),(R u1 Z44 1)⟩,⟨Z1054,(R (R Z5232 u22 22) u29 29),Z1054,Z1054⟩,⟨(R u100 Z2074 100),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u116 Z3105 116),Z6747,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4691 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1393 u75 75),(R (R Z5472 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2254,Z6116,Z2254,Z2254⟩,⟨Z3512,Z6878,Z3512,Z3512⟩⟩,⟨⟨(R u12 Z557 12),(R Z5007 u14 14),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1741 100),(R Z5615 u32 32),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2504 u128 128),Z6336,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3753,(R Z7072 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5121 u32 32) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1931,(R Z5763 u109 109),Z1931,Z1931⟩,⟨Z2828,(R Z6560 u28 28),Z2828,Z2828⟩,⟨(R (R Z4136 u29 29) u84 84),(R Z7234 u75 75),(R (R Z4136 u29 29) u84 84),(R (R Z4136 u29 29) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4554,(R Z7589 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R Z5274 u22 22),Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z5980,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z6779,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4914 u14 14) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1575 u29 29) u32 32) u63 63),Z5501,(R (R (R Z1575 u29 29) u32 32) u63 63),(R (R (R Z1575 u29 29) u32 32) u63 63)⟩,⟨Z2310,(R Z6174 u75 75),Z2310,Z2310⟩,⟨Z3570,Z6898,Z3570,Z3570⟩⟩,⟨⟨Z646,(R (R (R Z5032 u14 14) u109 109) u117 117),Z646,Z646⟩,⟨Z1779,(R (R Z5634 u32 32) u117 117),Z1779,Z1779⟩,⟨(R u121 Z2547 121),Z6382,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3789,Z7103,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z854 65),(R Z5150 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1972,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1972,Z1972⟩,⟨(R u116 Z2905 116),Z6612,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7283 u75 75),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4326,(R Z7413 u28 28),(R u1 Z15 1)⟩,⟨Z922,(R Z5178 u84 84),Z922,Z922⟩,⟨(R u71 Z2016 71),(R Z5818 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6672,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4598,(R Z7749 u28 28),(R Z269 u14 14)⟩,⟨(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R Z5307 u22 22) u117 117),(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R u24 (R Z1203 u22 22) 24) u32 32)⟩,⟨Z2188,Z6028,Z2188,Z2188⟩,⟨Z3380,Z6814,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z431 65),(R Z4957 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5552 u29 29),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2427 u63 63),(R Z6222 u75 75),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3661,(R Z6949 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z705,(R (R (R Z5065 u22 22) u84 84) u109 109),Z705,Z705⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5716 u63 63) u127 127),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2643 116),Z6436,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3858,Z7166,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4391 u29 29) u109 109),Z7476,(R u65 Z31 65)⟩,⟨Z969,(R Z5216 u22 22),Z969,Z969⟩,⟨Z2058,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z6727,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4650,Z7818,(R u7 Z304 7)⟩,⟨(R Z1364 u28 28),(R Z5440 u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2237 u75 75),Z6076,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3445,Z6858,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4977 u14 14) u29 29),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1706,(R (R (R (R Z5583 u29 29) u63 63) u117 117) u127 127),Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),Z6294,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3713,(R Z7039 u75 75),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5105 u29 29) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1885,Z5744,Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),Z6482,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4066 u14 14) u29 29),(R Z7202 u75 75),(R (R Z4066 u14 14) u29 29),(R (R Z4066 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4466 u32 32) u63 63) u127 127),(R Z7528 u28 28),(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),(R (R Z5238 u22 22) u32 32),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6751 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4711 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5480 u63 63) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2263 u36 36),(R Z6132 u28 28),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3521,Z6885,Z3521,Z3521⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z5015 u14 14),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R u100 Z1749 100),(R Z5620 u32 32),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2509 57),Z6352,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,Z7087,Z3759,Z3759⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R (R Z5126 u32 32) u63 63) u84 84) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5769,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2848,Z6576,Z2848,Z2848⟩,⟨(R Z4145 u84 84),(R (R Z7254 u28 28) u75 75),(R Z4145 u84 84),(R Z4145 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4564,(R Z7593 u28 28),Z141⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5278 u22 22),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2145,(R Z5992 u28 28),Z2145,Z2145⟩,⟨Z3327,Z6787,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4920 u14 14) u63 63) u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1580,(R (R Z5508 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6182 u75 75),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3579,(R (R Z6907 u28 28) u75 75),Z3579,Z3579⟩⟩,⟨⟨(R Z651 u109 109),(R Z5037 u14 14),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1789 u36 36),(R (R Z5639 u32 32) u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6392,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3806,Z7114,Z3806,Z3806⟩⟩,⟨⟨(R u26 Z866 26),(R Z5155 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1976,(R Z5794 u109 109),Z1976,Z1976⟩,⟨(R u57 Z2940 57),Z6626,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4200 u22 22) u29 29),(R Z7289 u75 75),(R (R Z4200 u22 22) u29 29),(R (R Z4200 u22 22) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4338 u109 109),Z7419,(R u65 Z19 65)⟩,⟨Z935,(R (R (R Z5186 u63 63) u84 84) u127 127),Z935,Z935⟩,⟨(R u71 Z2022 71),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z6680,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,Z4614,(R Z7754 u28 28),Z288⟩,⟨Z1235,(R (R (R Z5312 u22 22) u63 63) u127 127),Z1235,Z1235⟩,⟨Z2196,(R Z6036 u75 75),Z2196,Z2196⟩,⟨Z3386,Z6824,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z444 12),(R Z4961 u14 14),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u1 Z1663 1),(R (R (R Z5562 u29 29) u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u109 109),Z6240,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3672,(R Z6961 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5070 u22 22) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5724 u63 63) u127 127),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2658,Z6448,Z2658,Z2658⟩,⟨Z3862,(R Z7175 u75 75),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4408 u29 29) u117 117),Z7483,Z35⟩,⟨(R u24 Z982 24),(R (R (R Z5222 u22 22) u29 29) u32 32),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2064,Z5854,Z2064,Z2064⟩,⟨(R u121 Z3059 121),Z6734,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4668,Z7827,(R u7 Z311 7)⟩,⟨Z1372,Z5459,Z1372,Z1372⟩,⟨(R Z2241 u75 75),Z6084,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3495,Z6865,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4984 u14 14) u32 32),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1720,(R Z5603 u32 32),Z1720,Z1720⟩,⟨Z2485,(R Z6310 u28 28),Z2485,Z2485⟩,⟨Z3719,(R Z7044 u75 75),Z3719,Z3719⟩⟩,⟨⟨Z787,(R (R (R Z5111 u29 29) u84 84) u117 117),Z787,Z787⟩,⟨(R Z1919 u109 109),(R (R Z5751 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2812 126),(R Z6536 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4091 u14 14) u109 109),(R Z7211 u75 75),(R (R Z4091 u14 14) u109 109),(R (R Z4091 u14 14) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4515,Z7543,(R u65 Z68 65)⟩,⟨Z1109,(R (R (R Z5243 u22 22) u32 32) u117 117),Z1109,Z1109⟩,⟨(R u57 Z2093 57),(R Z5964 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3205 126),(R Z6759 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4727 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1487,Z5489,Z1487,Z1487⟩,⟨(R u100 Z2273 100),Z6148,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3546,Z6889,Z3546,Z3546⟩⟩,⟨⟨Z599,(R Z5019 u14 14),Z599,Z599⟩,⟨(R u100 Z1753 100),(R (R Z5625 u32 32) u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2518 57),(R Z6364 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,Z7091,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z823 1),(R Z5141 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R (R Z5773 u63 63) u127 127),Z1954,Z1954⟩,⟨(R (R Z2872 u117 117) u127 127),Z6586,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4154 u84 84),(R Z7262 u75 75),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4574 u117 117),Z7609,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6000,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3339,Z6793,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4927 u14 14) u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1585,(R (R Z5514 u29 29) u32 32),Z1585,Z1585⟩,⟨(R u126 Z2390 126),(R (R Z6196 u28 28) u75 75),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,(R Z6913 u75 75),Z3613,Z3613⟩⟩,⟨⟨Z683,(R (R Z5047 u14 14) u117 117),Z683,Z683⟩,⟨(R u100 Z1796 100),(R (R (R Z5646 u32 32) u63 63) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2590 116),Z6404,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3823,(R Z7133 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z887 u22 22),(R Z5159 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1986 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6636,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4214 u22 22),Z7316,(R Z4214 u22 22),(R Z4214 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4240 u22 22) u117 117),Z7398,(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z5165 u84 84) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1995 7),Z5809,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6652,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4585 u63 63) u127 127),Z7627,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5297 u22 22) u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2175,Z6010,Z2175,Z2175⟩,⟨Z3357,Z6801,Z3357,Z3357⟩⟩,⟨⟨Z387,(R (R Z4934 u14 14) u22 22),Z387,Z387⟩,⟨(R Z1602 u127 127),(R (R Z5519 u29 29) u32 32),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2401,(R Z6206 u75 75),Z2401,Z2401⟩,⟨Z3641,Z6938,Z3641,Z3641⟩⟩,⟨⟨Z693,(R (R (R Z5055 u14 14) u63 63) u127 127),Z693,Z693⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R (R Z5652 u32 32) u63 63) u127 127),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2613,Z6422,Z2613,Z2613⟩,⟨Z3829,Z7147,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4358,(R Z7448 u28 28),(R u65 Z24 65)⟩,⟨Z943,(R (R Z5208 u22 22) u29 29),Z943,Z943⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨Z3018,Z6700,Z3018,Z3018⟩⟩,⟨⟨Z293,(R (R Z4635 u109 109) u117 117),(R Z7765 u28 28),Z293⟩,⟨(R u121 Z1279 121),(R Z5428 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z6052,Z2213,Z2213⟩,⟨Z3427,(R Z6842 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z484,(R (R Z4969 u14 14) u29 29),Z484,Z484⟩,⟨(R u65 Z1694 65),(R (R Z5573 u29 29) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6264,Z2454,Z2454⟩,⟨Z3690,(R Z6996 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z723 7),(R Z5091 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1866 100),Z5732,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6466,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3875,(R Z7189 u75 75),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4434 u32 32),Z7503,(R u1 Z40 1)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5229 u22 22) u29 29),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2071,(R (R Z5862 u63 63) u127 127),Z2071,Z2071⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6743,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4682,Z7845,(R u71 Z318 71)⟩,⟨(R Z1390 u75 75),Z5468,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2248,(R Z6104 u75 75),Z2248,Z2248⟩,⟨Z3505,Z6874,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4989 u14 14) u32 32),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1735 u36 36),(R Z5612 u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2498,Z6324,Z2498,Z2498⟩,⟨Z3737,(R Z7052 u75 75),Z3737,Z3737⟩⟩,⟨⟨Z800,(R (R Z5118 u32 32) u84 84),Z800,Z800⟩,⟨Z1924,Z5758,Z1924,Z1924⟩,⟨(R Z2821 u117 117),(R Z6550 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4130 u84 84),(R Z7222 u75 75),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4543,Z7561,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5266 u22 22),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2112 121),Z5974,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3319,Z6765,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1499,Z5496,Z1499,Z1499⟩,⟨(R u100 Z2282 100),Z6166,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3564,Z6895,Z3564,Z3564⟩⟩,⟨⟨Z628,(R Z5024 u14 14),Z628,Z628⟩,⟨Z1758,(R (R (R (R Z5631 u32 32) u63 63) u109 109) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2535 121),Z6374,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3783,Z7100,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z5780,Z1963,Z1963⟩,⟨Z2878,Z6604,Z2878,Z2878⟩,⟨(R Z4171 u84 84),(R Z7273 u75 75),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4316 u29 29),Z7406,(R u1 Z12 1)⟩,⟨Z917,(R (R Z5174 u84 84) u117 117),Z917,Z917⟩,⟨(R u71 Z2010 71),Z5814,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z6660,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4591 u109 109),Z7679,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1177 u88 88),(R Z5301 u22 22),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2185,Z6018,Z2185,Z2185⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4953 u14 14) u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1638,(R (R (R Z5541 u29 29) u63 63) u127 127),Z1638,Z1638⟩,⟨Z2408,(R Z6216 u75 75),Z2408,Z2408⟩,⟨Z3647,Z6942,Z3647,Z3647⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5712,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2635 u52 52),Z6430,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3837,Z7159,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4380 u29 29),Z7469,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5213 u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2054,Z5844,Z2054,Z2054⟩,⟨(R u57 Z3032 57),Z6723,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z297,(R (R (R Z4646 u63 63) u109 109) u127 127),Z7800,Z297⟩,⟨Z1341,(R Z5437 u32 32),Z1341,Z1341⟩,⟨Z2226,Z6066,Z2226,Z2226⟩,⟨Z3437,(R Z6847 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4974 u14 14) u29 29),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),(R Z5578 u29 29),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z6280,Z2472,Z2472⟩,⟨Z3708,Z7024,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1876,Z5738,Z1876,Z1876⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6476,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨(R Z3918 u29 29),(R Z7198 u75 75),(R Z3918 u29 29),(R Z3918 u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4450 u32 32),(R Z7525 u28 28),(R u1 Z45 1)⟩,⟨Z1060,(R (R Z5233 u22 22) u29 29),Z1060,Z1060⟩,⟨(R u100 Z2075 100),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u116 Z3106 116),(R Z6748 u75 75),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4698,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1427,Z5476,Z1427,Z1427⟩,⟨(R u12 Z2255 12),Z6118,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3515,Z6880,Z3515,Z3515⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5011 u14 14) u63 63) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1743,(R (R (R Z5616 u32 32) u63 63) u127 127),Z1743,Z1743⟩,⟨(R Z2505 u128 128),Z6340,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3754,Z7077,Z3754,Z3754⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5122 u32 32) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1937,(R Z5766 u109 109),Z1937,Z1937⟩,⟨Z2829,(R Z6568 u28 28),Z2829,Z2829⟩,⟨(R (R Z4137 u32 32) u84 84),(R (R Z7249 u28 28) u75 75),(R (R Z4137 u32 32) u84 84),(R (R Z4137 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4555,(R Z7590 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5275 u22 22),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u121 Z2125 121),Z5982,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,Z6780,Z3323,Z3323⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z4916 u14 14) u84 84),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R (R (R Z1577 u29 29) u32 32) u63 63),(R (R Z5502 u63 63) u127 127),(R (R (R Z1577 u29 29) u32 32) u63 63),(R (R (R Z1577 u29 29) u32 32) u63 63)⟩,⟨Z2313,(R Z6176 u75 75),Z2313,Z2313⟩,⟨Z3572,Z6900,Z3572,Z3572⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5033 u14 14) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1782,(R Z5636 u32 32),Z1782,Z1782⟩,⟨(R u121 Z2548 121),Z6384,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3801,Z7104,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z856 65),(R Z5151 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1973,Z5786,Z1973,Z1973⟩,⟨(R u116 Z2910 116),Z6614,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7284 u75 75),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4330,Z7415,(R u1 Z16 1)⟩,⟨Z924,(R Z5181 u84 84),Z924,Z924⟩,⟨(R u71 Z2018 71),(R (R Z5819 u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6674,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z270 u22 22),Z4602,(R Z7750 u28 28),(R Z270 u22 22)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5308 u22 22) u117 117),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨Z3382,Z6815,Z3382,Z3382⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4958 u14 14) u109 109),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5553 u29 29),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2432,(R Z6224 u75 75),Z2432,Z2432⟩,⟨Z3663,Z6953,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5066 u22 22) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1857 100),(R Z5717 u109 109),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2645 116),Z6438,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3859,Z7167,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4399 u29 29),Z7479,(R u65 Z32 65)⟩,⟨(R u24 Z971 24),(R Z5217 u22 22),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2059,(R (R Z5851 u63 63) u127 127),Z2059,Z2059⟩,⟨(R u121 Z3047 121),Z6728,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4651,Z7820,(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5442 u32 32) u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2238 u75 75),Z6078,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3446,Z6859,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z497 12),(R (R (R (R Z4978 u14 14) u29 29) u63 63) u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1712,(R (R (R Z5585 u29 29) u63 63) u127 127),Z1712,Z1712⟩,⟨Z2481,Z6296,Z2481,Z2481⟩,⟨Z3715,(R Z7040 u75 75),Z3715,Z3715⟩⟩,⟨⟨Z758,(R (R Z5106 u29 29) u84 84),Z758,Z758⟩,⟨Z1888,(R (R Z5746 u63 63) u127 127),Z1888,Z1888⟩,⟨(R (R Z2743 u54 54) u61 61),Z6484,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4068 u14 14) u29 29),(R (R Z7205 u28 28) u75 75),(R (R Z4068 u14 14) u29 29),(R (R Z4068 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4467 u32 32) u63 63) u127 127),(R Z7530 u28 28),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5239 u22 22) u32 32) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R (R Z6754 u28 28) u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5481 u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2269,Z6136,Z2269,Z2269⟩,⟨Z3524,Z6886,Z3524,Z3524⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5016 u14 14),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u100 Z1750 100),(R (R Z5621 u32 32) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2512 57),Z6354,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,Z7088,Z3760,Z3760⟩⟩,⟨⟨Z811,(R Z5138 u84 84),Z811,Z811⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5770 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2849 u63 63),Z6580,(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨(R Z4146 u84 84),(R (R Z7256 u28 28) u75 75),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4566,(R Z7594 u28 28),(R u12 Z155 12)⟩,⟨(R u7 Z1141 7),(R Z5279 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5994,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3328,Z6788,Z3328,Z3328⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R (R Z4922 u14 14) u22 22),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨Z1581,(R (R Z5510 u29 29) u32 32),Z1581,Z1581⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6184 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3606,(R Z6909 u75 75),Z3606,Z3606⟩⟩,⟨⟨Z679,(R (R (R Z5041 u14 14) u63 63) u127 127),Z679,Z679⟩,⟨(R Z1790 u36 36),(R Z5641 u32 32),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6398,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3808,(R Z7130 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1977,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6628,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4201 u22 22) u32 32),(R Z7291 u75 75),(R (R Z4201 u22 22) u32 32),(R (R Z4201 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4339 u109 109),Z7429,(R u65 Z20 65)⟩,⟨Z938,(R (R Z5188 u84 84) u117 117),Z938,Z938⟩,⟨(R u71 Z2023 71),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),Z6686,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z289,Z4616,(R Z7755 u28 28),Z289⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5418 u29 29) u32 32),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2198,Z6044,Z2198,Z2198⟩,⟨Z3388,Z6825,Z3388,Z3388⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4962 u14 14) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5565 u29 29) u63 63) u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6244,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3674,Z6968,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5071 u22 22) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5727 u109 109),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2665,(R Z6456 u28 28),Z2665,Z2665⟩,⟨Z3863,(R Z7179 u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4418 u29 29) u63 63) u127 127),Z7485,(R u1 Z36 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5224 u22 22) u29 29),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u100 Z2067 100),(R (R Z5856 u63 63) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3060 121),Z6735,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4670 u63 63) u127 127),Z7831,(R u7 Z314 7)⟩,⟨Z1374,Z5461,Z1374,Z1374⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨Z3498,Z6866,Z3498,Z3498⟩⟩,⟨⟨Z519,(R (R Z4985 u14 14) u32 32),Z519,Z519⟩,⟨Z1729,(R Z5606 u32 32),Z1729,Z1729⟩,⟨Z2487,(R Z6312 u28 28),Z2487,Z2487⟩,⟨Z3722,(R Z7047 u75 75),Z3722,Z3722⟩⟩,⟨⟨Z788,(R (R Z5112 u29 29) u84 84),Z788,Z788⟩,⟨(R Z1920 u117 117),(R (R Z5752 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2813 126),(R Z6538 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4099 u14 14),(R Z7212 u75 75),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4523 u109 109),Z7548,(R u65 Z69 65)⟩,⟨Z1112,(R (R Z5244 u22 22) u32 32),Z1112,Z1112⟩,⟨(R u57 Z2095 57),Z5966,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3207 126),(R Z6760 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4730 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1495 u94 94),(R Z5490 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2274,Z6150,Z2274,Z2274⟩,⟨Z3547,(R Z6891 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z612,(R (R (R Z5020 u14 14) u63 63) u127 127),Z612,Z612⟩,⟨(R u100 Z1754 100),(R (R Z5626 u32 32) u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2521 57),Z6366,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3776,Z7092,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z840 65),(R Z5142 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1955,Z5776,Z1955,Z1955⟩,⟨(R (R Z2873 u117 117) u127 127),Z6588,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4162 u84 84),(R Z7266 u75 75),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R Z4575 u117 117),Z7614,Z194⟩,⟨(R u7 Z1148 7),(R (R Z5290 u22 22) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6002,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3341,(R Z6796 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1590,(R (R Z5515 u29 29) u32 32),Z1590,Z1590⟩,⟨(R u126 Z2391 126),(R Z6198 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,(R Z6914 u75 75),Z3620,Z3620⟩⟩,⟨⟨Z685,(R Z5048 u14 14),Z685,Z685⟩,⟨(R u100 Z1799 100),(R (R Z5648 u32 32) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2598 116),(R Z6412 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3824,(R Z7134 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z897,(R Z5160 u84 84),Z897,Z897⟩,⟨(R u7 Z1987 7),Z5802,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6638,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4223 u22 22) u109 109),(R Z7322 u28 28),(R (R Z4223 u22 22) u109 109),(R (R Z4223 u22 22) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4243 u22 22),(R Z7401 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6654,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4586 u63 63) u127 127),Z7629,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5298 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z6012,Z2177,Z2177⟩,⟨Z3359,Z6802,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4935 u14 14) u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1603 u127 127),(R (R (R (R Z5520 u29 29) u32 32) u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2402,(R Z6208 u75 75),Z2402,Z2402⟩,⟨Z3642,Z6939,Z3642,Z3642⟩⟩,⟨⟨Z696,(R (R (R Z5056 u14 14) u63 63) u127 127),Z696,Z696⟩,⟨(R u100 Z1849 100),Z5708,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2629,Z6424,Z2629,Z2629⟩,⟨Z3830,Z7153,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4362,(R Z7449 u28 28),(R u65 Z25 65)⟩,⟨Z954,(R (R Z5209 u22 22) u32 32),Z954,Z954⟩,⟨Z2050,Z5841,Z2050,Z2050⟩,⟨(R u57 Z3020 57),Z6708,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R Z4639 u109 109),Z7778,Z294⟩,⟨(R u121 Z1280 121),(R (R (R Z5430 u29 29) u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z6056,Z2217,Z2217⟩,⟨Z3428,(R Z6843 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4970 u14 14) u29 29),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5574 u29 29),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6268,Z2459,Z2459⟩,⟨Z3691,(R Z6997 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z725 7),(R Z5093 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6468,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3881,(R (R Z7192 u28 28) u75 75),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4439 u32 32) u109 109),Z7506,(R u1 Z41 1)⟩,⟨(R Z1049 u29 29),(R (R Z5230 u22 22) u29 29),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2072,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2072,Z2072⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6744,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4683,Z7847,(R u71 Z319 71)⟩,⟨(R Z1391 u75 75),(R Z5469 u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u12 Z2249 12),Z6112,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3506,Z6875,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R (R Z4990 u14 14) u32 32) u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u100 Z1739 100),(R (R Z5613 u32 32) u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2501 u128 128),Z6328,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3738,Z7054,Z3738,Z3738⟩⟩,⟨⟨Z804,(R (R (R Z5119 u32 32) u84 84) u109 109),Z804,Z804⟩,⟨Z1925,Z5759,Z1925,Z1925⟩,⟨Z2825,(R Z6552 u28 28),Z2825,Z2825⟩,⟨(R Z4131 u84 84),(R Z7223 u75 75),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4546,Z7563,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5267 u22 22) u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),Z5976,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,Z6774,Z3320,Z3320⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R (R Z4911 u14 14) u84 84),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1553,(R (R Z5498 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u100 Z2285 100),Z6168,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3568,Z6896,Z3568,Z3568⟩⟩,⟨⟨Z631,(R (R (R Z5028 u14 14) u63 63) u127 127),Z631,Z631⟩,⟨Z1763,(R Z5632 u32 32),Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z6378,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3784,Z7101,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z851 65),(R Z5148 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,(R (R Z5782 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u24 Z2888 24),Z6606,(R u24 Z2888 24),(R u24 Z2888 24)⟩,⟨(R Z4178 u84 84),(R Z7278 u75 75),(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4318 u32 32),Z7407,(R u1 Z13 1)⟩,⟨Z919,(R Z5176 u84 84),Z919,Z919⟩,⟨(R u71 Z2012 71),(R (R Z5815 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z6664,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,Z4595,(R Z7742 u28 28),Z247⟩,⟨(R u24 Z1189 24),(R (R (R Z5302 u22 22) u63 63) u127 127),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2186,Z6020,Z2186,Z2186⟩,⟨Z3376,Z6811,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R Z4955 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5549 u29 29),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2423,(R Z6218 u75 75),Z2423,Z2423⟩,⟨Z3649,Z6943,Z3649,Z3649⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5063 u22 22) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1853 100),(R Z5713 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2637 u52 52),Z6432,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3840,Z7163,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4382 u29 29),Z7474,(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R (R Z5214 u22 22) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2055 u36 36),(R (R Z5846 u63 63) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3033 57),Z6725,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4647 u63 63) u109 109) u127 127),Z7808,(R u7 Z302 7)⟩,⟨Z1358,(R Z5438 u32 32),Z1358,Z1358⟩,⟨Z2232,Z6068,Z2232,Z2232⟩,⟨Z3439,Z6852,Z3439,Z3439⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4975 u14 14) u29 29) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1703 65),(R (R (R Z5580 u29 29) u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6284,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3710,Z7031,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5102 u29 29) u32 32) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1877,(R (R Z5742 u63 63) u127 127),Z1877,Z1877⟩,⟨Z2735,Z6478,Z2735,Z2735⟩,⟨(R (R Z4054 u14 14) u22 22),(R Z7199 u75 75),(R (R Z4054 u14 14) u22 22),(R (R Z4054 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4453 u32 32) u117 117),(R Z7526 u28 28),(R u65 Z62 65)⟩,⟨Z1070,(R (R (R (R Z5234 u22 22) u29 29) u63 63) u127 127),Z1070,Z1070⟩,⟨Z2076,(R (R Z5872 u63 63) u127 127),Z2076,Z2076⟩,⟨(R u116 Z3117 116),(R Z6749 u75 75),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4706 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5478,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2258 12),Z6120,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3517,Z6882,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z561 12),(R Z5012 u14 14),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1744,(R Z5618 u32 32),Z1744,Z1744⟩,⟨(R Z2506 u128 128),Z6348,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3756,Z7078,Z3756,Z3756⟩⟩,⟨⟨Z808,(R (R (R Z5123 u32 32) u84 84) u117 117),Z808,Z808⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2837,Z6570,Z2837,Z2837⟩,⟨(R (R Z4138 u32 32) u84 84),(R (R Z7252 u28 28) u75 75),(R (R Z4138 u32 32) u84 84),(R (R Z4138 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4556,(R Z7591 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R (R Z5276 u22 22) u63 63) u127 127),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R Z2131 u109 109),Z5984,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3324,(R Z6783 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6178 u75 75),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3574,(R Z6902 u75 75),Z3574,Z3574⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R (R Z5035 u14 14) u63 63) u109 109) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1787 u36 36),(R (R (R Z5637 u32 32) u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2556 u117 117),Z6386,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3803,Z7106,Z3803,Z3803⟩⟩,⟨⟨Z859,(R Z5152 u84 84),Z859,Z859⟩,⟨Z1974,(R (R Z5787 u63 63) u127 127),Z1974,Z1974⟩,⟨(R (R Z2928 u88 88) u128 128),Z6618,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,⟨(R Z4194 u22 22),(R Z7286 u75 75),(R Z4194 u22 22),(R Z4194 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4331,Z7417,(R u1 Z17 1)⟩,⟨Z926,(R (R (R Z5182 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨(R u71 Z2019 71),(R Z5820 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6676,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4603,(R Z7751 u28 28),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R u24 (R Z1206 u22 22) 24) u32 32),(R (R (R (R Z5309 u22 22) u63 63) u117 117) u127 127),(R (R u24 (R Z1206 u22 22) 24) u32 32),(R (R u24 (R Z1206 u22 22) 24) u32 32)⟩,⟨Z2193,Z6032,Z2193,Z2193⟩,⟨Z3384,(R Z6819 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z440,(R Z4959 u14 14),Z440,Z440⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R Z5557 u29 29),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨Z2434,(R Z6232 u75 75),Z2434,Z2434⟩,⟨Z3666,Z6955,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5067 u22 22) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5718,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2646 116),Z6440,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3860,Z7169,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4400 u29 29),Z7480,(R u65 Z33 65)⟩,⟨Z973,(R Z5219 u22 22),Z973,Z973⟩,⟨(R u100 Z2061 100),(R (R Z5852 u63 63) u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z3048 121),(R Z6731 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4654,Z7822,(R u7 Z309 7)⟩,⟨Z1368,Z5457,Z1368,Z1368⟩,⟨(R Z2239 u75 75),Z6080,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3447,Z6860,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4981 u14 14) u32 32),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1717,(R (R (R Z5586 u29 29) u63 63) u127 127),Z1717,Z1717⟩,⟨Z2482,Z6300,Z2482,Z2482⟩,⟨Z3716,(R Z7041 u75 75),Z3716,Z3716⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5108 u29 29) u84 84),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1893,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),Z6490,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4082 u14 14),(R Z7208 u75 75),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4513,Z7535,(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R (R Z5240 u22 22) u32 32),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2089 57),Z5960,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z6755 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u100 Z2270 100),Z6142,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3525,Z6887,Z3525,Z3525⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5017 u14 14) u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u100 Z1751 100),(R Z5622 u32 32),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2515 57),Z6356,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3762,Z7089,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z814 1),(R Z5139 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,Z5771,Z1951,Z1951⟩,⟨(R Z2850 u63 63),Z6582,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4147 u84 84),(R Z7258 u75 75),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4567,(R Z7596 u28 28),(R u12 Z158 12)⟩,⟨(R u7 Z1143 7),(R Z5283 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5996,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3335,Z6789,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1582,(R (R Z5511 u29 29) u32 32),Z1582,Z1582⟩,⟨(R u126 Z2386 126),(R Z6188 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3608,(R Z6911 u75 75),Z3608,Z3608⟩⟩,⟨⟨Z680,(R Z5042 u14 14),Z680,Z680⟩,⟨Z1791,(R (R (R Z5642 u32 32) u63 63) u127 127),Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),Z6400,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3818,(R Z7131 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5157 u84 84) u109 109),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1981 7),Z5796,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6632,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4203 u22 22) u32 32),Z7294,(R (R Z4203 u22 22) u32 32),(R (R Z4203 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4342,Z7431,(R u65 Z21 65)⟩,⟨Z940,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z940,Z940⟩,⟨Z2024,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2024,Z2024⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6688,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z290,(R (R Z4618 u63 63) u127 127),(R Z7759 u28 28),Z290⟩,⟨(R u121 Z1274 121),(R Z5420 u29 29),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨Z3390,Z6826,Z3390,Z3390⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4963 u14 14),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u1 Z1672 1),(R Z5570 u29 29),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6248,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3675,Z6976,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5072 u22 22) u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1862 100),(R (R Z5728 u109 109) u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2693 116),Z6460,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3864,(R Z7184 u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4419 u29 29) u63 63) u127 127),(R Z7491 u28 28),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5226 u22 22) u29 29),Z1023,Z1023⟩,⟨(R u100 Z2068 100),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z3069 u127 127),(R Z6738 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4671 u63 63) u127 127),Z7834,(R u7 Z315 7)⟩,⟨Z1376,Z5462,Z1376,Z1376⟩,⟨Z2243,Z6098,Z2243,Z2243⟩,⟨Z3500,Z6868,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4986 u14 14) u32 32),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1730,(R (R (R Z5607 u32 32) u63 63) u127 127),Z1730,Z1730⟩,⟨Z2489,Z6316,Z2489,Z2489⟩,⟨Z3725,(R Z7048 u75 75),Z3725,Z3725⟩⟩,⟨⟨Z794,(R (R (R (R Z5114 u29 29) u63 63) u84 84) u127 127),Z794,Z794⟩,⟨(R (R Z1921 u109 109) u117 117),Z5754,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),(R Z6542 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4107 u14 14) u117 117),(R (R Z7217 u28 28) u75 75),(R (R Z4107 u14 14) u117 117),(R (R Z4107 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4530,Z7549,(R u65 Z70 65)⟩,⟨Z1121,(R (R Z5245 u22 22) u32 32),Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z5968,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6761 u75 75),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4731 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1496 u94 94),Z5491,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2276 100),Z6152,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3550,Z6892,Z3550,Z3550⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5021 u14 14) u109 109),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1755,(R (R (R Z5628 u32 32) u109 109) u117 117),Z1755,Z1755⟩,⟨(R u57 Z2522 57),Z6368,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3778,Z7094,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z843 65),(R Z5143 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨(R (R Z2875 u117 117) u127 127),Z6592,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4163 u84 84),(R Z7267 u75 75),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4578,Z7620,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5291 u22 22) u63 63) u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z6004,Z2166,Z2166⟩,⟨Z3351,Z6797,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4931 u14 14) u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1591,(R (R Z5516 u29 29) u32 32),Z1591,Z1591⟩,⟨(R u126 Z2393 126),(R Z6200 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3632,Z6926,Z3632,Z3632⟩⟩,⟨⟨Z687,(R (R (R Z5050 u14 14) u63 63) u127 127),Z687,Z687⟩,⟨Z1817,(R (R (R (R Z5649 u32 32) u63 63) u117 117) u127 127),Z1817,Z1817⟩,⟨(R u116 Z2599 116),Z6414,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3825,Z7141,Z3825,Z3825⟩⟩,⟨⟨Z909,(R (R Z5161 u84 84) u117 117),Z909,Z909⟩,⟨(R u7 Z1990 7),Z5805,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6642,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4230 u22 22),(R Z7357 u28 28),(R Z4230 u22 22),(R Z4230 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4249 u22 22) u63 63) u127 127),Z7403,(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R Z5172 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1997 7),(R Z5812 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6656,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4587 u63 63) u127 127),Z7674,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5299 u22 22) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,Z6014,Z2180,Z2180⟩,⟨Z3372,Z6803,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4936 u14 14) u22 22) u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1604 u127 127),(R Z5533 u29 29),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2405,(R Z6212 u75 75),Z2405,Z2405⟩,⟨Z3644,Z6940,Z3644,Z3644⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5058 u22 22) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5710,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2632,Z6426,Z2632,Z2632⟩,⟨Z3833,Z7155,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4366 u63 63) u127 127),(R Z7450 u28 28),(R u65 Z26 65)⟩,⟨Z958,(R Z5211 u22 22),Z958,Z958⟩,⟨(R Z2052 u36 36),(R (R Z5842 u63 63) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3021 57),Z6713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,(R Z4642 u109 109),Z7779,Z295⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5433 u32 32),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2220,(R Z6062 u28 28),Z2220,Z2220⟩,⟨Z3430,(R Z6844 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4971 u14 14) u29 29) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1698 65),(R (R (R Z5576 u29 29) u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z6272,Z2461,Z2461⟩,⟨Z3696,Z7019,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z733 71),(R Z5095 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1873,Z5736,Z1873,Z1873⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6470,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨(R Z3903 u84 84),(R Z7195 u75 75),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4443 u32 32),Z7508,(R u1 Z42 1)⟩,⟨Z1051,(R (R (R Z5231 u22 22) u29 29) u117 117),Z1051,Z1051⟩,⟨(R u100 Z2073 100),(R (R Z5868 u63 63) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6745,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4689 u63 63) u127 127),Z7850,(R u71 Z320 71)⟩,⟨(R Z1392 u75 75),Z5470,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u12 Z2252 12),Z6114,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3509,Z6877,Z3509,Z3509⟩⟩,⟨⟨(R u12 Z555 12),(R Z5006 u14 14),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1740 100),(R Z5614 u32 32),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2503 u128 128),Z6332,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3739,(R Z7058 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5120 u32 32) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1928,(R (R Z5760 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2826,(R Z6554 u28 28),Z2826,Z2826⟩,⟨(R (R Z4134 u29 29) u84 84),(R Z7224 u75 75),(R (R Z4134 u29 29) u84 84),(R (R Z4134 u29 29) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4552 u63 63) u127 127),(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5271 u22 22),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z6775,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4912 u14 14) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5500,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R Z2291 u76 76),(R Z6172 u75 75),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3569,Z6897,Z3569,Z3569⟩⟩,⟨⟨Z637,(R (R Z5031 u14 14) u109 109),Z637,Z637⟩,⟨Z1765,(R Z5633 u32 32),Z1765,Z1765⟩,⟨(R u121 Z2542 121),Z6380,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3786,Z7102,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5149 u84 84) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1971,(R Z5783 u117 117),Z1971,Z1971⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6610,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7279 u75 75),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4319 u32 32),Z7408,(R u1 Z14 1)⟩,⟨Z921,(R (R (R Z5177 u63 63) u84 84) u127 127),Z921,Z921⟩,⟨(R u71 Z2013 71),(R (R Z5816 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6670,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4596,(R Z7743 u28 28),(R (R Z268 u14 14) u22 22)⟩,⟨(R u24 Z1201 24),(R (R (R Z5306 u22 22) u63 63) u127 127),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2187,Z6026,Z2187,Z2187⟩,⟨Z3378,Z6813,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),(R Z4956 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z5550 u29 29) u63 63) u127 127),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R Z2426 u63 63),(R Z6220 u75 75),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3651,Z6947,Z3651,Z3651⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5064 u22 22) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5715,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2642 116),Z6434,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3854,Z7164,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4383 u29 29),Z7475,(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R Z5215 u22 22),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z2057 100),(R Z5847 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3034 57),Z6726,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7812,(R u7 Z303 7)⟩,⟨(R Z1363 u28 28),(R (R Z5439 u32 32) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2236,Z6074,Z2236,Z2236⟩,⟨Z3443,Z6857,Z3443,Z3443⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4976 u14 14) u29 29),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5581 u29 29) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6292,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3712,(R Z7038 u75 75),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5104 u29 29) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R Z5743 u117 117),Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),Z6480,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4062 u14 14),(R Z7201 u75 75),(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4455 u32 32) u117 117),(R Z7527 u28 28),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R (R Z5237 u22 22) u32 32),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2080,Z5954,Z2080,Z2080⟩,⟨(R Z3120 u128 128),(R Z6750 u75 75),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4707 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5479,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u12 Z2261 12),Z6124,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3519,(R Z6884 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5013 u14 14) u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1746,(R Z5619 u32 32),Z1746,Z1746⟩,⟨Z2507,Z6350,Z2507,Z2507⟩,⟨Z3758,Z7082,Z3758,Z3758⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5124 u32 32) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5768,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2838,Z6574,Z2838,Z2838⟩,⟨(R (R Z4139 u32 32) u84 84),(R (R Z7253 u28 28) u75 75),(R (R Z4139 u32 32) u84 84),(R (R Z4139 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4559 u109 109),(R Z7592 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5277 u22 22) u109 109),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2136,(R Z5990 u28 28),Z2136,Z2136⟩,⟨Z3326,Z6785,Z3326,Z3326⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R (R Z4918 u14 14) u84 84),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5507 u63 63) u127 127),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6180 u75 75),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3577,(R Z6904 u75 75),Z3577,Z3577⟩⟩,⟨⟨(R Z650 u109 109),(R Z5036 u14 14),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1788 u36 36),(R Z5638 u32 32),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2560,Z6390,Z2560,Z2560⟩,⟨Z3805,Z7113,Z3805,Z3805⟩⟩,⟨⟨Z864,(R (R Z5153 u84 84) u117 117),Z864,Z864⟩,⟨Z1975,(R (R Z5788 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6620,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4197 u22 22) u29 29),(R Z7287 u75 75),(R (R Z4197 u22 22) u29 29),(R (R Z4197 u22 22) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4334,Z7418,(R u1 Z18 1)⟩,⟨Z932,(R (R Z5183 u84 84) u117 117),Z932,Z932⟩,⟨(R u71 Z2021 71),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z6678,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R Z4607 u117 117),(R Z7753 u28 28),Z287⟩,⟨(R (R u24 Z1207 24) u32 32),(R (R (R Z5311 u22 22) u63 63) u127 127),(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨Z2194,(R Z6034 u75 75),Z2194,Z2194⟩,⟨Z3385,Z6823,Z3385,Z3385⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4960 u14 14),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1659,(R (R (R Z5558 u29 29) u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2448 u109 109) u127 127),Z6236,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3668,Z6956,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5068 u22 22) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1859 100),Z5723,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2649 116),Z6446,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3861,Z7171,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4407 u29 29) u117 117),Z7482,(R u65 Z34 65)⟩,⟨(R u24 Z976 24),(R (R (R Z5221 u22 22) u63 63) u127 127),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u100 Z2062 100),(R Z5853 u117 117),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z3058 121),Z6733,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4659 u117 117),Z7823,(R u7 Z310 7)⟩,⟨Z1369,Z5458,Z1369,Z1369⟩,⟨(R Z2240 u75 75),Z6082,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3449,Z6864,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4982 u14 14) u32 32),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1718,(R Z5601 u32 32),Z1718,Z1718⟩,⟨Z2484,Z6304,Z2484,Z2484⟩,⟨Z3718,(R (R Z7043 u28 28) u75 75),Z3718,Z3718⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5110 u29 29) u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1894,Z5750,Z1894,Z1894⟩,⟨(R u126 Z2809 126),Z6492,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4086 u14 14),(R Z7210 u75 75),(R Z4086 u14 14),(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4514,Z7542,(R u65 Z67 65)⟩,⟨Z1108,(R (R Z5241 u22 22) u32 32),Z1108,Z1108⟩,⟨(R u57 Z2091 57),(R Z5962 u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3204 126),(R Z6757 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5488,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2271,Z6144,Z2271,Z2271⟩,⟨Z3545,Z6888,Z3545,Z3545⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5018 u14 14),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u100 Z1752 100),(R (R (R Z5624 u32 32) u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2516 57),(R Z6362 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3763,Z7090,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5140 u84 84) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1952,Z5772,Z1952,Z1952⟩,⟨(R Z2851 u63 63),Z6584,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z4150 u84 84),(R Z7261 u75 75),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4570,Z7608,(R Z164 u36 36)⟩,⟨(R u7 Z1145 7),(R (R (R Z5284 u22 22) u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2160 u58 58),Z5998,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3337,Z6792,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1584,(R (R (R Z5513 u29 29) u32 32) u109 109),Z1584,Z1584⟩,⟨(R u126 Z2388 126),(R (R Z6194 u28 28) u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3610,(R Z6912 u75 75),Z3610,Z3610⟩⟩,⟨⟨Z682,(R (R (R Z5046 u14 14) u63 63) u127 127),Z682,Z682⟩,⟨(R u100 Z1793 100),(R (R Z5643 u32 32) u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6402,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3821,(R Z7132 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u26 Z884 26),(R Z5158 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1984 7),Z5800,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6634,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4211 u22 22),Z7307,(R Z4211 u22 22),(R Z4211 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4346,(R Z7445 u28 28),(R u65 Z22 65)⟩,⟨Z941,(R (R (R Z5191 u63 63) u84 84) u127 127),Z941,Z941⟩,⟨Z2030,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6690,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z291,(R Z4627 u109 109),(R Z7760 u28 28),Z291⟩,⟨(R u121 Z1276 121),(R (R Z5423 u29 29) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z6048,Z2210,Z2210⟩,⟨Z3422,(R Z6840 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R (R Z4965 u14 14) u63 63) u127 127),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u65 Z1689 65),(R (R (R Z5571 u29 29) u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u127 127),(R Z6256 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3677,(R Z6993 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5088 u29 29) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5730 u109 109),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6462,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3866,(R Z7185 u75 75),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4420 u29 29) u63 63) u127 127),Z7494,(R u1 Z38 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5227 u22 22) u29 29) u109 109),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u100 Z2069 100),Z5860,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3071,Z6739,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z4674,Z7837,(R u7 Z316 7)⟩,⟨(R Z1388 u75 75),(R (R Z5463 u63 63) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2245,Z6100,Z2245,Z2245⟩,⟨Z3501,Z6869,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1732,(R Z5610 u32 32),Z1732,Z1732⟩,⟨Z2493,Z6318,Z2493,Z2493⟩,⟨Z3733,(R Z7049 u75 75),Z3733,Z3733⟩⟩,⟨⟨Z798,(R (R Z5116 u32 32) u84 84),Z798,Z798⟩,⟨(R (R Z1922 u109 109) u117 117),Z5755,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),(R Z6544 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R (R Z4119 u14 14) u63 63) u127 127),(R Z7219 u75 75),(R (R (R Z4119 u14 14) u63 63) u127 127),(R (R (R Z4119 u14 14) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4531,Z7557,(R u65 Z71 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R (R Z5246 u22 22) u32 32) u63 63) u127 127),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u57 Z2099 57),Z5970,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,(R Z6763 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1497 u94 94),Z5492,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2279 100),Z6154,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3551,Z6893,Z3551,Z3551⟩⟩,⟨⟨(R Z621 u14 14),(R Z5022 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1756,(R (R Z5629 u32 32) u109 109),Z1756,Z1756⟩,⟨(R u57 Z2524 57),Z6370,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3780,(R Z7097 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5144 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,(R (R Z5778 u63 63) u127 127),Z1959,Z1959⟩,⟨(R Z2876 u127 127),Z6600,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4166 u84 84),(R Z7268 u75 75),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4582,Z7623,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5292 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2169,Z6006,Z2169,Z2169⟩,⟨Z3352,Z6799,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4932 u14 14) u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1600,(R (R (R Z5517 u29 29) u32 32) u117 117),Z1600,Z1600⟩,⟨(R u126 Z2394 126),(R Z6202 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3633,Z6933,Z3633,Z3633⟩⟩,⟨⟨Z689,(R (R Z5051 u14 14) u117 117),Z689,Z689⟩,⟨(R u100 Z1845 100),(R Z5650 u32 32),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2602 116),Z6416,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3827,Z7144,Z3827,Z3827⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5163 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5806 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6644,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4231 u22 22),(R Z7358 u28 28),(R Z4231 u22 22),(R Z4231 u22 22)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34306 ok34306)
