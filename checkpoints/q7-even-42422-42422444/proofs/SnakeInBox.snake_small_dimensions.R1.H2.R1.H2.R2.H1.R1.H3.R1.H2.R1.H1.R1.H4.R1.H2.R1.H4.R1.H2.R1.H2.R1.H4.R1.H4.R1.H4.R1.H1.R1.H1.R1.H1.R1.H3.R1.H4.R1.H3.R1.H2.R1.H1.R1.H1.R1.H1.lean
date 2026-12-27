import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28296 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080963973643681803) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 116553870311476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698586323) (lf 16443375696) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 7674728328156437577760) (lf 16712130745) (lf 16712130745))) (node (node (lf 80999653353768227677749252) (lf 954848888547082268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1144014369366474806) (lf 16040452267) (lf 16040452267)) (node (lf 15101304989) (lf 7453250292487068925960) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 13154844740) (lf 3195173) (lf 3195173))) (node (node (lf 46732801122309) (lf 100059853537320) (lf 46732801122309) (lf 46732801122309)) (node (lf 12013887643) (lf 1117021358502264896) (lf 12013887643) (lf 12013887643)) (node (lf 16040911075) (lf 12349177868) (lf 16040911075) (lf 16040911075)) (lf 3318163)) (node (node (lf 990879889489035404) (lf 981879282807078956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6912925767) (lf 9372026982006338224234) (lf 6912925767) (lf 6912925767)) (node (lf 1144046262788374702) (lf 91269531746326) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 954848888546885643))) (node (node (node (lf 1335443) (lf 128652189450304) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616842) (lf 1080980466318344244) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 121510330785941) (lf 5682263782215928414216) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204243140798) (lf 7453277329477995986980) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1433745) (lf 963856087936139292) (lf 1433745) (lf 1433745)) (node (lf 91882494582086001678942224) (lf 119852807848000) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123710025162911) (lf 7674737322161552801800) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326251) (lf 111063828348996) (lf 3326251) (lf 3326251))) (node (node (lf 12282159251) (lf 119852807847976) (lf 12282159251) (lf 12282159251)) (node (lf 12819292335) (lf 1080987063388209228) (lf 12819292335) (lf 12819292335)) (node (lf 2031856) (lf 6051225691885624573972) (lf 2031856) (lf 2031856)) (lf 3457383)) (node (node (lf 12819095703) (lf 1116987273641558060) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 1103489670241091596) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507057660081) (lf 8781532967083465801750) (lf 132507057660081) (lf 132507057660081)) (lf 126452897726504))) (node (node (node (lf 11074084997) (lf 1008923973335646294) (lf 11074084997) (lf 11074084997)) (node (lf 3020251149) (lf 1144034160575987764) (lf 3020251149) (lf 3020251149)) (node (lf 122609976533143) (lf 7453160220494521352200) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 7453277330577507614758) (lf 3211529) (lf 3211529))) (node (node (lf 5436088337) (lf 1035913683048103964) (lf 5436088337) (lf 5436088337)) (node (lf 1499315) (lf 1144030862041055296) (lf 1499315) (lf 1499315)) (node (lf 193520556703776) (lf 6124994649384040972300) (lf 193520556703776) (lf 193520556703776)) (lf 3309887)) (node (node (lf 101165808402568) (lf 123152013983784) (lf 101165808402568) (lf 101165808402568)) (node (lf 5570617411) (lf 1117009263874310228) (lf 5570617411) (lf 5570617411)) (node (lf 1062978719843958954) (lf 7674611227969055965204) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506545)) (node (node (lf 1335331) (lf 8855446056262632734764) (lf 1335331) (lf 1335331)) (node (lf 1495237412451287052) (lf 1103496268653133856) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 6272640667264605274138) (lf 2023603) (lf 2023603)) (lf 4295393291))) (node (node (node (lf 1630343) (lf 85765396955164) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 1080992560946430004) (lf 3288719403) (lf 3288719403)) (node (lf 121510733439179) (lf 6272613635771236352008) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277077) (lf 108863060230186) (lf 3277077) (lf 3277077))) (node (node (lf 1812127763) (lf 1053936877918584872) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 123152013983808) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504007363) (lf 7231844329804901122060) (lf 15504007363) (lf 15504007363)) (lf 3440973)) (node (node (lf 1946378261) (lf 1035922479140732972) (lf 1946378261) (lf 1946378261)) (node (lf 55531042021443) (lf 8634085152666482901082) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826438291503) (lf 114359142055956) (lf 69826438291503) (lf 69826438291503)) (lf 3416479)) (node (node (lf 55528357437477) (lf 1035927976698888244) (lf 55528357437477) (lf 55528357437477)) (node (lf 62128917192781) (lf 16443113520) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 8191237158922709663770) (lf 7986667575) (lf 7986667575)) (lf 128649974415367)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870213131) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 6711509044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134467) (lf 5460866824533992112136) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 7674755349754201849888) (lf 1941725) (lf 1941725))) (node (node (lf 95118293082253) (lf 85768618278940) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 9150539923744552026166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332690034775) (lf 828759097586614280) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 13960151120) (lf 3211559) (lf 3211559))) (node (node (lf 14295408787) (lf 5100797992) (lf 14295408787) (lf 14295408787)) (node (lf 11946770586) (lf 1144050653250650176) (lf 11946770586) (lf 11946770586)) (node (lf 16040911015) (lf 8191237151226128269324) (lf 16040911015) (lf 16040911015)) (lf 3473761)) (node (node (lf 6375612447) (lf 1053936877918748716) (lf 6375612447) (lf 6375612447)) (node (lf 126457193447558) (lf 1103463281693196296) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856716849) (lf 7674611229068567592982) (lf 62129856716849) (lf 62129856716849)) (lf 9060122664))) (node (node (node (lf 1089541) (lf 139646432968715) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 1008923970718318644) (lf 11611234467) (lf 11611234467)) (node (lf 1098999269653364884) (lf 7305577260705321746440) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 1071957877390688292) (lf 3195139) (lf 3195139))) (node (node (lf 1433735) (lf 1035913683047809052) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 128649974612032) (lf 132503030833297) (lf 132503030833297)) (node (lf 140202699612319) (lf 114358336749576) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309873) (lf 130855037943876) (lf 3309873) (lf 3309873))) (node (node (lf 14429905047) (lf 1008922871206674472) (lf 14429905047) (lf 14429905047)) (node (lf 17114325151) (lf 139646433263692) (lf 17114325151) (lf 17114325151)) (node (lf 1630363545429098538) (lf 7674539170375017906196) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441003)) (node (node (lf 53330676293661) (lf 8634031084182186917932) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 1103473178103300116) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 114359276273686) (lf 974931) (lf 974931)) (lf 94567328546860))) (node (node (node (lf 13221601413) (lf 1080983764853276683) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1080987063388209204) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108003719927611542) (lf 5903651732698609958920) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 7674728331454972461094) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 8634112140179386712092) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 1035945568885194816) (lf 1466515) (lf 1466515)) (node (lf 123709890896033) (lf 7453160222693544607756) (lf 123709890896033) (lf 123709890896033)) (lf 3211591)) (node (node (lf 10404368998033136959498) (lf 131948912345128) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 981902373222563926) (lf 14161584323) (lf 14161584323)) (node (lf 16175177901) (lf 7674638249566820237332) (lf 16175177901) (lf 16175177901)) (lf 3473779)) (node (node (lf 11208532131) (lf 1144008871808630828) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 1103490771363348516) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 8781397861293667696666) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 116553870114823))) (node (node (node (lf 79174032212100) (lf 85768618180636) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 1144046255204073524) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066907) (lf 87970057289736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 104465416306736) (lf 3277079) (lf 3277079))) (node (node (lf 10403094675) (lf 4295393320) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1117015860944044096) (lf 135802102669479) (lf 135802102669479)) (node (lf 1053968771877191842) (lf 828752500785184780) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3391829)) (node (node (lf 1946329101) (lf 1144008871808237612) (lf 1946329101) (lf 1946329101)) (node (lf 6778560517) (lf 1144034160576069722) (lf 6778560517) (lf 6778560517)) (node (lf 110621361574202983892762670) (lf 130851816718356) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3441023)) (node (node (lf 88255274378863047984037892) (lf 1144014369366392884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15034097808) (lf 134704134553680) (lf 15034097808) (lf 15034097808)) (node (lf 16712130743) (lf 111061009776666) (lf 16712130743) (lf 16712130743)) (lf 131948911951883)))) (node (node (node (node (lf 1335429) (lf 119852807749643) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 136347495530548) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043744303020015894674) (lf 6493884492663606050824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884563640414) (lf 828753601907441700) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 774704907479523466) (lf 1116978477548339228) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055115281) (lf 1053942375477182518) (lf 26941055115281) (lf 26941055115281)) (node (lf 69825498701903) (lf 8781442887394336833544) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408169) (lf 107764890763326) (lf 3408169) (lf 3408169))) (node (node (lf 117108525670533) (lf 123151745286184) (lf 117108525670533) (lf 117108525670533)) (node (lf 532509) (lf 1080980466318344268) (lf 532509) (lf 532509)) (node (lf 131407143297191) (lf 5682272796012252938260) (lf 131407143297191) (lf 131407143297191)) (lf 3391845)) (node (node (lf 6375858207) (lf 954857684640301100) (lf 6375858207) (lf 6375858207)) (node (lf 4765294601) (lf 134702523547656) (lf 4765294601) (lf 4765294601)) (node (lf 202317723467824) (lf 7453277321781414592534) (lf 202317723467824) (lf 202317723467824)) (lf 9060220968))) (node (node (node (lf 4630585349) (lf 128649974611979) (lf 4630585349) (lf 4630585349)) (node (lf 15771984035) (lf 1117010363385823284) (lf 15771984035) (lf 15771984035)) (node (lf 1761367) (lf 8781316786604770230280) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 107763145932836) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 1144000075715313692) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328720) (lf 963886874261880896) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1144037465621479582) (lf 130851011411976) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3473717) (lf 130855172161606) (lf 3473717) (lf 3473717))) (node (node (lf 12416458903) (lf 1144030862041055272) (lf 12416458903) (lf 12416458903)) (node (lf 4362592305) (lf 1144050653250650188) (lf 4362592305) (lf 4362592305)) (node (lf 131407546245323) (lf 7674566191972782178324) (lf 131407546245323) (lf 131407546245323)) (lf 3285391)) (node (node (lf 10805829789) (lf 963864884968865836) (lf 10805829789) (lf 10805829789)) (node (lf 1053962173196812426) (lf 16442884116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 679987) (lf 6272613645666841002010) (lf 679987) (lf 679987)) (lf 94563100622859))) (node (node (node (lf 1105927) (lf 1080987063388209163) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 128649974808628) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232909840411) (lf 6493947543058389352456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 114360350015526) (lf 3162383) (lf 3162383))) (node (node (lf 14026940553) (lf 94562295316520) (lf 14026940553) (lf 14026940553)) (node (lf 1387137825643986964) (lf 1144031961552699456) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709957996704) (lf 6272586616372495335436) (lf 123709957996704) (lf 123709957996704)) (lf 3424585)) (node (node (lf 14698127515) (lf 819749693805723692) (lf 14698127515) (lf 14698127515)) (node (lf 15235342531) (lf 8855446079352376918102) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574827) (lf 107762072190996) (lf 69826572574827) (lf 69826572574827)) (lf 3375481)) (node (node (lf 11476983971) (lf 9372026947921477763116) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 1103489671985922086) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 8191120065332397817882) (lf 8121147495) (lf 8121147495)) (lf 119852807651339))) (node (node (node (lf 352267) (lf 774704902110019612) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 963870381587300406) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253867162) (lf 8781388844198808289288) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195163) (lf 7674755358550294872112) (lf 3195163) (lf 3195163))) (node (node (lf 12013723795) (lf 119852807651368) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 131948912345152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603336999258325028) (lf 91268860657676) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359063)) (node (node (lf 121506572230805) (lf 7896026213243641315372) (lf 121506572230805) (lf 121506572230805)) (node (lf 116561454579844) (lf 9150666047623862812768) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203907735783) (lf 87970996813846) (lf 140203907735783) (lf 140203907735783)) (lf 85770966990876)) (node (node (lf 94569074278532) (lf 119852807749684) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 1103492972534120516) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 130852219371546) (lf 16577781975) (lf 16577781975)) (lf 139646432870411)))) (node (node (node (node (lf 1335431) (lf 9328951360) (lf 1335431) (lf 1335431)) (node (lf 1333088032240467976) (lf 1008922871206674484) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 186922681647124) (lf 7674476113383164837896) (lf 186922681647124) (lf 186922681647124)) (node (lf 140204310257855) (lf 93469494558756) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 81605370723245044590002182) (lf 8264961085922410414108) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 9372026953419035902006) (lf 62125695672337) (lf 62125695672337)) (node (lf 123710025195735) (lf 7453367386077380771848) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195179) (lf 122058542137406) (lf 3195179) (lf 3195179))) (node (node (lf 10256632915856606773254) (lf 131948912050216) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1080981565829988428) (lf 1564735) (lf 1564735)) (node (lf 16644964582) (lf 7453160227091591118868) (lf 16644964582) (lf 16644964582)) (lf 3539301)) (node (node (lf 14966595743) (lf 94564711497772) (lf 14966595743) (lf 14966595743)) (node (lf 180324605132808) (lf 1103496267042521096) (lf 180324605132808) (lf 180324605132808)) (node (lf 16175194289) (lf 12349259798) (lf 16175194289) (lf 16175194289)) (lf 116557292929064))) (node (node (node (lf 2483200005) (lf 1035944471856726100) (lf 2483200005) (lf 2483200005)) (node (lf 3288703019) (lf 1035947767908483124) (lf 3288703019) (lf 3288703019)) (node (lf 12618104422856248672278) (lf 6124994647185017716744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3514795) (lf 122056797306916) (lf 3514795) (lf 3514795))) (node (node (lf 2214731785) (lf 963856088875843612) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 1035944469373550656) (lf 3691421747) (lf 3691421747)) (node (lf 53332689952801) (lf 7305577262904345001996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 130855843250256) (lf 3408183) (lf 3408183))) (node (node (lf 12416360585) (lf 1080981565829988392) (lf 12416360585) (lf 12416360585)) (node (lf 1441187619047604256) (lf 1008922871475208276) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407411765419) (lf 8781388850795878055956) (lf 131407411765419) (lf 131407411765419)) (lf 3408241)) (node (node (lf 15100813469) (lf 8634058105779951190060) (lf 15100813469) (lf 15100813469)) (node (lf 44535388872717) (lf 1103473178505953306) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 7674566195271317061658) (lf 2007251) (lf 2007251)) (lf 1080958476085461003))) (node (node (node (lf 581639) (lf 131948912345099) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 1053968763756265524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1558295504352788506) (lf 7674539163777948139528) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 828759099868315690) (lf 3293455) (lf 3293455))) (node (node (lf 7674638256168252833928) (lf 981879282806915112) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 1053962166686400576) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181475939) (lf 7453178237092054122508) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 1286173) (lf 963864884029063212) (lf 1286173) (lf 1286173)) (node (lf 5167947843) (lf 1144031961552814166) (lf 5167947843) (lf 5167947843)) (node (lf 61030076833871) (lf 7674755343157132083220) (lf 61030076833871) (lf 61030076833871)) (lf 3473785)) (node (node (lf 15235113123) (lf 963870381587218484) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 1103489672254357546) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 882806692369694746) (lf 8523800663) (lf 8523800663)) (lf 9060515892))) (node (node (node (lf 1400971) (lf 9150359765465805717532) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1035927976698970166) (lf 12819243183) (lf 12819243183)) (node (lf 15101305051) (lf 7453232278088559411208) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 122057602613296) (lf 3178785) (lf 3178785))) (node (node (lf 7748434236364146507923) (lf 128649974415400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 1080990361923141696) (lf 16644513974) (lf 16644513974)) (node (lf 61029808136231) (lf 8781415867995595816972) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 720662262378037388) (lf 9371765739143089799212) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14228693124) (lf 9150639029324633423974) (lf 14228693124) (lf 14228693124)) (node (lf 140203773485231) (lf 90170020102166) (lf 140203773485231) (lf 140203773485231)) (lf 85771235524636)) (node (node (lf 56628540153895) (lf 128649974513716) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704933395) (lf 1103496271203270726) (lf 5704933395) (lf 5704933395)) (node (lf 25233924214) (lf 7674638256163890004000) (lf 25233924214) (lf 25233924214)) (lf 954863182198259723))))) (node (node (node (node (node (lf 286725) (lf 5100797963) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 117653516156980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 1103512764549021776) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 107762877497376) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 81000833945388945089052676) (lf 963856087936040988) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 954863182198439990) (lf 12819226791) (lf 12819226791)) (node (lf 14832803997) (lf 7674611221371986198536) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 999906881764573252) (lf 3227941) (lf 3227941))) (node (node (lf 10182836931262867980292) (lf 100062269456424) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12752142506) (lf 1144042956669141056) (lf 12752142506) (lf 12752142506)) (node (lf 15504007367) (lf 7305793435686459179020) (lf 15504007367) (lf 15504007367)) (lf 3342687)) (node (node (lf 2214846491) (lf 1008900880973955116) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 9372063010803357253738) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144046262788341934) (lf 8781397859094644441110) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 963856091224653852))) (node (node (node (lf 1597587) (lf 131948912050187) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 1117009263874179124) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 117112149942421) (lf 5903624711100845686792) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203706269886) (lf 96768029491236) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1302667) (lf 981870486714056732) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 123151745384512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 140202833862815) (lf 108860778528776) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178801) (lf 114362363281476) (lf 3178801) (lf 3178801))) (node (node (lf 14429642899) (lf 123151745384488) (lf 14429642899) (lf 14429642899)) (node (lf 12819292319) (lf 1117015860944044108) (lf 12819292319) (lf 12819292319)) (node (lf 1925227) (lf 6272586620770541846548) (lf 1925227) (lf 1925227)) (lf 3539303)) (node (node (lf 14966579351) (lf 1144008871808434220) (lf 14966579351) (lf 14966579351)) (node (lf 58829979639883) (lf 1103496267310956556) (lf 58829979639883) (lf 58829979639883)) (node (lf 16174948529) (lf 108861718052886) (lf 16174948529) (lf 16174948529)) (lf 136348502523944))) (node (node (node (lf 13221568645) (lf 1144031961552699403) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 123152013983796) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951430) (lf 7674521149379438624776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227913) (lf 96768163708966) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 1053928081826021404) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 981902372551442496) (lf 12282388643) (lf 12282388643)) (node (lf 123710025212113) (lf 6272568601973985820684) (lf 123710025212113) (lf 123710025212113)) (lf 3350935)) (node (node (lf 101165808386184) (lf 1053965465221333032) (lf 101165808386184) (lf 101165808386184)) (node (lf 5570650179) (lf 9150639019429028773972) (lf 5570650179) (lf 5570650179)) (node (lf 1071985919098699946) (lf 93468420816916) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359091)) (node (node (lf 2617548835) (lf 1035922479141126188) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920055308) (lf 16442982432) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859795) (lf 7453232287984164061210) (lf 1859795) (lf 1859795)) (lf 9328656436))) (node (node (node (lf 1122313) (lf 85766202261532) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 1117021358502264884) (lf 3288719399) (lf 3288719399)) (node (lf 121510733439131) (lf 7305631303900850290696) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162391) (lf 114360618450986) (lf 3162391) (lf 3162391))) (node (node (lf 3422773267) (lf 1116987273641295912) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091751) (lf 1035951066443415616) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007331) (lf 7305631306099873546252) (lf 15504007331) (lf 15504007331)) (lf 3457357)) (node (node (lf 18143888187405) (lf 1053936877918650412) (lf 18143888187405) (lf 18143888187405)) (node (lf 5704884293) (lf 9150593986731289870426) (lf 5704884293) (lf 5704884293)) (node (lf 110620845065368920025317422) (lf 8191291198819703324692) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359103)) (node (node (lf 55528894308389) (lf 1053942375476805684) (lf 55528894308389) (lf 55528894308389)) (node (lf 7584096337) (lf 134702926594110) (lf 7584096337) (lf 7584096337)) (node (lf 17114800375) (lf 108861986488346) (lf 17114800375) (lf 17114800375)) (lf 128651921014836)))) (node (node (node (node (lf 1106053) (lf 116557561364544) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 126450682921012) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134419) (lf 5534653800828964536328) (lf 14430134419) (lf 14430134419)) (node (lf 16376496348) (lf 111061412429856) (lf 16376496348) (lf 16376496348))) (node (node (lf 95118293049477) (lf 1035913683047710748) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 8265105215404137693238) (lf 1450033) (lf 1450033)) (node (lf 69825498701915) (lf 7453277314084833198088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 14899675230) (lf 3227943) (lf 3227943))) (node (node (lf 10537312389) (lf 116553870213160) (lf 10537312389) (lf 10537312389)) (node (lf 104465551409306) (lf 1008922871206674508) (lf 104465551409306) (lf 104465551409306)) (node (lf 16577781959) (lf 108861046964236) (lf 16577781959) (lf 16577781959)) (lf 3490145)) (node (node (lf 2080595991) (lf 1080958476085624876) (lf 2080595991) (lf 2080595991)) (node (lf 126458200121478) (lf 1103464381204840456) (lf 126458200121478) (lf 126458200121478)) (node (lf 202317723713616) (lf 93468555034646) (lf 202317723713616) (lf 202317723713616)) (lf 3489988619))) (node (node (node (lf 872488965) (lf 119852807847947) (lf 872488965) (lf 872488965)) (node (lf 129204227498147) (lf 117654455762996) (lf 129204227498147) (lf 129204227498147)) (node (lf 1098995421161226388) (lf 7453151213295266594824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 7674701308757696561188) (lf 3227907) (lf 3227907))) (node (node (lf 1433759) (lf 1053928081825726492) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 131948912148544) (lf 97318457409680) (lf 97318457409680)) (node (lf 140202699579551) (lf 8191291192222633558024) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309875) (lf 111063962566726) (lf 3309875) (lf 3309875))) (node (node (lf 7896026205551422750854) (lf 116554944118824) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140200551833775) (lf 1117019159478976588) (lf 140200551833775) (lf 140200551833775)) (node (lf 1630363545428901930) (lf 84672327663636) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457387)) (node (node (lf 10625612834976808796176) (lf 9150539918246993887276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119860392116362) (lf 1103475377126588436) (lf 119860392116362) (lf 119860392116362)) (node (lf 974899) (lf 8191291199919214952470) (lf 974899) (lf 974899)) (lf 819749699241558060))) (node (node (node (lf 11074183301) (lf 1144034160575987723) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 1117015860944044084) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553853078) (lf 6051225685288554807304) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195149) (lf 107763280150566) (lf 3195149) (lf 3195149))) (node (node (lf 14026940557) (lf 9150638988642703196188) (lf 14026940557) (lf 14026940557)) (node (lf 3557187621) (lf 1053959967663112256) (lf 3557187621) (lf 3557187621)) (node (lf 123709958095056) (lf 7674521151578461880332) (lf 123709958095056) (lf 123709958095056)) (lf 3227975)) (node (node (lf 10671595675) (lf 136347495727144) (lf 10671595675) (lf 10671595675)) (node (lf 15235326147) (lf 8634058128869695373398) (lf 15235326147) (lf 15235326147)) (node (lf 131957302050988) (lf 96766955749396) (lf 131957302050988) (lf 131957302050988)) (lf 3506547)) (node (node (lf 11476967587) (lf 8855473077860397006892) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 1103496268921569316) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 7453250302382673575962) (lf 2040053) (lf 2040053)) (lf 116553870114827))) (node (node (node (lf 1138699) (lf 1053928081825529884) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 1144050653250650164) (lf 4228243499) (lf 4228243499)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 7674728336952530599984) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 5100699688) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1144037459110920256) (lf 105015642841255) (lf 105015642841255)) (node (lf 195719848542276) (lf 7305649320498383061004) (lf 195719848542276) (lf 195719848542276)) (lf 3424597)) (node (node (lf 88521223397525) (lf 819749694476828716) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 9372063002007264231514) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192090855) (lf 7453178242589612261398) (lf 132507192090855) (lf 132507192090855)) (lf 3473791)) (node (node (lf 94569074278532) (lf 5100798004) (lf 94569074278532) (lf 94569074278532)) (node (lf 16107839632) (lf 2007224) (lf 16107839632) (lf 16107839632)) (node (lf 17114783975) (lf 114359544709146) (lf 17114783975) (lf 17114783975)) (lf 131950724382772)))) (node (node (node (node (lf 1597573) (lf 119856096297024) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 139646433067060) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640382) (lf 91270471270436) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 774704907278172292) (lf 1144000075715215388) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62125695672361) (lf 1144014369366769718) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825498701855) (lf 12349145096) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424553) (lf 108864402407486) (lf 3424553) (lf 3424553))) (node (node (lf 954848892909928580) (lf 6711410728) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 434221) (lf 1117009263874179148) (lf 434221) (lf 434221)) (node (lf 135805189808295) (lf 6051207677487115059220) (lf 135805189808295) (lf 135805189808295)) (lf 3424613)) (node (node (lf 10805829787) (lf 963864884029259820) (lf 10805829787) (lf 10805829787)) (node (lf 5436399625) (lf 1103489669972656136) (lf 5436399625) (lf 5436399625)) (node (lf 132507192107217) (lf 7674638250666331865110) (lf 132507192107217) (lf 132507192107217)) (lf 4295294987))) (node (node (node (lf 1409392645) (lf 131948912148491) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 1144031961552699444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232641470535) (lf 5682272789415183171592) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 108862657576996) (lf 3350935) (lf 3350935))) (node (node (lf 2214731789) (lf 1008892084881031196) (lf 2214731789) (lf 2214731789)) (node (lf 131953275027600) (lf 981901273039798336) (lf 131953275027600) (lf 131953275027600)) (node (lf 1144037465621446814) (lf 5534689831825006821388) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3506485) (lf 114362765934666) (lf 3506485) (lf 3506485))) (node (node (lf 12416376969) (lf 981902372551442472) (lf 12416376969) (lf 12416376969)) (node (lf 4362592289) (lf 9150548947436481200212) (lf 4362592289) (lf 4362592289)) (node (lf 130307900137643) (lf 87970862596116) (lf 130307900137643) (lf 130307900137643)) (lf 3309935)) (node (node (lf 123705863954589) (lf 8855401020266358947884) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921925) (lf 1103473178237517846) (lf 44535388921925) (lf 44535388921925)) (node (lf 1666396739890462770) (lf 7231844337501482516506) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 954857684640038923))) (node (node (node (lf 73735) (lf 1117015861950873696) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 131948912345140) (lf 130303739076749) (lf 130303739076749)) (node (lf 1558297154224275530) (lf 7231817306008113594376) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 8191291208715307974694) (lf 3211535) (lf 3211535))) (node (node (lf 11879587985) (lf 94563100622888) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 1008926169741606976) (lf 1499191) (lf 1499191)) (node (lf 123709823778976) (lf 6493947545257412608012) (lf 123709823778976) (lf 123709823778976)) (lf 3457353)) (node (node (lf 14698143899) (lf 94562295382060) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 9150593984532266614870) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574823) (lf 7674737328758622568468) (lf 69826572574823) (lf 69826572574823)) (lf 3408249)) (node (node (lf 12013854883) (lf 100059853537332) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 1103496269055787046) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 7453277323980437848090) (lf 8121147479) (lf 8121147479)) (lf 119856096297012))) (node (node (node (lf 614411) (lf 7822194192156302082076) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 981884780365217846) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253801626) (lf 6494001586253917896712) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244315) (lf 114361021104176) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 123151745187880) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 136347495727168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848296484) (lf 828755799320117260) (lf 195719848296484) (lf 195719848296484)) (lf 3424599)) (node (node (lf 121506572230797) (lf 8043600165833586163756) (lf 121506572230797) (lf 121506572230797)) (node (lf 13222035588) (lf 9372063005305799114848) (lf 13222035588) (lf 13222035588)) (node (lf 140203907735727) (lf 6125057705276382412822) (lf 140203907735727) (lf 140203907735727)) (lf 774704907143184412)) (node (node (lf 11544076420) (lf 123151745286196) (lf 11544076420) (lf 11544076420)) (node (lf 5839167571) (lf 1103496271069052996) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 7305649331493499338784) (lf 16577781943) (lf 16577781943)) (lf 100059853537291)))) (node (node (node (node (lf 1597575) (lf 126450682822667) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 116554944118836) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 76974940848136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203773386943) (lf 828759099465662500) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1187979) (lf 819740900799725596) (lf 1187979) (lf 1187979)) (node (lf 62126769446953) (lf 9372062982216054931510) (lf 62126769446953) (lf 62126769446953)) (node (lf 140202833862875) (lf 7674728314962298044424) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 8781650082664010203198) (lf 3244331) (lf 3244331))) (node (node (lf 10256777031044682629126) (lf 136347495432232) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956087) (lf 1117010363385823308) (lf 69823350956087) (lf 69823350956087)) (node (lf 16644964582) (lf 7674521155976508391444) (lf 16644964582) (lf 16644964582)) (lf 3359079)) (node (node (lf 10671579287) (lf 1035922479140929580) (lf 10671579287) (lf 10671579287)) (node (lf 180325276221448) (lf 16442785800) (lf 180325276221448) (lf 180325276221448)) (node (lf 132507191877809) (lf 7453367393773962166294) (lf 132507191877809) (lf 132507191877809)) (lf 117656804573224))) (node (node (node (lf 4630814725) (lf 1053958868151468043) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1053962166686400564) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976631495) (lf 6272568599774962565128) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 130852890460196) (lf 3547567) (lf 3547567))) (node (node (lf 3288473609) (lf 1008892085149630492) (lf 3288473609) (lf 3288473609)) (node (lf 3691405347) (lf 1053958868151468096) (lf 3691405347) (lf 3691405347)) (node (lf 193520556818512) (lf 7674512144379207122956) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424567) (lf 8781650092559614853200) (lf 3424567) (lf 3424567))) (node (node (lf 12416458889) (lf 1008926169741606952) (lf 12416458889) (lf 12416458889)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (node (lf 1071986469458690250) (lf 7305658332095684329492) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3441009)) (node (node (lf 123705863938193) (lf 8855419034664868462636) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495239061920104516) (lf 16442933274) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007219) (lf 87971265249306) (lf 2007219) (lf 2007219)) (lf 100064618266676))) (node (node (node (lf 1122439) (lf 1080992560946429963) (lf 1122439) (lf 1122439)) (node (lf 1062944631225090188) (lf 1080990361923141684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610379350227) (lf 84671522357256) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326223) (lf 96768432144426) (lf 3326223) (lf 3326223))) (node (node (lf 1204243) (lf 1008900880973791272) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1080983764853276736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778806339) (lf 7674539165976971395084) (lf 6778806339) (lf 6778806339)) (lf 3293515)) (node (node (lf 18143888236565) (lf 981879282806980652) (lf 18143888236565) (lf 18143888236565)) (node (lf 5704818755) (lf 9150666042126304673878) (lf 5704818755) (lf 5704818755)) (node (lf 61030076833839) (lf 111060607123476) (lf 61030076833839) (lf 61030076833839)) (lf 3506553)) (node (node (lf 8338730055520019054755) (lf 981884780365135924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6510223439) (lf 1103496269324222506) (lf 6510223439) (lf 6510223439)) (node (lf 8523800631) (lf 7674701303260138422298) (lf 8523800631) (lf 8523800631)) (lf 6711312395))) (node (node (node (lf 1663115) (lf 819740897712701468) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 1053942375476887606) (lf 16040468655) (lf 16040468655)) (node (lf 14832853205) (lf 7674593206973476683784) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 130853695766576) (lf 3211553) (lf 3211553))) (node (node (lf 1220629) (lf 131948911951912) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 1117019159478976576) (lf 12819259563) (lf 12819259563)) (node (lf 13208400242012121219142) (lf 828759097855049740) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987)) (node (node (lf 990879889489084564) (lf 94563100786732) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 9150666050922397696102) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 6272640665065582018582) (lf 140203773452463) (lf 140203773452463)) (lf 85770967187484)) (node (node (lf 56628540137507) (lf 131948912050228) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107619411) (lf 16443293766) (lf 6107619411) (lf 6107619411)) (node (lf 25233924214) (lf 96767761055776) (lf 25233924214) (lf 25233924214)) (lf 1008906378532012043))))) (node (node (node (node (node (lf 286739) (lf 9328754752) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 119852807847988) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 16443490398) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 8191237162221244547104) (lf 2007277) (lf 2007277))) (node (node (lf 81000834017446539126980612) (lf 981870486713958428) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1053942375476985910) (lf 16040452263) (lf 16040452263)) (node (lf 1008927827197329564) (lf 93467615510536) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3309861) (lf 13289062470) (lf 3309861) (lf 3309861))) (node (node (lf 10182981046450943836164) (lf 1035927976698888232) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12752142490) (lf 1117024657037197376) (lf 12752142490) (lf 12752142490)) (node (lf 16577847527) (lf 7674728317161321299980) (lf 16577847527) (lf 16577847527)) (lf 3408225)) (node (node (lf 2214846487) (lf 94564711399468) (lf 2214846487) (lf 2214846487)) (node (lf 127008023044291) (lf 9372063014101892137072) (lf 127008023044291) (lf 127008023044291)) (node (lf 1144045712696983726) (lf 6494019608349008805910) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1008892087498440732))) (node (node (node (lf 1597603) (lf 136348502523968) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 1144030862041055284) (lf 11745468587) (lf 11745468587)) (node (lf 121510330671253) (lf 6272559592575707807752) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148553160883421374) (lf 891813892295540772) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1433739) (lf 1008892084880932892) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491159056) (lf 6711509056) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 140202699612375) (lf 7674755336560062316552) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211569) (lf 8191291225207982391364) (lf 3211569) (lf 3211569))) (node (node (lf 12282224791) (lf 6711509032) (lf 12282224791) (lf 12282224791)) (node (lf 17114325175) (lf 131948912345164) (lf 17114325175) (lf 17114325175)) (node (lf 61030076604459) (lf 7231817312605183361044) (lf 61030076604459) (lf 61030076604459)) (lf 3359083)) (node (node (lf 14966841503) (lf 8043735273822407524396) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 16442818572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1085498367919390896) (lf 7674755344256643710998) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 94561490010119))) (node (node (node (lf 10000375941) (lf 1008926169741606923) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 1035951066443415604) (lf 3020201997) (lf 3020201997)) (node (lf 999917328870719638) (lf 82472499068936) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260681) (lf 12349390886) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 1080949679992897564) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1008923970718318656) (lf 12282388627) (lf 12282388627)) (node (lf 123710025212065) (lf 6493929530858903093260) (lf 123710025212065) (lf 123710025212065)) (lf 3440961)) (node (node (lf 1269787) (lf 1117015860944044072) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 9150666041026793046100) (lf 13356277955) (lf 13356277955)) (node (lf 16175177963) (lf 8781415872393642328084) (lf 16175177963) (lf 16175177963)) (lf 3391859)) (node (node (lf 2885984291) (lf 1080958476085919788) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 134702523777060) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7674593216869081333786) (lf 1859763) (lf 1859763)) (lf 5100699659))) (node (node (node (lf 2751602697) (lf 963856087935942684) (lf 2751602697) (lf 2751602697)) (node (lf 4228259887) (lf 1144042956669141044) (lf 4228259887) (lf 4228259887)) (node (lf 121510733373595) (lf 7453205256490795139080) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 8191291210914331230250) (lf 3211543) (lf 3211543))) (node (node (lf 5570256915) (lf 1144008871808172072) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091735) (lf 1053965465221333056) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772442819) (lf 7674566187574735667212) (lf 15772442819) (lf 15772442819)) (lf 3490125)) (node (node (lf 2214830101) (lf 1080958476085526572) (lf 2214830101) (lf 2214830101)) (node (lf 6778626117) (lf 1053962166686482522) (lf 6778626117) (lf 6778626117)) (node (lf 110621361578709332567638062) (lf 8781587009179482718228) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3383707)) (node (node (lf 55528894341157) (lf 1080963973643681844) (lf 55528894341157) (lf 55528894341157)) (node (lf 132506252353681) (lf 134703329247300) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130791) (lf 8191246166121964421146) (lf 16712130791) (lf 16712130791)) (lf 128649974415371)))) (node (node (node (node (lf 1138821) (lf 117656804573248) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 128649974612020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 5682227753418909384712) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 114359947362336) (lf 2089087) (lf 2089087))) (node (node (lf 702640716170477700) (lf 1053928081825628188) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622125) (lf 9150548930943806783542) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332690001999) (lf 7674638242969750470664) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 15973417070) (lf 3309863) (lf 3309863))) (node (node (lf 14295474325) (lf 117653516058664) (lf 14295474325) (lf 14295474325)) (node (lf 532533) (lf 116554944118860) (lf 532533) (lf 532533)) (node (lf 15503777959) (lf 111060070252556) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 4228112407) (lf 1116987273641459756) (lf 4228112407) (lf 4228112407)) (node (lf 1035945575395639430) (lf 1103469878763061256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 202317723713584) (lf 8781415873493153955862) (lf 202317723713584) (lf 202317723713584)) (lf 9328558120))) (node (node (node (lf 1409359877) (lf 123151745384459) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 1035945568885194804) (lf 15772000427) (lf 15772000427)) (node (lf 9003002017000365523092) (lf 7674512142180183867400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 104464611000356) (lf 3260675) (lf 3260675))) (node (node (lf 783713206245867654) (lf 1080949679992602652) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 131953275027628) (lf 136347495530560) (lf 131953275027628) (lf 131953275027628)) (node (lf 1144037465621479638) (lf 8781587002582412951560) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3391797) (lf 114362497499206) (lf 3391797) (lf 3391797))) (node (node (lf 10805764245) (lf 1035944469373550632) (lf 10805764245) (lf 10805764245)) (node (lf 140200551833759) (lf 1117024657037197388) (lf 140200551833759) (lf 140200551833759)) (node (lf 1630361895557480490) (lf 7231844334202947633172) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506539)) (node (node (lf 10625756950164884652048) (lf 9371900847131911159852) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128656485138570) (lf 134702523645972) (lf 128656485138570) (lf 128656485138570)) (node (lf 811091) (lf 8781587010278994346006) (lf 811091) (lf 811091)) (lf 94562295316491))) (node (node (node (lf 13221666949) (lf 123154362826848) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 1144037459110920244) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798001593970114710) (lf 6125012661583527231496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 108862791794726) (lf 3244301) (lf 3244301))) (node (node (lf 10805715081) (lf 94561490010152) (lf 10805715081) (lf 10805715081)) (node (lf 3557187605) (lf 1080981565829988416) (lf 3557187605) (lf 3557187605)) (node (lf 123709958095008) (lf 8781325796003048243212) (lf 123709958095008) (lf 123709958095008)) (lf 3342663)) (node (node (lf 10537361555) (lf 139646433263656) (lf 10537361555) (lf 10537361555)) (node (lf 13624729795) (lf 9150566962934502342742) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 8781442893991406600212) (lf 1957999) (lf 1957999)) (lf 3539315)) (node (node (lf 12013838499) (lf 9150638997438796218412) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 16443015204) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 7674611231267590848538) (lf 2007253) (lf 2007253)) (lf 117656804573236))) (node (node (node (lf 106507) (lf 1144000075715117084) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 100060658925622) (lf 7449468971) (lf 7449468971)) (node (lf 120410684874907) (lf 7453223270889304653832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 107763951239216) (lf 3326231) (lf 3326231))) (node (node (lf 14161191059) (lf 116553870114856) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 126450683117632) (lf 105015642841239) (lf 105015642841239)) (node (lf 195719848542244) (lf 90169349013516) (lf 195719848542244) (lf 195719848542244)) (lf 3473749)) (node (node (lf 88521223397517) (lf 819749695282135084) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 1080987063388242016) (lf 55531042021381) (lf 55531042021381)) (node (lf 140203907735787) (lf 84672461881366) (lf 140203907735787) (lf 140203907735787)) (lf 3506559)) (node (node (lf 11544076450) (lf 116553870213172) (lf 11544076450) (lf 11544076450)) (node (lf 131956429430928) (lf 16443228222) (lf 131956429430928) (lf 131956429430928)) (node (lf 17114783959) (lf 8191291202118238208026) (lf 17114783959) (lf 17114783959)) (lf 136347495333899)))) (node (node (node (node (lf 1138823) (lf 123151745286155) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 963886874261880884) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734814781461) (lf 7305541231908302716936) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563509310) (lf 6494019616045590200356) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 253969) (lf 819740898383806492) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 9150639002936354357302) (lf 35737416605713) (lf 35737416605713)) (node (lf 69825364451415) (lf 104462731952136) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522857) (lf 8191246185913173721150) (lf 3522857) (lf 3522857))) (node (node (lf 1237015) (lf 126450682822696) (lf 1237015) (lf 1237015)) (node (lf 434205) (lf 1144030862041055308) (lf 434205) (lf 434205)) (node (lf 9076870067985174806694) (lf 6124994653782087483412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 10805829783) (lf 981879282807177260) (lf 10805829783) (lf 10805829783)) (node (lf 5436383241) (lf 1103490769484300296) (lf 5436383241) (lf 5436383241)) (node (lf 132507192107185) (lf 96767089967126) (lf 132507192107185) (lf 132507192107185)) (lf 9328656424))) (node (node (node (lf 2483134469) (lf 139646433067019) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1008926169741606964) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 5903633718300100444168) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 111061680865316) (lf 3449251) (lf 3449251))) (node (node (lf 3288473613) (lf 85768618475548) (lf 3288473613) (lf 3288473613)) (node (lf 131953275011216) (lf 1008922871206674496) (lf 131953275011216) (lf 131953275011216)) (node (lf 1144036915530088606) (lf 5682263784414951669772) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3522869) (lf 122059347443786) (lf 3522869) (lf 3522869))) (node (node (lf 10805747849) (lf 1008923970718318632) (lf 10805747849) (lf 10805747849)) (node (lf 35738356162593) (lf 8634058127770183745620) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411962059) (lf 7305649324896429572116) (lf 131407411962059) (lf 131407411962059)) (lf 3342703)) (node (node (lf 15100813471) (lf 9371909854331165917228) (lf 15100813471) (lf 15100813471)) (node (lf 44535388921869) (lf 134702523662358) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 7305631313796454940698) (lf 2023669) (lf 2023669)) (lf 981879285827190828))) (node (node (node (lf 188423) (lf 1144037459110920203) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 136347495727156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1558297154224275482) (lf 7305604282303086018568) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244303) (lf 122056931524646) (lf 3244303) (lf 3244303))) (node (node (lf 14027071633) (lf 954857684640038952) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 119853479051328) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 7231817308207136849932) (lf 1859683) (lf 1859683)) (lf 3490121)) (node (node (lf 14698111123) (lf 94563100688428) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 9371954913417183887446) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574767) (lf 108861583835156) (lf 69826572574767) (lf 69826572574767)) (lf 3424633)) (node (node (lf 15235080355) (lf 100060658843700) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 16443031590) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7674638252865355120666) (lf 8121147447) (lf 8121147447)) (lf 123154362794036))) (node (node (node (lf 1155211) (lf 774704904525938716) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1008906378532094006) (lf 11879702699) (lf 11879702699)) (node (lf 990912328639266970) (lf 828753600028393480) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277083) (lf 8191291214212866113584) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 6711312424) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 139646433263680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 7674611223571009454092) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 88521223348365) (lf 8264961094718503436332) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561454579844) (lf 1080992560946430052) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203773485287) (lf 7305649325995941199894) (lf 140203773485287) (lf 140203773485287)) (lf 85770967089180)) (node (node (lf 1368103) (lf 6711410740) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 16443277380) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 90170691190816) (lf 16577650871) (lf 16577650871)) (lf 100064886784054)))) (node (node (node (node (lf 1335435) (lf 128649974513671) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 1035944469373550644) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 186922681532436) (lf 8781280757807751200776) (lf 186922681532436) (lf 186922681532436)) (node (lf 140204243271902) (lf 7231916400593078714404) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1187975) (lf 85767007764508) (lf 1187975) (lf 1187975)) (node (lf 62125695639569) (lf 116553870311488) (lf 62125695639569) (lf 62125695639569)) (node (lf 123710025195679) (lf 107761266884616) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260715) (lf 108864805060676) (lf 3260715) (lf 3260715))) (node (node (lf 10256777044238822162438) (lf 139646432968744) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823216672799) (lf 1053962166686400588) (lf 69823216672799) (lf 69823216672799)) (node (lf 1966310) (lf 82473304375316) (lf 1966310) (lf 1966310)) (lf 3408231)) (node (node (lf 12819095707) (lf 1053936877918847020) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1103472078054785036) (lf 1663051) (lf 1663051)) (node (lf 16175177937) (lf 7674728322658879438870) (lf 16175177937) (lf 16175177937)) (lf 123154362794024))) (node (node (node (lf 9463472261) (lf 1053958870366240852) (lf 9463472261) (lf 9463472261)) (node (lf 3020251173) (lf 1080983764853276724) (lf 3020251173) (lf 3020251173)) (node (lf 118211661586583) (lf 6493929528659879837704) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 828759099599880230) (lf 3383707) (lf 3383707))) (node (node (lf 5435957257) (lf 8486511165991677591580) (lf 5435957257) (lf 5435957257)) (node (lf 3691405331) (lf 1080980466318344256) (lf 3691405331) (lf 3691405331)) (node (lf 193520556818464) (lf 81373255860236) (lf 193520556818464) (lf 193520556818464)) (lf 3473719)) (node (node (lf 87970997764232) (lf 1035947767908483112) (lf 87970997764232) (lf 87970997764232)) (node (lf 5033730115) (lf 1053958868151599188) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458690218) (lf 7674593213570546450452) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3457393)) (node (node (lf 15100813457) (lf 9371927868729675431980) (lf 15100813457) (lf 15100813457)) (node (lf 12248998395249496195084) (lf 1103473178908606496) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023651) (lf 6125057707475405668378) (lf 2023651) (lf 2023651)) (lf 4295393287))) (node (node (node (lf 1237127) (lf 1144046255204073483) (lf 1237127) (lf 1237127)) (node (lf 1062946280693858444) (lf 1117019159478976564) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610379350219) (lf 8191047997842755108872) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 12349423658) (lf 3195157) (lf 3195157))) (node (node (lf 1543675923) (lf 94564711235624) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 1117012562409111616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 84671790792716) (lf 7181492323) (lf 7181492323)) (lf 3375437)) (node (node (lf 18143888236557) (lf 1008900880973856812) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778560579) (lf 9372062999808240975958) (lf 6778560579) (lf 6778560579)) (node (lf 69826438324303) (lf 8191264177221939052564) (lf 69826438324303) (lf 69826438324303)) (lf 3187075)) (node (node (lf 1351717) (lf 1008906378532012084) (lf 1351717) (lf 1351717)) (node (lf 6510223437) (lf 16443064362) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 7674728324857902694426) (lf 7986798679) (lf 7986798679)) (lf 126452897726516))) (node (node (node (lf 1155085) (lf 85766202359836) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1080963973643763766) (lf 11745452199) (lf 11745452199)) (node (lf 14832853149) (lf 91268592222216) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 12752191550) (lf 3244321) (lf 3244321))) (node (node (lf 46731190509573) (lf 136347495333928) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819259547) (lf 1144040757645852736) (lf 12819259547) (lf 12819259547)) (node (lf 13208400242012121219110) (lf 7674638245168773726220) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473755)) (node (node (lf 990879889489084556) (lf 954857684640202796) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5839052867) (lf 9372063008604333998182) (lf 5839052867) (lf 5839052867)) (node (lf 1144046262788374758) (lf 7453232285785140805654) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 85766202163211)) (node (node (lf 56628540203047) (lf 136347495432244) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107586579) (lf 1103496271471706186) (lf 6107586579) (lf 6107586579)) (node (lf 25233924214) (lf 12349341728) (lf 25233924214) (lf 25233924214)) (lf 100064618643510))))) (node (node (node (node (node (lf 548899) (lf 116553870213127) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 123151745384500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 16443621486) (lf 14698602707) (lf 14698602707)) (node (lf 2007261) (lf 108862389141536) (lf 2007261) (lf 2007261))) (node (node (lf 95117487743109) (lf 1008892084880834588) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583343) (lf 1116992771199696950) (lf 16040583343) (lf 16040583343)) (node (lf 1826911) (lf 8781415865796572561416) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 13557497930) (lf 3162407) (lf 3162407))) (node (node (lf 10537312403) (lf 1053942375476805672) (lf 10537312403) (lf 10537312403)) (node (lf 12752076954) (lf 1144046255204073536) (lf 12752076954) (lf 12752076954)) (node (lf 16040911047) (lf 107761535320076) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 4228128799) (lf 1035922479140831276) (lf 4228128799) (lf 4228128799)) (node (lf 117661100425350) (lf 1103458883646619656) (lf 117661100425350) (lf 117661100425350)) (node (lf 1974385) (lf 7453250300183650320406) (lf 1974385) (lf 1974385)) (lf 94567328481320))) (node (node (node (lf 7158066364012550996100) (lf 136347495432203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 981902372551442484) (lf 129204361732267) (lf 129204361732267)) (node (lf 1098999269653364932) (lf 7231790284410349322248) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 12349374500) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 85768618377244) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 126450682921024) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245099679) (lf 111059801817096) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244337) (lf 122058944790596) (lf 3244337) (lf 3244337))) (node (node (lf 14429708439) (lf 981901273039798312) (lf 14429708439) (lf 14429708439)) (node (lf 17114325167) (lf 136347495727180) (lf 17114325167) (lf 17114325167)) (node (lf 1630363545429098570) (lf 7305604288900155785236) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391851)) (node (node (lf 1318945) (lf 8486457131592242069548) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 1103469879568367636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 111060741341206) (lf 974947) (lf 974947)) (lf 94561490010123))) (node (node (node (lf 11074117765) (lf 1053962166686400523) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1053965465221333044) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108007568553951382) (lf 8781325793804024987656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 8191210143922015158310) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 1144000075715608604) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 117654455763008) (lf 1466531) (lf 1466531)) (node (lf 123710025113761) (lf 7231799293808627335180) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 10404098780955983101962) (lf 126450683117608) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 9372062998708729348180) (lf 13624713411) (lf 13624713411)) (node (lf 15906726061) (lf 7305703368091958116372) (lf 15906726061) (lf 15906726061)) (lf 3424627)) (node (node (lf 2886000675) (lf 1116987273641754668) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 1103489671851704356) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 91269800181786) (lf 1728691) (lf 1728691)) (lf 9328754740))) (node (node (node (lf 9740061023700435124228) (lf 1008892084880736284) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 1117024657037197364) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066955) (lf 7674566185375712411656) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 12349472816) (lf 3227927) (lf 3227927))) (node (node (lf 10134659219) (lf 100059182432296) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1080987063388209216) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442787) (lf 87970325725196) (lf 15772442787) (lf 15772442787)) (lf 3375445)) (node (node (lf 2214830093) (lf 1116987273641361452) (lf 2214830093) (lf 2214830093)) (node (lf 6778691653) (lf 1080983764853358682) (lf 6778691653) (lf 6778691653)) (node (lf 110621361578709332299202606) (lf 122055723565076) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3408255)) (node (node (lf 88253503491431971867082756) (lf 1116992771199516724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16107962577) (lf 134703463465030) (lf 16107962577) (lf 16107962577)) (node (lf 16712130775) (lf 7674755346455666966554) (lf 16712130775) (lf 16712130775)) (lf 128652189450292)))) (node (node (node (node (lf 1204357) (lf 117653516058635) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 131948912148532) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 5903588682303826657288) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 8191291205416773091360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 774698310208405636) (lf 1080949679992504348) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 9371909859828724056118) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701911) (lf 96766150443016) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 7674728344649111994430) (lf 3326247) (lf 3326247))) (node (node (lf 14295408773) (lf 119852807749672) (lf 14295408773) (lf 14295408773)) (node (lf 532525) (lf 1035944469373550668) (lf 532525) (lf 532525)) (node (lf 127008828350631) (lf 114358605185036) (lf 127008828350631) (lf 127008828350631)) (lf 3375461)) (node (node (lf 6375596055) (lf 1144008871808335916) (lf 6375596055) (lf 6375596055)) (node (lf 5436399685) (lf 1103472077786349576) (lf 5436399685) (lf 5436399685)) (node (lf 1657386792661942320) (lf 7305703369191469744150) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 100064618266664))) (node (node (node (lf 2483101701) (lf 6711509003) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 1053959967663112244) (lf 15772016811) (lf 15772016811)) (node (lf 1098999269653250196) (lf 81372987424776) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3285391) (lf 7674728330355460833316) (lf 3285391) (lf 3285391))) (node (node (lf 1187857) (lf 1116978477548437532) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 139646433067072) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1008928926708973726) (lf 122054918258696) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424565) (lf 122059079008326) (lf 3424565) (lf 3424565))) (node (node (lf 12416376981) (lf 1117009263874179112) (lf 12416376981) (lf 12416376981)) (node (lf 1144019320927797406) (lf 1144046255204073548) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 131407546245347) (lf 7305631310497920057364) (lf 131407546245347) (lf 131407546245347)) (lf 3162479)) (node (node (lf 10625756967207516225552) (lf 8043744281021662281772) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128657491845258) (lf 1103486372243030036) (lf 128657491845258) (lf 128657491845258)) (node (lf 811059) (lf 130851950936086) (lf 811059) (lf 811059)) (lf 94567328645164))) (node (node (node (lf 13221798021) (lf 1053965465221333003) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 126450683117620) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 6272586614173472079880) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 111061815083046) (lf 3293453) (lf 3293453))) (node (node (lf 11879456905) (lf 819749693805658152) (lf 11879456905) (lf 11879456905)) (node (lf 3557072917) (lf 1117010363385823296) (lf 3557072917) (lf 3557072917)) (node (lf 1013431976714698912) (lf 6125012663782550487052) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408201)) (node (node (lf 120407060603027) (lf 1144046255204073512) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 1008923970986836054) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929895) (lf 7305793440084505690132) (lf 62129856929895) (lf 62129856929895)) (lf 3252619)) (node (node (lf 15235063971) (lf 9371999926323713490988) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 1103475378334548006) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 93468823470106) (lf 8523817079) (lf 8523817079)) (lf 117653515960331))) (node (node (node (lf 221195) (lf 774704901304713244) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 954863182198341686) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253867210) (lf 90169080578056) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162395) (lf 108863462883376) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 117653515960360) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 128649974808640) (lf 135802505322663) (lf 135802505322663)) (node (lf 1603336999258325028) (lf 7674593209172499939340) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490133)) (node (node (lf 86322065875085) (lf 7822239236948668891180) (lf 86322065875085) (lf 86322065875085)) (node (lf 14228693186) (lf 1144037459110953056) (lf 14228693186) (lf 14228693186)) (node (lf 132507192090799) (lf 8781343815899115896854) (lf 132507192090799) (lf 132507192090799)) (lf 123154362793995)) (node (node (lf 11074289796) (lf 117653516058676) (lf 11074289796) (lf 11074289796)) (node (lf 131956429430928) (lf 1103490773510832196) (lf 131956429430928) (lf 131956429430928)) (node (lf 17114783927) (lf 8781587012478017601562) (lf 17114783927) (lf 17114783927)) (lf 136348770959412)))) (node (node (node (node (lf 1204359) (lf 6711410699) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508196) (lf 981901273039798324) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 186922681647172) (lf 7453115184498247565320) (lf 186922681647172) (lf 186922681647172)) (node (lf 1720444884026638398) (lf 828755800930730020) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 385055) (lf 7896026204447548293148) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 9150666024534118629430) (lf 62126769446957) (lf 62126769446957)) (node (lf 105784551419033653416149022) (lf 7305793433487435923464) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 114361960628286) (lf 3162411) (lf 3162411))) (node (node (lf 47832446984211) (lf 128649974513704) (lf 47832446984211) (lf 47832446984211)) (node (lf 368669) (lf 117654455763020) (lf 368669) (lf 368669)) (node (lf 16712081639) (lf 6272568606372032331796) (lf 16712081639) (lf 16712081639)) (lf 3506533)) (node (node (lf 12819112095) (lf 1008900880974053420) (lf 12819112095) (lf 12819112095)) (node (lf 180325276237892) (lf 1103492968507588616) (lf 180325276237892) (lf 180325276237892)) (node (lf 16175194321) (lf 8781442895090918227990) (lf 16175194321) (lf 16175194321)) (lf 5100601355))) (node (node (node (lf 4630618117) (lf 1008922873824018516) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 119853479051316) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672326) (lf 6051207670890045292552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3482023) (lf 114360215797796) (lf 3482023) (lf 3482023))) (node (node (lf 5435957261) (lf 1053928081825824796) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 116554944118848) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 122059750096976) (lf 3359031) (lf 3359031))) (node (node (lf 12416458901) (lf 117654455762984) (lf 12416458901) (lf 12416458901)) (node (lf 4362477601) (lf 9150566961834990714964) (lf 4362477601) (lf 4362477601)) (node (lf 131407411962027) (lf 7674584206371291693076) (lf 131407411962027) (lf 131407411962027)) (lf 3375473)) (node (node (lf 10805813393) (lf 981879283478380588) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 16442900502) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 7453205266386399789082) (lf 2007267) (lf 2007267)) (lf 1053936877918584843))) (node (node (node (lf 319495) (lf 126452897726564) (lf 319495) (lf 319495)) (node (lf 1062946280693907620) (lf 139646433263668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1558297154224209946) (lf 7453178234893030866952) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260687) (lf 130853024677926) (lf 3260687) (lf 3260687))) (node (node (lf 14027202705) (lf 963864884028997672) (lf 14027202705) (lf 14027202705)) (node (lf 11437260579116744491030) (lf 1035947767908483136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 8043492070650799079562) (lf 954857684640104492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 1053959967663226966) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 8191246162823429537812) (lf 69826438324327) (lf 69826438324327)) (lf 3449251)) (node (node (lf 12013887651) (lf 954863182198259764) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 1103512761730449446) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 96767358402586) (lf 8523800679) (lf 8523800679)) (lf 123154631229492))) (node (node (node (lf 1269899) (lf 8633850931400998748188) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 100062269538358) (lf 11879702695) (lf 11879702695)) (node (lf 999919527894007962) (lf 7231871349203642138632) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293467) (lf 8781587024572645507120) (lf 3293467) (lf 3293467))) (node (node (lf 14161240211) (lf 126450682724392) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1053968763756265536) (lf 16711622839) (lf 16711622839)) (node (lf 61029808365607) (lf 93467883945996) (lf 61029808365607) (lf 61029808365607)) (lf 3359067)) (node (node (lf 121506840682637) (lf 819749696892747820) (lf 121506840682637) (lf 121506840682637)) (node (lf 116561454579844) (lf 1144046255204073572) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411994799) (lf 7453223278585886048278) (lf 131407411994799) (lf 131407411994799)) (lf 85765396856843)) (node (node (lf 30239724216359) (lf 126450682822708) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704933443) (lf 1103512763743715396) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 7674593220167616217120) (lf 2039929) (lf 2039929)) (lf 100060658843659)))) (node (node (node (node (lf 1597579) (lf 128649974513675) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1053958868151468084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330785989) (lf 5534689829625983565832) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204243271870) (lf 7305703376888051138596) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1302673) (lf 954848888547180572) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 117653516156992) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 140202833862871) (lf 7453376393276635529224) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309867) (lf 7674755369545411149892) (lf 3309867) (lf 3309867))) (node (node (lf 10256777044239291965446) (lf 116553870311464) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11732417495893667069982) (lf 123152013983820) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2031846) (lf 8781325800401094754324) (lf 2031846) (lf 2031846)) (lf 3424615)) (node (node (lf 14966579355) (lf 1080958476085723180) (lf 14966579355) (lf 14966579355)) (node (lf 50033081294923) (lf 134702523580428) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177905) (lf 107762206408726) (lf 16175177905) (lf 16175177905)) (lf 9060515880))) (node (node (node (lf 10000343173) (lf 1144030862041055243) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 1117012562409111604) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804653068487) (lf 7305586267904576503816) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 7305703377987562766374) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 9371954881531346681884) (lf 3288604689) (lf 3288604689)) (node (lf 11289650596080848748562) (lf 1117009263874179136) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1585320401457250336) (lf 8781316788803793485836) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522871)) (node (node (lf 101165137297544) (lf 1080983764853276712) (lf 101165137297544) (lf 101165137297544)) (node (lf 5033746499) (lf 1080980466318475348) (lf 5033746499) (lf 5033746499)) (node (lf 1071986469458493610) (lf 6494019607249497178132) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3482023)) (node (node (lf 1008894837821505680) (lf 1008900881242652716) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1495239061920104460) (lf 1103475377931894816) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023635) (lf 90170288537626) (lf 2023635) (lf 2023635)) (lf 9060220980))) (node (node (node (lf 1368199) (lf 774704900767809564) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1144040757645852724) (lf 1433647) (lf 1433647)) (node (lf 122610379350171) (lf 8781343808202534502408) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227925) (lf 107763548586026) (lf 3227925) (lf 3227925))) (node (node (lf 1812111379) (lf 1035922479140667432) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503480342) (lf 1144034160575987776) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15772475619) (lf 8781343810401557757964) (lf 15772475619) (lf 15772475619)) (lf 3391821)) (node (node (lf 15944730714125) (lf 94564711301164) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150531) (lf 1008926170010091610) (lf 55530505150531) (lf 55530505150531)) (node (lf 69826438291535) (lf 8781559987581718446100) (lf 69826438291535) (lf 69826438291535)) (lf 3219847)) (node (node (lf 29140078370853) (lf 100062269456436) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583965261) (lf 1103512761998884906) (lf 7583965261) (lf 7583965261)) (node (lf 7986798647) (lf 107762474844186) (lf 7986798647) (lf 7986798647)) (lf 126450682724363))) (node (node (node (lf 42334217805837) (lf 85767007666204) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 1116992771199598646) (lf 12819226795) (lf 12819226795)) (node (lf 15101305045) (lf 6494019600652427411464) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 909834889216999492) (lf 3277089) (lf 3277089))) (node (node (lf 46732801187861) (lf 139646432870440) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819194011) (lf 1080992560946430016) (lf 12819194011) (lf 12819194011)) (node (lf 13208400238163494748198) (lf 96766418878476) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490139)) (node (node (lf 990878240020267148) (lf 963864884029161516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5839118407) (lf 9150666053121420951658) (lf 5839118407) (lf 5839118407)) (node (lf 1080995317913796782) (lf 7674593214670058078230) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 85767007469579)) (node (node (lf 88858040197222780681601030) (lf 139646432968756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430150867) (lf 16443326538) (lf 14430150867) (lf 14430150867)) (node (lf 3080313) (lf 104464342564896) (lf 3080313) (lf 3080313)) (lf 1053942375476805643))))))
set_option maxRecDepth 524288 in
private def p28296 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3437246d58e1a1b52392c73f0e551c8639f87208dc71cfc37146d38e7e1b4a38ac73f0e2918b63b2862c8e371d9439247038eca1c6a361c6c30e691c063618702857f1c0415f47318e021cca342c7010d0919fe398867e8c531d7c31446818ebe1a022d9c74d0b651d0e3a585b28d571d242d9462d8e8616ca15fc6ab057d002631680088c5718ac00446298c520022313c62700113e1605c80531f093da607080551ed13cae2418f2a9fa3060c7e84f8d80be3e327a4c5e71e913c4e03c8f129e2301e47884ee581aa3b92049c0750125023e03a808e9d8f017c763420580be08121d6c07b0759083602f820c8413017c104420780be081a105c05f041508ce03c823288531734214438980c20e22095c05d0255023603a808c812301d4048442f8b9a10ba215c5cd0855109e2e68426885b173421646038b96180a07bc07701ed055e03b8156871701841c54fd9869a3bb27ebc04100d13f560688f749d83017c7604fd3850e02b27c2cf8500cd3f4603780df02b6051a7e7c4e5004d3e0e05d8f829dd3131c774438d80c20e327e6c19909693f2e25884b31f93101c23a469d8a8e0962311c56d0c4519d634e86749f8f03541f546c18e021b027e2c6490cdf1d743374fc381ba04627e0c0e9004d3efe0f18ecc9f7b07247dac28500be3ed27ddc02506ed048609080f88caf0a042c240998cae02627dcc0d701593e7613d8f9c8cc31cc43304fb7866a06aa7dac509040d3ece05680c901a606027d2c05f1f493ec636486d98ebe1b621d7c07b075d3ebe15480ac8d530264354811a9f5b017c13b80ac9f57079c186829e9f5300ac0424fa78c861a6a7d2c50d0715196e32d80988ca3194404c4f5b8b460fba0f9c1f304011d163b087450b651a362d182b2854b014c108802f00cd001632186a6800302e410982630001000e19a82a48003014c00087010d1a07fc00280031eb5000602986470cd60002157c5a3055d3e8e33386729ec7002404c8f630c511a7e380869e9f43072c12c4f9f8b323b7a7cec5990565194e32980989ecb02647b281469f3703241554f859f0a06aa7ccc1c91eb13e5e321864c9f2b0fec24484549f2712245b74f9187ea105a10ec07104391a76398869c9f1f1a7c380864e9f1b09dc10246398c721bba7c5c7670df31d8437c47558eae1d5232cc65901311ba63b086e89f13176424786148ec71d943b18f408d33087c04c8f630d311a5e3ae86969f0f25a4186898e8d171d3c3454f858cfa190e3a786429f07015c109802d00cd192e3af864a9f033b0c3874f578b663d5c3874f7980e2015c0e38f79043e3dfe3448f7d8ebe1a627bdc0571ef11b3605a8243054118ce36680990c66196a32ac65501311b2e3a786ca9ef3071c1004f77867e10d41c1400180ce000408c4f7580823b82151c2a301313dce040829f1ee3192c3af86a49edf1aa404c462f8c5e0262333c74f0ccd1aa6333874f0ca918be31786568547196415186318c621aa27b6c55712c1198e3ae86629ed7015401780b91ea7019c04c8f530c7d3d66141805f05c6081277bc7310ce919a677b829e8c5f18bc33481188d0f3d643434f69831604627b3c75d0d0d19c63af86709ecb19c47b1c75f0ca53d8633c81ac9ebf02fc0d580991ea619e27aec09f05553d6e08c80670cc63d663ae863e8cbb1d7c32e4f578eca1d0a1d8c07b07613d563b387278ec21c9a0f9c68d013218c432c41ed83da00440f94f538eba19427a8c05f05060724102473d8ed6163431bc6370e793d3e009802503d53d360218ed49d8b173c7624f4b8ae2187a35fc3e31e1518ee31d86be9e9317343014f4783a607542e44f458dde17f431cc6390eb518f631e87629e8717442fc4f418b9e1852356c7610d5918f631e87510bf93cfe06a81be9e7b17741c084369e77173c2fe4f398536163279bc1cf004d3cd614d89c49e67176c30a46b78eca1ada798c4bb1e5f1ba43b087049e5706dc7954f2d834e3cae086817a9e530fec22a4f278b9a0ffc241810d08513c964c28f23861a257a790c3f508313c7e15c81f905b11d1e3a385b28dd71d5c3754f1d8bc6187a373c6e70def1d9437b4f1b81a60aaa31ac6350d760b6a378c7650de13c661828307058e08ca78bcf150b911abe3ab86ae9e2b008401184e89e27076414082329e2309f41194f0f8c22162c786c7630eca1cda785c5f91e1312ec783c7550eae1c1a782c5db06360b62781c3f3082d3c06007802306e13bfe68382431cd93bf60e681cb06113bee1a683aa9df301ec1a683b09def1a1c3ae86a29deb027c25884af0bda1122779c1a3088212ba1c3c061071217c41c34ef18e6219a2777c3890a17140c28585c8839f07340e785c89ddb01841c34eeb81da1042774c199095d3b9e2e585e30c053b9626383ee9dc70acc05581be80d3016c06780689dc3016c0344edf81a60aca225c27b0b050eae03d83aa888b112c2df84449dbb13243054edb8986182a76cc07b068e0eaa76bc061068a0e2276ac05b01a201a2769c199098e12c2768c05b07113b3e1d0852a9d9b17ec2768ecb8ea61c463b087109d930e8422c4ec78a223b02762c5fb0c261d44761c7650ec503de07b81569d3717542fe4e95880610140134e479d363a5427c8e469d83074413e820c9d7f12241fd84529d7b0f7475e421783f2085a75ec381072d) (q (ReplayFast.packedGroup 6 0x3594130823b0316038408d86a90cca0f447be8cbb1ab132fe0368cbf1a4635140c580e104ce33d265fc06d04c208ec695818b01c2046c354866507960f147be8d5f197708842918ef8996f32dc65f8cb5197601c4130818b01c233d61e586a88d4b10c416980dd0d4a3d9467c8cf519a2099c1e5806f03161aa27b2c0dd00e209847b2818b02361aa4778864519de30641e58c1c99df00b47c18c8d040a33ba7b2c261181a336c66f802d191a16241e5863f0dae15946f8c5230a4a3be466c46a588620b4c6f88f651f8a313c62f8261047616241e590d50d423df436186a50ace0a8427a81f9040e313286ac21d038e081462646a980aa1aa27e2c0dd02be3e9e0c581471f46046a7b2c03301ba320c7b28c589be300cc06e84311be237ac7318f6582be062c11d81471f8a020273dcf831f4e08726f8c03301ba323431f86470d2e198c318811b012e062c6a5cdf11b9e162411d90d5054236fc1098f991b8d32367c18067072a08541028e131c9630f602781ee9823352c60880531cf6365472d8cff1ce6375c1e5826d01ba01c40af818b1ec930466288c11191a30f46488c7f00de057c06f818b00aa0f2c1368f64a1af013c01350d5838a08fc10e50d389c217cc2e450d184c2071411b821ea19f066c077812a9edf06147b7811ea19b14a4865c31904360c0a864c6ff0eda1bf439285510a4e169c30842b585fa3fea156c2b501420ab2863c03d011d43162a9858ca187135c27650c187e6106285fc7030e1d42e61f990b8a17b135c38884eca177123c7c484bd0e161db285ccf89083242de3758768a16b120426650b388fe182a858c47f084d42be2038470a15b154430950ab89023f9a854c27f065d429e2008426a14b151430550a381960fb2850c34d0711427e2a4851ca13b13ac84dc70d0e510de62a3860a86df0dbc0098378a13318dc2c850978dc60f0284ac47b080210a2849c7531e754246374871109d616b420b508f86d60f02846c4010859422e0a8817ea1131b7c3825077a0ee14aa843c3ff085542162438610a1071bac20b508187fe10a283fc4871e8141f62fa812905e141ee11683088a57154429550798b76182a83bc71b0db941d6374848f20e71c1425d50718916115a837c7530bf941b623e906b82a211c2834c40108dd3ebe1538faea0cf16d430544cf8ae602b40d983e5099d41962b980ac836706ec0d980aca0c7043421443bf8e5a1b941ef83bea0c308b429e481b845a0c0a3efc7df061a206a82fc6e30df94176039806d20b1416e0398071209d41661f083bea0af3e5482ac6fb20a71d542fe505187ca02b2827c4d90a5941361fa8458a09717b4312504980e60f44328504780ea031c0565045801e07aa821c3451dd919ee0d5867b01014106065903f8092023281ec04b03dd3ff606a8ffc8d93192c3644cfd817a02c405d8cfca077066481cc0d5015940d60198055016640d439a90378cc6192281ac16301011b0626f853a863f1b0418f503389020602818ce6f205f0e44736502d807a0232815c40708dd11a623480f6a05317b430f41ad810219ec0d65027819e40960218ee08ebf02ec1098269038e1d7a811c34508823bb27bbc269038e3dda7e7c4e71f9d40862c38564a03f13a42e4501d8b9a182a80dc07502fd4066241860aa02f0d441a785c8a02b09e434650139dde0dc2808c71f0df6114a807cefd03dd40360e182a50d0e07fa346c0d70d19402e2838388a01301740d080aca00f17b424f86209ec3198c7b050058a8a400e2b6853ea003168c1f545a18b42182a7ffc0d307d20fac2d08edc9ffb131c0df4ffb865e3fe616083089fef152412d4fb984f206947dc4ff589be1502073c0e702553f4e0d0805d1fa519ee325867a9fe7197c3264ff18a8a15027f7c5870a393fb601580668013046c77880089fd716743054fe9804a0dca7efc1c704c23f7a11cc239043d3f9e2e5860a9fcb00f40628ee09fc719447b04d5d9ab20f241e58d5d1abe3f860d28fd28cc31984004475f847600ac3af4675828e19d4111425384a6182a0f8c1cf03e13f7e7c1863f0d2e088a01cc1c704c208dc01c821f0d361a0c16781e69fbb17b430e4fdb8c360a1c1974fc38dee114a337c0e10306192433781468ebb02043ae864c9f53032c0474f79868a0dd27bbc0811ee73e3c10f434b8696009a7b5c1770c153bbe1a583490b913b8e0238253011d1d962f6849f0c391d8605d8261005e08dc0e2875f843e1a6c3aec64300cd1d5e38584ba8e9f0fd41b184168e9b01b47b941f380ae07ca3a5c0611ddd1d260c28f6a800709940014747879e3dda39fc0d31dc51cd60c28fc280030614000473380da3ea2397c2691ef1019e0298066828f01bc0a341ff80ae07fa042c06d0109087e038821e829301bc0a4408180da02021d2c07307490e0e02c83828407015c101420180ae080208dc0550235047602a811c823f015408f411980aa0462041c06d01051cae1f083ba844701c411143a780e60e9a110c07104411c7e3ab87468e271d5c38f46f38eae1bca368c7570da11aee3ab86ba8d271d5c349470d8eae1c4a36fc7610dbd18ae3a7862a8d071d3c341465f8e9e197a328c75d0ca1189e3ae86268daf1d7439746c78eba1b5a35ac6c70d691a5636386948e171c3438546ff8e1a1bfa37ac70d0de91bbe38686ee8dcb) (ReplayFast.packedGroup 6 0x193432486430dae019c1098d7b1afe3b942929020868702c40158081047607a46c4433b82620bf46b64295807202c401581970b82171c0988449088e018432785b305a60bf47ed8137052a0cec1a183b5098a097c141827909ee18fc32386970c62352c6eb44f780ce375c1098dc6898b171c2e08131032e112403080ad100a0c343e34343852a0bf403e82db1df637a219dc2d3026e171c2e08131088e11243278039052a065c03085b305fa01f416d8efb06760d0a1d1cf9701010d0e0cb8fdb037e3ff424f8de71b9a37bc1978525050609e46e2875f1ba90cee0cb8fdb00c216cc2e28efb0a8606e42588327015a0fa46f38dcd0d4a37ba16dc19709ed0a56058805300da065c03085b31fb610c40c580e10236199477886710292113c77d81e9052a0b6c19d832f093e13140df433b84be09e404c8e7107a239da16dc0e1031601b416d429581c2062c036829505b73f146ad8d431ad209b460e4295805602c4070818b02363bc43228067042a084c7e28d3d1f3234da0f4c4c707d100e60cb85c10b8e04c4224844700c2193c2d982d305fa3f6c09b813b086200e40f4806f0316038408d86650cd63df433887310686411c12f8149089e0a5416d8c1d0ec2304405d86a907a20e8c6a28d6521a20cec69c4c1180c2065c823827904be16cc7ed8d4d1a7e35241e88525098e3b4c30685650b0e0fb23b0c061032e411c12f8c1d04f2046c77886450ec23e0c6088e72983b02f41e286a88ec301840cb904704f20a0c12f8fdb1c86395c05d83d10d510b6e14a85c10b8e04c422482d3032e111c030864f0b6607a401c818b01c210c408d86650ce20524227813702760bf41a1819700c23bec82382790506097c03a80e10316046c778864500de0c9c16d8ed30ec202ec3548d5d1f06393a3b0ce411c4239c405e82a4852b0b4c0cb85c70b8204c42238fdb0892018432785b30b8a07a401c818b01c210c408d86650ce205242278efb0a8604dc09d82fd0686411c13c828304be3df433382951916320463c81c7064e087416d823718d90a560308197208e09e4141825f031601bc02a85b305a63f6c09d829518e631fc64881c70a4a088a14ac061032e411c141825f0b663f6c09d87610caa030c6088c7b190632b40e38525043e0a4414a8916982301840cb904718170c9c7694761832e01842d98fdb07a20e8c1e28cad190e434419d8c708b6701e413f80ac868710c4070818b00de0d0c262c1591f4d0d0e21881971fb606fc7fe849f065e097c141827919fe046c77886450686307460c80c319e90d0e67e8cb71f0633c20f4c03905a6171c2e08131088e193c224813702760b1c0f48283040907a617d82d3032e0bf47ed806103d213dc2628279068513de24c81bf08fa05fa0f4c2c705920bec0cb82fd1fb6018403a904704be09e419382db186e00a40248dd709ee01546108c4f189a314c62580dd00e2071c1078237043a1a6c341862b06ba07a227bc061208e097c05d84f7197e06e42d9821300ce18fc34b8dcf038e087411a80908b6737046e48dc31b7a149410a876089ef32ec2918dc7042613dc69187611a4113de7ef8dce898b33446698cb5181a337c6678df11fbd0d0e16981971fb61714218832f015a127c17d82fd00f606fc2a18159068603740708cb4868701ec7d38cd119be1a9466c403985a6065c2e385c10262111c7ed864f089201842e28039068633346628279015a0bec60843438b82171c098844900c2065c82382791b290cee0cb81770b76011c1298fa885b7011c2dd85c70b82073c03a8197059230da0bbc4c502ee06fa01cc2d3032e171c2e08131088e3f6c327844900c204dc09d85bb056e0c64605825f050609fc01c8d151966345c60f8d1f042602ec19d81bf098a0bf416d433b85a6065c7ed8d1f0b760adc18c816d02ee0b6e68880e505b6182a072c06701ca190216dc02f1dc6344a072c071038e015c033863f1ece3dec27a85df09ee0b6c35c874501ca18a419d838880730b4c3278038847300b402982131f06071c31f86971ece3dec2ef82db0c7608e4038852309ba3be46d385251ade16cc06f83430c4d00e609885c70b82111c0cb8fdb0071302e0cb8fdb0b8a0bec6464039858e0b2417e82fb0b82171c098844900c2111c09b813b0b8a065c64680a504be0a0c1938c0b1b16171c2e08447089230dc6608038986f0184013834d197e06e40464039808e330c34d864319de30e461b820f007133be7c18d809987088c86881c71ae533062e085c70892111c2918cbb197e06e40468091005201240238235198231046bb8d7d038a39ea660c0710a4a311c6c18d6f1b42014c7c181c701be0cf43148640997f06fc0bb8fca99770d341d64c0b981633346618cc11f06071c31f86970446148c2928cc91df2117424c817f037d32360cb9047015a3334608ccc300f6150c66486a58a4a208418687e68c9f171c2e08131088e112409b813b032e0b4c05080af01aa031c069832f0c1a129430d82fb05fa0b1c60886a50c9e32cc6618c0b199633341308cef0b120f2c31f86d70aca148c2928ef91991193e68e8da91b1608860198261047632ec110869b0d3e190c3278c8d0102057c6194cbb8476148c77c8cbb188e14946204cbb80663234320864b0e6602041da815f1ad51a9621886a5196e01b465f8d411a52))) (q (q (ReplayFast.packedGroup 6 0x328a6cec00b003207bc03080bb1b2638cc3cf82a51b2f00141504d938036002c1c884f907023aa43cd8d8506e93646053806100ba36a475682d509f23a5c7ed8eb89b1b0274030805b0036002c1f78ca91d5a0e441b98ea29b17017c02d8c7d0152002c00c868d191e07bc1078c6e9b1302a400580190d1a07bc7114d8789ae430c2ef8f569b0b018402e83ff089135f605385e71af9360602f8e551d6e20340548d8500c23abc3e68d810a2e0e043d04d8584261a3473c480d80b632ba3e6c05d00c21114406830d0f99360e6bf8e8a9b0302741f78eb69aff029c30187af1afb178c2594d7b813a0fa26bbc6150eaf1d5c3b64d7388fa05440bd4d6f8dd210726b6c48306e135ae18c8f1c8f231e4418687889ad311f43054d6580be017419282c105e9357e10982111c353576005801903dd356e67a90729ab317d480b41f384c607ca6a6c2c10609352e0e18d4984e2080262bc483084d1cbe2f7861e8d1f3d1c1024563874a158c39886da816f098405b465386aa172214cc09d01360d1c0268026840709a4101429180b213e40398525038e0a440f982010e5e1a3c14c829d8d86158a148c291043e1a847be86c30ca60a742b1429185260a4462b85629a8b14d42e44d4394fa0c344f245358a6a35061aa83ac995b31b460f812d195934fe76787d98e4a1bf23cfcd3f0f3e077c3ec4d3f83ca07843c44d398ea61c442754d238ae234862f5861c9a3f0ffc68ec5f50b91346e20183729a3316bc1684d1786ce345626c84ea9a270d942754d11832e16ca67cc48b19f216b42d48cfd8a4e3d543084cf98916432466c4cf586ce424220ac5ad082a13c2679c7390b2133c6304817d02f601140474cef89ae13ac1dd8ce78dca1c5a66fc4d919b742742934cd98916114a669c4d90e1e1c6c2934ccf8092024a666c07b00f23fd2665c1dd09d9331e386873a998b17ac7a54cc3848633ca660c1e109e532fe23e817c996f0f7c2c54cb580f601dc23e8472996732cc66583b3198d32ce1da83b71b3932b61ff849f0bda111a648cec30c2530962a28c24991b0dac645c7430dde105a643c3a11d7d320e2a68612989f11e46274c8180ea003403c801d18ff07bc12d4c7b8baa3b3263cc7150d6131ce304825898e301d403b8483021a05fa636c47f2101317e2b38c578e621962628c4d909d9313e03d8077093611ca626c3a10a4d312e1d08452988f0e842964c43880211d2620c00d003a07aa61dc5010b9130e62a48258986f029404d82b29863003400e81ee9857101c2528476984b01ec03c90028c6b18d43b44c1f893e133260ec48b08a9304603d80771f91302e03a8077090224ae0dc817c9043058c0ad8cda900b1c7c3b447c78ada16923d7c5e70c051d8e0af8ce68ec309f40e882068ebf012404741d992560d9448f41d783ae07642e446d98b92076418446d78392081a1f6c4b3013e0fb21d3c3cd067e0e0c7d883a68d8f038435446c5816a02fc60746a58422070c0f346719d4e12e4701466b9d6a12e4705464f8bae184a326c0d30c63065c05645ab8b460ab22b2c0d309ef066405644c59cbe09d4736443f9cc609d473943a38ec61d421a1c3f508a90cee76585fa8673102421f83510b91051e02e814685bf101c83542db89b213c216bc5b3015a01dc184429587423a7a11cc58d044718dc3ac42219f1611520a3c0610889039616b85ab05bd02de11d80811f1e087201cc18b01c2051a003c5c10b8e065c169813b026e04c4223844900c2193c7ed82fd0b6600e403e82db1df603940038c571842313c62f803304da149405b84c5050609e46268c51038e02d411d8f73010902de1da81e918b1001e09d81370262171c2e084470892193c16981971fb60bf401c807d05b63bec07280b70862065c03085b305a63f6c11080071f8a30aa003cfc50316038408d86650db23df46128c3104da14941e8800684433f1461583b503d230b205bc19700c216cc6208c1f188e30ec619803302be02dc0f48c42816f0f44292826d016e0ed404186490d2e1b1c003c3a5000e088a072c5c10b8e04c422482d3032e111c7ed80610c9e16cc09b82fd007201f416d8efb027600ac0588295067608e40728d8b1b4e0ed41e28d1d1b5e36540af826d0a4a09e41598083065e161c324860d0dae1592072cd8b01620b4c2e385c1088e3f6c22482b70632039414181d30441039611d8261016200ac19c8d1f1a2a084c0724339816200ac0af83a319dd08862e385c1088e0bf47ed84490442347211cc2d30c9e00e414a81970b8e17040988447089201842d9813705fa01f416d8239065e02b424f81bf02fe182419c828b04b20d0c11d87af061a1ea21a1c3e91b110ce60cb864f0b8e17040988449052a01842d983391b0a40546c44339832e193c2e385c10262111c169844905fa00e409b807d05b60a5411c832f093e06fc0ac82c700c202b47ed85b30b8a3bec2a182b7034e0c641a182d70d761b1419c84f70a4a36447c68d7c89ef365c7c68d8286730ce44104343868613dc6c890151b4913de2dd85251b2e3ffc6d64343816200ac1208f7684730b4c0cb8fdb00c216cc77d8131026e0adc18c825f050609e411c8c0b1b2508e627b8ffd0c620d0c68c8d87047235f2318cd8d1a3e08e46c144f79a36362411c8d7e86870f44058802b02b206e4258860d0686) (ReplayFast.packedGroup 6 0x16c3c7813d1af639447518825037e002c0ac8d831ce63e0c0c786408017029c04e801b001635b40df4061813a0fa400081470f3a0e4c1c880fb1d4619b43c8805d00c21114053865c8cdb1e740a3839307223a8c00080fb014e19b421a8eb7095e42543c8466d8002051c3ce839301f6017402d88410bfe04f43ad81a70e16130232ed095181e12c20a3c00101f6017402d81470279125e3d1860a828f30843ce8001013a051c1f4418f8cba0c34081414781ba029c04e805b002e002c25b84c7028e32bc0c783d3086a30a433681b90e021e0c24b844f02ae316c0af808d183530a60c7843502351e76613879c9847090c040479d9852308c0308c2f013a1e740308bfb013a3b741f44c2f9d3a0e547564c29800203ec02e805b027919ce0b180b30105197e2fa82f4820b041432f86729713006c005885788fe0dc2406c0330166215a3d1c59f1dbd021612180848f371d642ff41ff838607fa3c2c55309f51d262a9831b0c9d01462e385c1089900063a4801b002e002c000848108fe0dc408980508edf174c2fe40019af60002028c06100b630bc6aa83911aa10006000848700c200643d1880d0ede04dc0288c2318523ab470384b91a6d0146243876f026e121c0a3805f00ba006402883931ca236a481e84351c6e08443cd476f826e13423a4c001090e1e145c487a3101a1d2461184cb026e01423a4c7a31a760184614848700ba00647568e6f1b460f241098263207a38cc26581371c0e12e43b787489a77121c0a3805f00ba0e4c7288da91aa639ca5c4c09d171234ec1c886451a8d34ee5c480011aae359424380611a7635526b2c09d00c20fbc6b28bfb1fd5359604e83ef072219147f54d57971201843c28001090e051c02f805d1d0a36647228e671aa710d4109879a9713016c6498d7b00022e242438d3b826e13325c4c05b17121f523c2c7851aa620360308d891aaa0e4c6b0478580b61e1464980611d0a0e446138e808f4701846b78e8507263a223c2c001090e027403087851aae04dc6b284cd1eb61e841c983911d451e865fc839517dd1e16305859f1a750146243814700ba016c6348ca9188a12e421a884080031e843c2880d00020e4c1c887a300a1354e04e90008f47354c75384c31d45014640680010f421e141c886450faa0142322cd5717e901461c98d8d1d1100063d08785101a00040308e851d5a0e546c98e9c8003203403087850f42365c2638e070172017c72687a300320004152903d1c65000602e80611b46131c70381850172017c72680a9014e014400d863f0c8a19fc0d7868d1cde098c000833505a63a4c1978fdb09363ac482483ab1d553676108900c9b2f0184757480d8f0a1e84030805b101a328c6b7805b19520e3c6c98c9c87470e8c79d4d939aa6363609b84d29adf016c649480d8f0a203404e83eb0986016c5cd8fea9acf15243054d6580b62e6a0f9c20f03e5355e00d800b0b9a0dd26a9c01b001610941b84d479fd60faa69dc0a9013a0aca429cca5076e3062426c1511a9920de2f78d648fab182c04e879d8b3a0faa3c2c7850f46016c41b879d0faa32741b3884c8fab1e8c3c78853106e0d5c69d85fe8f3b1e8c3ea879107220e4c04e805f1d46392c1f785a30f3a40ba3eac7a3013a018402f805b0faa328c7268e9d072a3ab41f785a30f3a39ba3eac7910f0b1e8c3d0810d0f0a0c543ea4d37a07a364c7194c2980c2017c72647a180c2006c0058d371852354c1b987a09a7735bc3a94c2980b6018469b8d5700ba36343d18d3700b60184614805f1a7602741f785a30f3a351a69bcd890f46359c6bd8d368f3b084c3ce4d37872634dc02f8d3d1b2708443ce4d679b120e4c6b38d6100b601746c6c4c70279362e2fc862d0ea1362602d8c2e8f4712dc3d14d878b8616f422447a38f4635ec610cc2100b632a26c1c60b0b3e14823d1cc2119c6360c610878f013a017c00c8d8707de394481e8e3704221e8a6c3cd8318421e3c02f8019207a1e8c6c2cd850422085472885a31c8536167098e370426168c7114d83984235ec6c18d379aba34da6c1c05f1a7a08443c787a319c73c242ff485782c6215a66bccd71b6a057c6714cd782c6056c66b4d818bfe18e631c8f029afb0bf42e44d4f8b9e1842610cd4f072a30846be4d7f85aa09bc7b74d7d80c2006c00583731d39353e6108c2380b6018465146338c660e0a610c38f0726016c6138c9c8acf13e42b346c783161b1a607c5ed1b09303623d860a981330346118c0902ba3082606cc0d181e057c6244c0d82c6056c6064c278036002c1b9485781063fcc08247fd89ae13aa3d0c0610f420e4c1ca8d4e8f43018402d8c29071e309a3c8c01b00160dd23c7c78f0ffa35fc17b879100c2017c00580190f420e4c726821103de38ca3d0c0a9013a017c02d800b003231f40f78c6f041e323c15985170f411ff63c7806100b61f7665783931d5d1eee15c8d868f431e840f187fd03f2215a3d0c7bb03f21f723c7cd8305ee1e3c6c0479f841e0844647478f8152017c02d800b003236342c381ef0f1e31f47288e130d1a165c017879f1c86395c10a80bb04ce365c033478f801600646be8d8d03de145c02d878f0f4208446c58ca88f43016c6378e37042636223c7c587015201843c787a103fa36442cb8da10d1a364c6ce8e6e9b43018402d8cb109f2)) (q (ReplayFast.packedGroup 6 0x86c70a839d0ef60c3418a88a7113a413c394870d0ec636860f1886282d3086c65d8e15073a36d40b48fe708c23f7c6d04dbd86d63c0a6d0c77b1b7a0c444f589f51b4227ba6dec87f1112220c6d0c36b209e0fcc6d0452d90fe22241b5852c82d30e7470a821b1b6a36f44f589f510fa27e41b5904f0e521cb437586e5083a05a41e04dbd9f461dec6f483110b9e21fc444836b1b793ec67d88a64a1cb171c1824e1588fa054470a50e382ae3fea3f4c7e90c41438616083230605437e181819d02ad43762f685c8a1b7179428a50d9892a114a7d3cfa71f45435624486be9f8301ec2138429068e3f025a4c48f16914346394870d1a2941ce37c9072a16b0c3456a50af861a2b6a84ec14502f92bce1868af2a1070ae4168506b861a2ada82ac30d156540be1868adca05b0c3456c50218e361cda806c5db0636184a801c1b1015940062d385f89fff03540be4ffd8dfe1db43084ff59f5e16927f9c5f108853f7e2f384429fb71bbc38b4fc98fb211627e2c5eb0a29379e445831113ed066e6f3876881df066c07781569f630c6c4f14fa7862a0c344574fa391220c444fe4f119e2237c27cfc7550bfd3e3e3a985fe9f1b3be46f44f83863205141824f7b828a0c6438f8f77856e0c127b9c7271edf1ce42c54f678bae154c3084f6589b21e2a7adc1e321853d2e861858d041e13f2789c0d705651efe18889f085e30c8c178477b8f7e1dea783c3151e0d3c4618a830d11593c1e18688a29df30c5418688b09dc715442ab8a5a9dbb0fd466c4437882e10dc1c784ba9da7102c2e446e787ea413437384168a5b136429684ea9d6b42443a94eab862a229a723c31b1c8d39ee18a88949cf33b0c3dc4e7789160e8a738c01303dd21d637b904c828321d40a04e5789823c1c2ff452da13614b272ac48f0979393e79d85f90ba628ca720c3671e05388677685149c2b11c42dc860a9c171544762463d8c7a3e226f8c88f062227ea6f7c52b0aa21c943b586129bd3224c18889fe9bcf1d5479d4dd58aa6193a6e4cdc91b9f0c5418688a49b93221c18889f29b8f01547b74dc38b9e3b326e0c275056536f683786e90e4e105c2d6852c9b7727d418888889b6b36bc18a830d113d36be440831113d91dee446831113f1158e3bd85629b5b178c3104da7839607ba6d0d0830e511dee18a830d0ef51efe186831511551dd617c8bea8ac71dd418887be85230f442b1426184c20a426cbc04f06e506b605981ac8e9b02d43a6463f817e18fa3c2c5d70f0902de05a80b699df0d946774d9381a606fa331c5470cc5021601a808499f3154467c4d1f8b9a347a6c8c1b921691a9601786a49b1b035c8004177833205da326c2790c9936260708fa6855f035c1574d8384d60872001c0bf00051d1e02c87469adb11f46b6479188f61e42170c1d305c11dc60cf87708153067c0544673806619ca6bdc27b1f3d1b1605d86c48f730c6c7994797834a3f6a16fc47d05bd1cd602a87348e6702c43994469833e11a2299c5371e250efe29983bf0f2e15142a387b89adf0ebc1d68401068e10b23dbc3af075a0d4c83547978a660efc3db87971a7535b60a884729acb182469cc15108e2171c18447978f2e01cc03685491a7221623dbc3130f6d357614080ac8f6f216c2a487b69a8f0f8425d43bf8a660efc2a38d3b861a0c4c3d643bf877e0c3440f47e98b820c0a1dfc30d0f2e01cc03680710fd20efc296479182a21e423f4c4d9102d1e5e3cb882e8f730c4c3dc479786261ec42a3883120b61364394870d0f2e1e2e0f184ec8a67351c3f485330f1601cc03685471a75355e2df86028f171e9c149878a9aa7174c6a4d0551d7d351e039806d0a8a34ee3f287c50fb634e682d8d378e5a1b9466ec365078130a637287408a671e2c61485330fc932be1b284f2988b15442c64c2998521ca438687db0f8a30be26c8d129853416c3ed453380e601c42a28547055a1e9c3ed81ed03c238542998e20984707848614c2184ee082a10cc1e10432430c3888690981f008400781ee85c30b8410441c9839208225c4c591044617fa43ac0e70285024606580908407071c101485f8bda101c25284429083129485748258096044a3b1c36b05b5027604e87631b751f5623f84288f9b035c06984d08ebb033c159402b80561d723d1c43b09691e762798cc70b191e66062902c8f231004238478f8b923bbc3c4c4e3004d125e2e784968f070744788475d81621d723b8c46b09611c06380877110de078c43a477183be0784444470190be21a40f288608cf712046b3466d83420cba331c22d04ad19762a986130ed21aec38982d90b5e13f20a4cfa3029119162e884d71a7217ea02ec4f91a910006000879d0c8a01741c88c271b3d191602e805b188918fe0b18c22892f18f430841f3838607ca0c7c44f095d051e0c08156815311ac0ab40a7830a02fc3544061816619ea02fc5a30a41002e3cc877101fe1e22000c00101ba1e7407d805f00ba016c0a383910726191400580611ca23a8c5c4813d014e39cc05d8f830426098c31f86631ece357471b900d03860b4c1008c291b223ada053c0a9092d018600080fb00ba016c030813c813b058c0ad8cdc80c3002c264879d028e0e4432287d480171e740058487086a1f32005c79d00c2051c1c8864500020e4c01680dd01f6029c04e805f00ba) (ReplayFast.packedGroup 6 0x46e60db8181018a04f28dbcdf5066a388a8dac5d50ba629c28d9c10d090605fc8c08f2b0022023a8d8c2810c3d1e0e16083250bde1e0c17a51af868e0eb28d6c3a119f146ae241918ea35312248398ebea19b13742ab90cd0c9d469e1dd9089097546962a8858aa0a7414c39d51a3892a353a11cc2391e7546861ff8426a33f02ac0d28f18a2ef086c8bb519d87f612548648452a3371254308519986260c344c1519787f643628cac0fb034e05ea8c9c2c1064a0c128c8c2c1064a0c0a3c7c027058e1e3a3c2c3810f093f7e1ff8fdea21b0c34886518f821a10ba5a4c48b1691463618d8f88a31707940f188daa31335144fe51878be6138c2e4518583ca078c4715183892a122c5a947838f060c0a8c0c309060a09fc119517f83c6237a00dc01b075d45f61ee84baa2f70c4c4c3517983ca236268fc2c11a3d45de18c8306969f12545a751758b8a0c0a8b9c1e111fd45c67df88cea2db0d948b150f1809a0dca438c1df1281006e8b6801b0f2221c48b6801b0f2243c28b7c2c106420c0a0f9c0bf03e545b600d85cd0a9230328b5c47b080245a6027804b0859459e24586fb0ed241c47c1cf831e81447e2ab911f1eaa193a8b2c5cb058217a42e449ab862626aa784cf091e750c2e160830aa2c70cec68a5161861e255a8afd11f1eaa45128aec30d2255456e1b390f4a2b30fcc5a6515790e243c28aac1e503c62342891c353088543c6878912290e30c3418a8870a2a70dac373515182e6096a8a7c30d12f545364fb830f12c1452e1028514a25744ac4b149b993720c4c51d49cf94ca0c4c4e75149861a229a871c30d21c522be18788aea28f013c1ba48cb919627ca8a2c5570bae1842890c30d155d362e15c8d8aa22f0dac848511187ea13642e78edd09161bec37e86ff0e3e1c943b682b7209e432c7a0510f89b23cec3a987110e4e13b411e904ea1f70dac87ad1210dda105a871c313131935f61868d65862626026a2c30f12cd232e187895c919327c445bc30f12b5220637a8877861a0c4c4c746f592d20c3c4ff46e1861a2baa296c5e70b91090615b83088037006c1d7416982ae438c183401b8482006c87d816910ee152488b42418036152487d816912ae0c5c4404169803615243048605073a09046918d7d21f605a42968315118622dc4658d45119114b6370888c82d3006c12086090c0a35f443b816906261524296830d131914b669185490a5a0c344bd8d45130d14b62a4830d130905a630486051afa348c2a4839d02d214b418789fc8a5b43d4296830f222221f4827821b1ac914b643f852d1aca1d4c10d86f4a1eb0c3c4fa416982d2259a6bec5e31b5a18741d6853506a635f42384f6d8436413a43bc01b062a152487842418036152487d824110ee1524887424184820c4c120801b21f63db487a50f9a1f21c5a87ac01b0a9243ca20ac36b059e10527b6c3150481336e0f188e48483006c87d839d19b63db48a2836b2222413c120823d21e944461b59110a28b0c5c43f5143861e27aa66dccdb003545062478610a1f718243db4f6d862e222266dc549073a257c4aa896909b20dac66d836b0a2e43ec4b34cdb8a92257c26c8f6d19b544fe0a9832908e216fc310513d8e061d4289dc4d72273174476651378572177c3164e3f83f20e0471f51358ba2278237ac727209d10de38586f50dde17641f9848f086d11b623685c8a2672634898c31313f927364e6831314c544be1868888a25b0c4c4c2512b861e27e2894cfb113f1449e1408302a21344244ff4f6d9eda25a2892c5e30c3921c61898870a24721bc187887ca2431c5468a46e1941a258c5288a5906d601fc26b86e10781446e6738d148a5b3d0c505416992be25546a28960803705a469c801b0a5a446c88b8880935326a41898a1e8a5b006c0b48d39223614b418990f3861a21c2296c86f073a223443f888906d6136429684eb048243ca69cc47d1a71443e18a910e8ca70d4c329511b862a446a88fc4dd0aae149a88ec51712c1446e00d90f08dc31b8488cc70d09d543c618890f0a22f0c4c4395115861a444e189897ca2231ca4396870d0dca1d8c12283c090ef22341898876a21f0c5c4b1510d86262622885c30f12c543f6188831521e30c5c4a94c7f808e023200dc07b1c2a05a48788fe708ca0c241638c7f075a006c0098faf03de095a63fc09f075a004c0468c7ea1e343c470a8db4a1e338543bd8e1521fa3e8c691839d221643c4457887d1152225426e85d1057217f43a987270e8a149c1f9854d1fba2282878ce1521fa442c691830d21e22242885d0fd1a460c4418a89fd13ea27ac6a289f6a213155c4fb51078b62106a882c8a522030c3444350ff862a27ca87ece150ef638547d38e15220243fc444889321fa21fa881c0cb01194406188831513fe27d487e89eaa1ff0c3445388b1113a43f626c836b21f713ac7658f3aa1f31bbc20e50f78ba62b4287ac76321e7339c1e050f1911221fc6a2888aa1df424484950ed861a22a2875c87f062227aa874c4790c1511861ee8cee882b17f43a987110dd2105420b4169843638541ce81691a4611848748db5061a0c54453889d1152351445750e99b6a1dec6dd904f0e5214b4386831121cf34541b589ea9a8b0dac32244618b96178c6d68fe70c3a0bec2308d449f470c946f4c5ef0c4105a670a8db502d2)))) (q (q (q (ReplayFast.packedGroup 6 0xaf618989f4847b35148ef815923ba1bd411e82bd0bda0d84186869b05750d864ad896307ea0d848e1895086c313642ea8e9b0ea61d1415b83050606051410d910a857b0c94081830d057726244c0896b09b20fd46c5410392b6258c3d387a512a20fd426c85d51d361d4c37487451f22106415d82bd06c20db4081423da3ba1bd46a29131061e08f292bc54d24c108f618991df24ae0fd42f689f9047a470e8c99191028a086c8858f8e847b27e48ef925707ea17b44e985d509b217e48e18753047a1d147bb910aa2630c3c18986f5064a274c2ea89f92386078447450e3861e495a37ac6f521c60c3c8985261890e412a898c6f52261438e8718966a4ab438c51f479b8e2a1e6a63dc1e509b231ea922c30f244944ce18989eca1a343449264ecb9d9617fa885c6f90e4e11549268625890e15343124d8b8baa362a87dc21b0a9a14a26a2c8cb21f60c348ee90fb1a8a44cc8859193028a17fc3a986f923963e54464510ba2164734899830f12b625646a483a1244544ce186815123260c3c4a889591d360fcc3a986e9082e0dac8a14d45a1f61bd48718d44a1f743ec8ee9133248a49544fc91cd13de27c46a483a113d5497e4a989f913de23a42e9925d83c2470a87dd1dd226605448c990fb24ab0c4c4bf898912d6174c1f984d91b1543ee4fc89ef07e643ec8a151338dea44ca922d1931f46052c25751c38bf23b2e7658c50a333487c16d46958e321a5410b4fc39f861c3a648cc910e6d45e62ec83fb092a088430a4e9980423a6288ec4af1b59232e8cc88caa173178c0bf817d026e180a37ac6f523321bd4465507383c645e27c3c6d50e2d0ff61fe82bd0e893db666d831322e5336e66d89689acb42ec8ca90b899df49347aa86168deb33bc37a8d651f0e3db258ac36716293e1e7c392229edb33bc37a8d6524aa44747b69072a23b488424591c313f20e848af851722993e1e7c3848b061a0c3c89591c30742457c88e4f77828a3dda6b2d24524551bd667792451aca497c187925d061a1bd292fccef248a489c6b2525b890646826b2d2551aca497c92d83130de9497e4bd91ad131149768868962a4b70c4c4fc5259861a470a91fd23f13f5495e18989f09f0f0c3c7c3525590ee27fa929caf524a30c3452b524f8bb2176c4ec524d89b214a2925cee30a9e297a922ccef0b96054423e92450bce304416f8407094e11d436c8cbb075a0b040098f1923ca0284096c08f02fa04b4224524582a2491492446d98db24602924c47d0f6f05443db8472a48f05448369245a33e12ca921c96921722562920c3671f2148fe189898aa47b331c2c84d5b87c6356a91dc2811e3948e61b383f521e948de26e85df0a9e48d60fc84fca46741348d3c7d90a4d44b60128410a22b106c7ed8d1499df3c8c914912d19de4454911830d06ca0f7418788c912ae054423e8401234e1e4288ad1152469310e24181511885445688a831309062604919897aa11342241dd523593da27c44f58483246710043c8815107ba0d948d3c475090e0e748d34cef99de488c1ee836522370e8488d83ba99df33bc839d11506263c9c8d58f2b12f625fc0a283dd20e548be1d083ba99df172c4f689eb09060f741d0860b19de152c28b89f6a25b48bc791cf23225a27d2917d235245248bc1868367061e23248ef923312b148d6917921506ce48d4189898123be48cc4bf523593e2477c4f7923387e643d2918c30d12b535966b289f0a45f3db491191eb22b93db67b69215a21a27e27b6d21523d60c4c4bd46e787420dac7c886e70dda05143928f6d061148b67778372a45735f44645161a22a4582914d10d2255489e18688c8a44b444c4f64f23861e3c8a911c30d228548864bd831313d5487e37b870ea43b405c1c6521b86d63e4490ccfdb09e526de4db830f15a9485e1ef83baa12f425c37e5215a3d627aa909cfa9207605f282bc5d320ad48462a6848722492e2614d8b88a41f47ec25d520d8bd6187a6b5c54d1ad5482e14b82931215088e1118590a4130a5c149890ea40f0a4c2c65205873a4132901c7271d86433283ad0751e0548061b183dd23ff3cc47c851fd891e3d9a8fdc70b0e81236614d88d8a3f34794024817ea3ef0e8476484570b5a121c293854d224947d62a8900ca1530c248548304a3e71c0c39b51f1852e0a4c48851ef8aa2176c3084f19865e3c628f6c3631e051e0e24382de8cc3121c6b641038cc2040a37ac6f5235a450a34dc1290f0518ae0e2862b0d360872120c21b048147ae1fa91eaa3d30d8c1ee91e8a3d70d8c1ee83a123d3105c1dd91e78dc61bb27a2c5d51e8a3e428f2c17b02fe031c047465f8252197a8f1c3f51d9147861f091a49f7700447dd4c1d87ea30728efc4a505bd46268719188a3bb44548eb49ab9356288a8edc2c7060519762ed865ca3b3174452f51d792ae0c3c4f6519f8146467a00ac077002a46fa8ead1bb0605474e03b801d23013cae241810d1e561d7c0bf50739f2a122483951d193a6473e1878950a287450c4aa51cd8baa174c4ec51cb92b20c3c4f751c9a39229042448a32a393123c2458a26a38f28142448a02a33b0e848ce51c591d20c3c46651c392ca0c3c4fd51c1832e05ea8dfc305060e01e48dd50d58ba643528dec07700f20c1a74cc14d230137fe6ff8e9709723a628ddc2c70592009a80dc0772035) (ReplayFast.packedGroup 6 0x38c7938618803300e407180190dcd04462e68039090231b41ff85f5022248b42134619807206e430c475f82a211d236cc1b9007212042668d4909690aee01c840102a2460401282ba8c3300e4240810d236610bc0c090cf23721d7a2c9d1991d910aee24084a682d7028404f832e803312042e6860b02d600642df906280330c0c8e980390902269430f82330b26006446a416b807212040b585c705fa3cac213416b86520c9c01c84810b9a474c3d587b508520aec0b584d3184e414215dc329064e00e424091810db2006430c82bb09951ed63d58039090232b419283291d3204ac21181b9027a46e486381808f5700e4240918e8dcf00e424080e30b9a3dba20ac34507190aee1f282d6825b136429340e3a452477426c80e305820adc4bc812d05760c3426c82bb22860dac187895b12a20fd42ea8c8a8577105418982ba882b27c44e989eb07ea1754646412d807212042dd860b0b8e3e0c67840e3a45204b479280e3082a48c4373830d12a9105618780e3825a3c9477f8979082a22042e785fd0626038c3a9412d89b210544bc9225061e26b409689568d3709e419744159c1625e44b784152451133e18689e2882b20dc599841523a600e426c89a90d360fd4373830f2286362c4b987ab099d1a6e26c8039061e256c3da84cf0d3526a641b841513520aec4a949a9906e10544d486e70626450a4d4c9f118f629ca4b7c9a91c1620dc4bc924512dd20de599803923a612042f78837134a06e44de496f89b226444b78e9b0ea61c4468944cf893e17b42675093a1964932705ce0b2126458485d915ca1c717548b150bb861a0c3c91c895aa12725e47059093242a42ec4c086e7244142ee189923913e1424e4f68abb12fa07947654e0b92f2054420a83050632382c78cd259247d382e78c8e0b22b93c6690a8e0b9c1622024bcc979231200e42408fe70a9606e42dd8feb09a533c616085c7007212040a8906d08ea127403d8f19014206e4678502f893e36427c1c49b20d926ae1868a2492f325e44d54f6f8a96182a7aac49905bd25e601c84811fce152c2e58feb12f13d062a8821b21a13cb63888f6e9dff48e44c049cd9dfe38c24d5c9ab1e4a495479686e713993cb64d0830f15593c9601c848102a246040088305061209fc00c91d3249206e490984d29a93052c8cf4c118bb2176c54642218bb212541fd82210c212cce194814b060926f682884d2934b0c9c2b9861e92f306e426948d58366134a267c481099e18723dbc3f507f62cca37ac32723620c0a20ac0390902126c3db423d890610a2081c7d91d9100e679188cb00724434895803982063c9c01c412d8b9e3efc46a4039847a30444de86f509b200e41608313025a25e426c85cf1f7e362c46a83f5134a10544ca4c1182063c9c11e89bd0dea00e416082b71822256c4b4895722220e844aa4c1189b230442e7925d11e223b41fa8745212530464f485d524ba23fa4dec1031e4e00e408182df090e477c37a8c1105820c4c4de897989b225e42e79170937b054423e85c708ea0e742ea85fd137a26b420a89a29823054423e80390b8e11d41ce810305be121c8ef86f5058230444b48951137a3a6a608c0390206477c37a82c1182227a42e7925d11cd304601c86f502a211f408191df0b8e11d41ce85d524ba443c47f49bd8ea61d443938ec3209e45dc7a049af861a23423a1c3cb04da0262096c9bd1359040e09686f509b200e41608743020604b437a8039058226bc608895a935f04b437a8039058226bc8714103820604b437a84d900720b043a1cd7d062625ca081c23d025a1bd426c803905820adc0ac91d71102040c8e690e3061e0fd44f784370e8504b601c812d0b8e054423e8475021a35226b2c5270fb2115a6a4c4831add35162f885c90f1313843c449cf82a20c1231ec495057d00e6465863d221a00e231ec0390dea18f426c85cf1f7e19de186831311a118f64e78f27007218f437a84d9062625cc4409193028a415c33b49738cee0fec6c586f3861a25aa33bc30d12fd10e61fa82bf8ea61d4437c8ec31f06115201cd12b00723c9c4b940e393da1c4487340398c7a1bd46a48039232635940a2905712b100e616984d9089e472444085cf239635141fd815922f23e240a287670ed246043a286f30382038c21c82bf0cee00e26b2c30f24bd352631e86f512e626bc6084d4586320c140a290569823120c4ac895109123a6c82b875b028a1c2c79684bc935f473418789ef1a920e848a149738c7a475c3739142882b17f43a986e906d6105420e469b934a25cc4d783f31b15066e0cd8f888c7b18f434d922a8c7b30446a28d7d0dea054418283190626173c186863d12fd30466088d459a8a3c94464860d02a211f418283191aca25644ab90bb232a490a6b2c151060a0c6423e830f239635944f64c11939e30446be4f25939e351660888c88d37054434d918099b740bc51f4c1182a20c142e684010f22491c30c86d8939f1bd411e89cf1822336c7654c11862645cc76549bd937a0fd44b48d8b12f1262603e83c08f4b0ae42ed871e8d370544012847d080e129e1d68474825b11f40a8823d0b8e1704160924720da11d460884a71e3202841d68cbb002604b48f244198812434a1b6c48b183a3e2c79942bd8aa247bc7aa8528847b08f4792823d061e0af21b0c30d13bd)) (q (ReplayFast.packedGroup 6 0x11da958c5491fcd4abe2e99162a55b092413c8309033a02b20aac02702aa46fa955c22d0cc64aa612d80c901194a9e18085c89fbb12947ee52a58c0e134a951c36b1a293e5e7cb8732a53f4a7c51152a187262fea94fc36b14213eb63b083028b0b16d42dd85cb0c9a3eb42c2411d81ba047294ec5cb0a4121b646381e310d94a6e4f792998622220a4aec8f3148607844ae518b8b9a0dba5e4c393179121c68c58871137d339e1e18ce709e54a5e0b18700a52b07b402081ef03964a4e30280691fca0962948c54d20c14a3e06583ea9eaf3d5c275420184c60802946c4d7226d439e0c690e6a517181c0da84a10999396e2db86051cb53b3e1f28ecea51317347bc4fb38c0e3eca943c36f17254a1606584d29f93135c2e88fbe9d9f06f42694d659aca0e8476785ad1f9135961d08d64a507151c940c4df0a7948d62ef9234a4ff137c2ba853ca4fb022412e50198b9a4062837d09120dd0bae2e485151e8e0baa93dc22906113fa60088fe885d70a0c1758204a4f30114049527785060b8c347527587be1642939c3951cd949c62ba9124a47b48f4279526f8bda12ac31050ef86c643ba936c40706a530fe029805500b230fa61ac18b030630d2002c02f042a0012935c3ff0bea04a42244c0d8b9a30327dcd1251f723c72934c48b1a9d499e2e984891e1506b60c181aca4cb11e42408156a4c704bc8404fc387ea13641b584eb07423f0a19dc33b1a2d3eae636847f1c3301342134db387f6312a693c5510a5111b6236830899c3151c11683070606171407a80a90a811a2626f8e188d031a2434586810d4e3eaa216c4830859196e2b586c08183061c060865a99ab33540af815b19c1335666a81631b6532e66938cb89a673bb40098ee09a5732f4695815d1a65349e697815d1a4d238e4a588fd03ca238a92ac1df03c229524bbd25513be077c4bb525583c607844a8402f805e4952930c2870b010ba6105820705d23d1a92fc01f06e5046e070811aa4bb073c81e501d88fe407214fc44f02ad0016002829ea4b317dc2905255842a019a924c0d707d5491e04f83ea81e703cc0954899801e226245ec07100de334244cc02306e5219e2a390aa84fb226443381f9117907460e8827d040949162a98dd524870a6c39e523f87ae0f2c25d52398a92095a142c2850415210623d8840a463121c2374d418b86350423a4805900a1852916c47d1fcd48ae1ef8365242b162c66384eaa4271c843b551eb9baa3e048614f739ee6149a8f3c72b23ce3c0a797c7110dd213cc167841a8c6b176c31a8f328db73cbc20b422f845e089401c469f8d3e1b6a3c3c07900ea09543c351e5819a134a048c091011a004c0238663075947662b6853ca3af1ba436751d39c8a0b5473e51cf89be4182872c15121c907f60fe84fca3970e7429d51c99ace00e28e1c1dd2185414e829858ca36742fc27f51b18582206a31cc6391e753d2e26b87670ed21dac38887130c6e3d2a8cfd061045a45d2830c54720c118fe019863e9c33151470c475f88fa1d7a831c48320c5021605a808482ef031c0bb414f88fa053a853c47b214d32b623f8caca33317a417b86029aff015c6bf462f80aa18ba8cac18521cd1b1e03786c6a31f1b6401c51778bc618741438daca2e71c442794223844617ea267c4cf14f545c62a6858aa2c30d8c6c046f5844a0c1a140c61f05021bd418380f502ad159613d8564a2bb06a425e440b89163cca00ac07700f2028c0528ffb002903e68dd8027020e053420580f896c70fd420d4b4da3062d345b15159861a288a898c027029a46fa769c5c31da504860838120a257065c8544e5b8ade14f272cc10d212938662b5853c9c2f01dc03c8308998739646618e1699ef33dc72d8cff047e388a67bce19046e090c67b4e1999da08ec70c5121842a00aa520c09b014a0aaa0a7c14f148134762038d1ca2233f2c239510f84ea09ec29e510d861a473a885c09f07d134067138d010486399a7aec0ab1eb93c960508f24a08b008482251098dee41c2863cb47218e2dca873c0dd0235431e5c18b3123d62daa85dc525043d0d4e1a983aaa12744845094ed385823b4c2fa85c908123232801cc931cce084c7224fa9813e12d26afc283040d161617a82f8824703242c240f9824603e2253c47d081e053c2534b378f6e456459b4c758be63ea42e442918a4a0a42635cc7518d6357c70845858b0a1692769c5f51da526be4d788cc9f530b0c8014c8980923ea22c2c0a10b0931d663a8c88a0070b140134f83861a28ca7b7c285040d1b863708a4c9e570f742604b4d891e2d32792c3e90b493c1653d855714f13bfe88489f89d330f745504c75842a083c63a4e3d8b32095a613cc2715d1382e1868a12984f2b746134d499cfa399c19a8dfc991338f46af8c8895bb2b742458ae8965f0f7459740ed81d603b42e44c118b9e3042678c1b720053236000802698f707e47824c27955a2b749008abe95bf122c9004a41881e11c24dec5fb1e76476248cc30d123126b61ee8a0e93530f741b18ea292f30c6c1b6497393fa299c14d88fc92df022412c483795420c3450247b595be0c3452047ab9d0a3a041c88c928dcf151c36cc4810c1518662a88f0e8577424c85641119f021842071d231130100660718039090200642e390628033006407180390576186408886d88c33) (ReplayFast.packedGroup 6 0x36443bd476f853623e231cca0d16fa287c1b18b7f14c61dbc51d849b0932299431c8a2e8edf28345be8a1f06c62dfc5318f910dde1d6c3b78f3b14c91dbe5be8a1f141a0d8c7c886ef0eb62dfc3b78a6296fb2df480e4b8583721dea5bfcb7f0f5e179c28b8b85143e11fc1ff91a11dae498c2244b85890e2dfc24f8a650a2e296452884d72332278c4fc87b90ece1c445ce8a0c96ff29445178b7f14192e0e188888c96ff145c52c838109ae1774689870f0e0613fc47c81f92332278a1a5c34b143d2df62a492288edf127c3b78a2e8eeb1dd4756496392c60c5c01c888c96f745ac0f84b7996f22dec2ab8b7e96f315442a98b788d032df45c2854f170502d610781c3048602d401a86809e5b17c422440ff958203fc4584ef18aa23cb468a4c919922162a768c5530e851a660388698869717342fa83ff1a3e3eac21381d706953b3e42f8fdd0a1e429a6cec1d11b37082c6c9c2830605076e11881da9b07120426941038742040c2934d4b89ae2e7268cc3ff2102109c0268373068a04bc2244ca38e2648d25f4c31917d1320e1bd8448987713542d38c830a79300e17b87ae97fb120c0c04bf983da07bc2a48fa097ef3f3c7f84bf386ce0d9458845958b2a182a5f8c3db09223c225f7c50905092fa6160907c876b326c1da8c9897cf32cc6cd4bdf97be0764492423b80fa08ec6614be5a02e3bb20ecc36303b12f7e1b381d897bb3e0468a4bdb8aa249325ebc0cd1a212f4e0be804502f52f46025804702fd2f3e029821304c63d4a051c09b014606fa5e3c36b22292f060748156977f01148814bbd818e2ee6022808c976b15b48144bb3969a2dca5d7c3dd21123caa5d6c4ad034a33125d5c547045a096a5d4c3e10b151ab638886ad1a3213b2178c56d0c3d049609282c105e12e9e2b591ce973f15bc0564b9d86d613aa5c8c49f1f4513de03d84f69527067c257477582de0e5465144578742432422b474389ae485239acecf015918f61fd863c8d0b069425946518a8e08b42a04631850e18c2158c27b0b360ac2323c45f02ad144e34286468a233d1c103450f868a402a1f7c61b1f51005e011800f002e46fa1e2c50f0a2617221d2c26d21750dd62cd83ee805f02ec017433d834204aa179c3c5067a0e92173d017071109ae1358ed085c7016c06780ac854b061c132865085233bbc86b426b80263b52127c50518750716044818082df05bc64e83931d4505be1c78391195104662888284812f3a6c549409597962f1c1dc8b9c807b0fec8d3400b80162e6c01e8beb02762f0a01ec03d05a61dd201ecbeb00162e6c09c8bb10272172c01e82f905c60b9c11a8bb7012e2fb439a8249049e19945ee8bcd1efa07146c1403d807a002c5cd403d807a04cc5f5403d80162e6c01e8095027208d404bcba5176e40d45d84095801616d42dd82a9046a0bcc5c88b9f176a40d45d6803f1dc100f6124800b173600f4949400b812e172c14882a504922f0417c82d3012a0b8c172800b0172168c2cc81191b3a09a41388bde823302e40298bcf176604645e98bd700e206147788742823317345d987351ed22ea45dc816f0d2d002e5e085cb05f20254171800b05a60a941248291177e2ef41348d9d017a0dd204ac2a504922f7415285cb1782002c148824905f202541358bed0522071415280630b962f04005813d0b9a025c34b816f05f20b4c11a8bb7177604647b4426b85a604bc1738ba717562ebc5d480b904d6367204ac00b0b962f0417c82d3054a0924148806301f604f41738bc317ba2f5405c82691b39002e2e58bc105f20a94124807505220aa409b8131012a06d40dc800b1761161603892b6801716ec2e6830305c61614005821117a902565e08137012a2ec208cc6651efa360a04acbc10b9604c417c82d3054a0924148823517ba2edc0e280dd012a04643328f7d17a2364c0cb8d8317d92f4612485bb17a12f669508c0097a305b41844bc1854a168c5f4839507262f949448be6854b0a442e585cd0b46166428f84f517822e8c60182a517a614345fc8bc987220dbc5f942a581620a925e0c3950b9a1a1e1b78bf4854b084415286871a951cce1ca87328d2f011408942918b9615242d182910b32147c34b824f178e2f2c9448bc88d2f173434b873386de2f1a34bc5b7046a091c8c5853d17e62f645fb839304da2fbc399850d197619245e88bf10d2e071c85d43b7809a044a148c5a30522093c1ca8bca8523168c148839517450a462e58587072a0e4428f85991796300c5fc84f5048e2f6c344826d19762ff419e83b705210dd62d18bc0812f4b04011800f0b9a0dd42d18bf5072a300204ac2d3012e02540c68d9d17da0b8c5ea47758b961dd2960c00f05523b845cd4b918b960be45c8411fa06e047a944c04925111cce5d08bef19761ccc1da8bf0a57f0c240ce8302a57b06d426852bb81960fa295cc1dd0cc544462589111015942de47491551225320685b8f908f53152464047738f520c543b947a98f521de2695c07b00f23fc241ec3e1098120e603c883d0d1220e23d4c3170f51027604e8d2a8ee70c4c3b94ff780ea01e47fb51a78742469c2295111814601ec03b9110a56f09ac3174813861a204a666c547199901fe03f83c2a56b01d403c8c3899af40f40bc4cb999ae32e2185c07900ee0c941854ff980f201dc7fc52b3880e))) (q (q (ReplayFast.packedGroup 6 0x1944116854720020c1c18c8797050e221c9388a2f111637c42ef886103f20a6c16c858d0c6e1af2443c311061a221443d839d1f1a19b480687670df23f9c4438ebf1fd93f9e188830d110a0e747f3847f1df636d422683f521b2220a800c311061a221416485c10b8e051417e80a901de36b47c682211fdb111c4414fb19f56172c8308651045a151c83d8303257e0a1c305832f08ca178c07b85c89f57172c328822d22ca17a416090e108da03dc83d4b7da1d60c345be4c4986ca485a61ac1bd01b109a61f285a4843f071c134821e986730d4624818518653e262a384e7045614f234ec22d0d39357603c8d5c9f0f135c0f184ee969f2d3c5b745278766149a083c10702f13dc67ec851496f346ec85445658c3e1594310468196f21a02781cf0323ae0e5a79bc4d71a253c4e5f285149e1f175c24586148cc3179c3304f09a21e3c4a75ec13d1dc2033c0688e728d9b0f842c84085810a3dc43664eb587fe42049358a61068a109a72bc0cd1ee9393e006925e9c43389c733820f1c89375e26e92349b0f410412e4d5b84262f7a68cc07504a9317e14d886097e3008c009811297d30e246c34bd7826213325decefb06a611221dbcf01076d2ebe0588fec97130ffc8584b85856609525bec31511392dae5218889035227d2549c56d1fb903c6078833c951f17542e78a8e8bc330442f08a9a94cb0c340604a63969a2daa530c109021e009a52cc0d50c6129462ec91408123032c04842f387660bca1bac0d706e9016e02d8bd6948f130c95d42b181ae0ac251dc61b24c128be2a291d8802b007c00a4a1f88f641a20bac1751779196e2a2865a917b01b445e4281864e0a02506c34d224527e62f28e2084c30f541304015801a00524b1c4a9227d0b0e1619186911b07b40f781cb18e51f9e063903e88d711ac549418b80963cda08dc18b02351f8e024834706e5191e0cf80e902e2191a3bac1910c1e317a0b7c16f0eea3a723f0c47f09951dbe141820a857f0dac8374125a2fa1c1438387110eaa400468940c18182298c15f8a47024a17fc3ad870b1e5628321d1cbf904b904960928a1f14a2030421b8a62824b27e415f8a47035222341d18a610b9a120c092472b866e395a1d1c0c114c627e45c28b8885bf3ad42ff40c1857e291c3bd80c114b20e8c2f182df143e28342418a510cc2135c1b28a2f1a261c267c38ebc8747030452c870914c20afc52383e314ca0e8c2eb85531e1e162c5be848f145d0b7e3848a61057e0b7c523470993f21dec15f8963148e1f8c3f38549245a283480c8a3b07ba287c90083f506c6121c24591e91f22299422886ed0dd236b4371870506520f0c7958faf00fa0cdc12c82ff1bad0306060851714c103062f289f90ef60afc5238a0d07c2030450f848314a20d943308a2f0e1228ec621872b073a164419b8bae8e130afc4fc8a0d06ca291c1f0830f0622122425d87050e0e1c2438886df0da218dc27983c3073644842c846619a323d22060c2bf148e030416fca0d07c20d8c16f8a3b24023e4424386ed224a18dc8b842df857e1dec5068363148e477c51791e714a20e743308d5a81831dec15f8a4714ca1dbc50f83e317d228ec23e8151141a35041b19075145e0b7c2038487018245943f04be9857e291c245920114191dbe15f8a4707c629945f482bf148e27e43b784ba97d31dec15f8a47090e122c3c88a3a8edf1dbc3844b7d94ca27e439b8ec30c9e2fa47d849e3891e35da47cc54920311f9635d82d88e8317841c084d703f213fa1d1c9f905ee0e8a395c365057e291c1f087390e821b7c67a870b0e56287c25d839d080248c23f0c5db13c511562ed848b1aed10de67a8f8e87470e8c53282bf148e121c247848b145e28ec16f877a874723e44f18a65057e291c1f18fa8853b022406c4125857e359c4b140c1853a298415f80c1086212b45238a650d7e298c4fc81250eda1c2c21b915d143e3964446412593f229842188a65057e291c8fe8f8914b23ec42f282f7024a12ca14ec2bf018210c4523829d0e2e1d6c7278a630a2e294452c84d70fc1030622a8a2f14ca03041d18a630fca300c89447e594ca11540608a5914a2135c30a87670e221f866898a0c8c730b0418187610cbd0e8e52c82bf148e3d0c3ad829d8e1645f450640c18b0e0afc52387e10fca13d428b8a631e761d6c38583a3092e09cc7848bf1097a0a74060445594a228bc22a8a1f1e4e1dea22ac2bf148e356c53042bf8ef6120415f88f90c7229844fc829b16fa127c517849b14760fec0dc848714a228341ef83650b221ce436f86f90786115403e909c857f23e431c8a6116fa121c5328f6907b20afc4f189f91f531ee414d90990ed53da60dc8d829e8f175c2a98f4b1ecd3c368cc812a970711fc8cc80e781e6039c21442bf857e4664531434b81de0c1215fc77b16fa121c15f8a65093628ec24f8a2f07f6174c91485fb0ea61be422a81450696287c2e6847f0c16128c3f187e71256022412680ad064e0c1a1a5ca0d16fa0afc532849f1e8d0afe5be848707460c6479d860d13f23ec45c182c116fa121c3f187e709020c141818151029a28ec31e82bf145e0fd41a5458f8c263c342c7476f8c6e1dbc2c84b89971223e25becb7d13f212045c14f5389ae48d27a3d161145d2e161ef8a0c96ff401c318876496fb2e1426646398c72) (ReplayFast.packedGroup 6 0x2d7a918d07311e1485604f84b2a42301240c052018b9a17228fec5cd08021722734c27304ce39a2190c321064602b28fdc30d11dd47a647f830d12393f0670c8fc089c7138c2e184e114c210a222ec25708ba09628ecc00b1eb9386670c8428a3af18242694b7b88022dea5fec10d17f947560de8630a0f3127c1d4434b88f241e217ac34b05e9474e18c819a8af715ec0564b7b8b9a2dea8e0c311062a27d23bcc7791d1135b607d842c9a730dac8b140018ea23b0c3a9872702a211f400a87b9090e41b469c8d6d0b8e086c1ce89cf2152413c0cb8bd3000229928dfc57701593dc67b886c0a05309640e7845c976b0b040cf83048c470fec3dd42f18ada15145da82f10c4617042de902906093eae47c85cd09063eaa8ddc5ed094a18828d3c6630181461e2bf861ea2eb1c3c38d924ca2e30fec9464d4587fe351274ace950851305e304825c87530ea430e485381420faa054c5ef01510ed61da885307660ee460b516b89461882599c2c1064a2ccc4e7911ca2c3043424181b90302134c6448cc89adf120c0a88c4319d235ba8a0c5e307524492226c1a1089944fe06482b29e27170c2e38f129b1f06748e048d58902235234ac1e118460a3c34a40018002363a6aec0011ab9221e0008886875300041d44be780022f9a75ac0011d69062e000818a8acb00042b24a61800229825bcc00116f12dfe0008b7e94b3000452c4bf780022fda27bc00109ed1e2600087889a8b00046a2473580021cd25cfc001173d0a4600082908c630004318513180024ab263ac00118e9444600091109f6700047d94fb980023ee2896c00123a940e60009038a0cb00048325129800244c207cc00101f133c60008cf0a24700048dd5121800246fa3c7c0010f1d3f060008fc09a23000468845b3800216ca16bc00105ad1936000864c9f5f00047d750478002411a0d9c001036540ee000903a9fc300047f040ad800202b274ac0011d29445e11690e4a00b0e84750446b8ada418411685c50b7a4014184846b0c394456240867b214a006284cc0010bc6127c84c510382a2464a87dcfcf20c1235600088d4973b16b45ce47bb83c61eea828c39d0cb53fd600090511fe943968028fed145d438626f865b1df60eac012914aa1b30e8466f50d786d60e847e1921119bd4326010912ca177445c7c7509d89be15d42a1509987521d92846c22d22ea1942844d0e50ebd41f62e3875ea0cf11e42b6854520ce41a27e7c0011f9d41e6000849b189e0ea4834506f8aea473a834c49b0c3940d688b8738a05311ac29d5001864e15e430f4fed89ca0eaa7f3d1fb1751370624d84cc820f05340834027800234e48368229004d325e2ba8d209827034c6e043b5876a304a63bcc7709f2325a7d8ce851c8a13e474640618066018232ec1f90cb93eae85280389e8711ec8464e29889e0eaa712d1d31b3138467128e1109f238a26d2c21518f9363e2e380271ae308c41844ce98a8e41e483d4ce5880203da664c483085d32ce0669025085d149e293858a92bb0c94178487190e225720afccb302be05746984cb3997a056c6724c7b9a1e058c7064c5f8a8e1b02338c6711d492dd611b8ce888cf119c1a949d193a20a3c583456f81ba15ba179c52505e52d9e5ba8b67167e478c5924a8f8ba62a3a5f3ca6108552f5e6d484b91ae1221e2e48027881e103401347799d1a1624733472199662f9c66483b91b491bb630f84b48d77065c0df458580aa01646c7456f831a16122b1c04103dd13be5eb844688cb134c0cc84ca875318842668a590995055626b86ed0e2a1b4c39084ef0732084427f41538bd2180a054c325232243ec30f40918ef2455c2b1822d012205542e285bd09be41ec95f81531be240142b6861d01523ebc607866282ab02448ab822d20c228bc2ba8f428123455c43e822d1f1a221c43d831b0bb60244830854d0c261da435d8155257e0adc1d48ba7111631ec43043a9a2ae0244830856f1be2317c2c1415590fa455c04890610ade3e34443887b0bb60c6c2a686130ed21aec328822d0ef2158c19780ad06060c1c15b85bb05920b1c0ab83a902aa119443080870d3a31ec2ca8de718be37c22b7c5770ade3d0e0a98df08123221c8ab822d0a8e171426f8303257e054c1978df1050e0a9c29f869d01221692443d157045a1de42b182c121c20c0c1908fb122ae08b4160830306323e347a190611f5615344434f43a2ae08b487087790ac6139c26f81531be23ebc34e845d808e07ba0a9c88b22ae08b43bc85630b0e054c2e28303257e222422e8fa71e86154c7c68327227607747d8c663175603240564f439f4e455c2e890530d7b44ec14592b888bb21f48ab822d0b0e222c0a985c506060c6427285b709aa218414d845d0b1a1cec39b87131d8648d4327887b23223e3222ed157045a151c2a685530a7e3e34892860b08ba0eaa0a9c87d22ae1944830854d111608b42a38df10ef2158c44486bd0b1a1ce439d87110eaa430c0ee86631756443c22580c9015a0ca495f8f43060e3e9c0a990008d7b455c328856305161a74331804703ba44ec7d38fb10d7a0ea48dd4c5f90fa455c8e785751f1a15347f382c110f640343b5863710fa317c2c64fe7a2ae473c2ba8f8d0a9a137c11683031f620c64443cec51f4d1af68ab8fb10b820adc2e38311061a3eac43d90610a9a)) (q (ReplayFast.packedGroup 6 0x2b942ea85f90eb218dc0ac881d103e1d6c3858aa9097b0f845d4883d1a8e164491f826703123d7a246c00115522b2c2468ae50baa2bbc68d82bf1575123600083fd15fe207c40e81590baa17e43ac875b0c6e1c2c554883d07c2351c5d481890b2212341338f5e87fb000455485d500020ff47938abb057e2bba1fec0011596000455485d5000217e43a986e911f247b455d435f80f201d412d41b7836e0712030c31511450006000915700c2000425e85d50372120460f84cd090e0d7c2fd87511d861ee4440435f8baa48848b68f2284db13742ab92348003175413685fb0ea6018425e872b0f0612f4030826d0baa17ec3a9872b06be08d42408c0b196a000418685d50bf61d4476183fd142647d450743fd8baa17ec3a88ec30ea61c4495183fd23ea294a000c30d00022802395c7111e4e4a621afc26d00c212f41af872b0f0736d45be85d50bf61d4c38892a31b751cae2ea85fb0ea23b0c3a98711037212046058cb5099a121c3dc92cb07fa345c59443fd8baa17ec3a98711254649421afc549203a0182136c35f04da2df47558db50baa34e21afc26d0baa0d7c552833b15390d7e0308481037209b425e85d506de45b455b8363099a12641d7900515a909b603084bd17120d5c79390e31d5500ee3f3825c80030c342ea85fb0ea61c9c3e48f4509b2458c766803b06be00041368a168003477c0008a2480c31e0c03085d50bee0c3487f8b7d143637c417c83dd0e563a242d18e6684db0e841fe826c8f07018418684bd1e4e321c6de85d5057e1e0c9614dbda5922822643cf271d361d4c38885d525951e0e1b183dd0f0518ae7fb8faf24fa02b2030d0790baa36f40308eab1b6a0afc5be40618baa17e43ad870b0ea61ba436f871102b208d4643833b15c22a941ee8f2b22fa0d8c1e1818900c21072136d05b025a413c136862aa1833f94813825c94370f8486044bda59e36f425e85d50bf61d4c3748a2b143647b450452c98baa17ec9648752897b36f42ea84bd0bf61d4c18692c98e224b2268dc10d1a354b660868e171b1629826decdbd24b14b3e18684bca1831cac1114dbd9b7a4304876d26322ad430683c8dbd91f236f225ec4bd0baa17ec3a98711259e3aaa6dec5d50bf21d4c38892cf225d362e163822906124afc5e04d1b837212040c0808b20c6346c6644c879b162ada50fc00f025512f62ea85fb0ea61be438884bd143e1ba46de90c0943f12040dc9063021a42541f8817b199205141ab8d1515aa3b2455244bd943e12f464350c1956e2b1c8f68aa49b7b1c448ad8d8b985e2a72643c5d5156a2b8415f8aa2897b43b450f85d50bf21d6c38587530df225ac6c58819158e2a9425e8c869b1717542fc875b0e161d4c374871109b231446de82cf1b164304558880b07f612f455950ed81f6175450f85f90ea61ba438890ed25b23142860c5f90ea61ba415f90c1153d321e6438ad4943f287c9798ae0943f17542fc875b0e16120c08692f3158e00e447c8af107c61afc2609267090e069c56a81811e861f8c50f52f38baa17e43a9871109b2458c617835718ae0fc46c589eaa5e327bc189897ea5df0dac86c529997120d5c68a8dbaa2030c3494c50ff86224402452d0ff114928661868a1889b7443426d89d2a5db39ec4e952eb861a239a974c30d10c126ce14789b2a5cf0a4c4bf52e5a0821692971c31110c14b8661082850b493c96610820b050a3c9296fc1f913ed4b761c2851e9b770c346dd4da1862a368296dcc2f13d545568aa90b703c2254a96cd2d91b7b27bc4f58dbd13d94b660f182cf1216430448652d786220c3443d52d587c6265a969ca9d07422aca968c85f21421292967cc2f16f94b3625580ac9d573aac4fa52cb9e8a0c34964487386220c3c439508b93de156e18a88a083fb13742ad81fc869f0e341a78426a0f300e48ab4bb586462ed265ac5ed20f1009e65a80268bc3174c2f044a788fa422a250c4a125790bb601184a681e30bb407840b584c602d25e7c0bb179d44c603a9130850302ac140423b851608ea152c0bf05494aae2a392aa800b02ec0024a0d8bce2832896d1bd22594b26617833b140125ae00c8f2289b70c4c4b5435d86ba136c275515b867616a48ad489f92fa0c5c44f4f138b7e3c4a963c549203916267518e6d0b123aa21bbc04d06ed49861c28514a38b0ca419382d68cef19dc8e2514da4c245ec8a652c586c229da835ca2b061a2b1a7a2d06b143512f623e8d732116069c04584bd090e009a3c1c5d5061a286c7a28f0b0f0628da961cae1061a290a876cac721822ada42dc55114a1216642d905b10b10d2e2f5834a9bcf379c18a90eca25f470489788a6969f0ccc0cd4b4996922d3a960c31b11cd4aee02581788347068c0d08620a573476c22e42479f5e091c95f526f803611ca804c5ed015a40242558446a26b0ca49374c4b8baa44d23bac3f518950f5e1eb877498ff31fc12b52b7818e09626a2c5cd1a894ab618a88628e6b246423f832d0e69011e023804b03014a866788180a057032c12c4919865615cc39744a5894a40aa47dc91911f54a4e01c81bea51b29843ea5271834a12c28b5c911061a23ca79fd10b1e7d31fe63f825885d309dc174432d8bde0cb48b5526388fe173408681b91992134c6b38c8903014986186914ca4bf136401e4b5f922a0c3447b4b4f969e) (ReplayFast.packedGroup 6 0xf7c91e4c8b85824a8489345dd87e617746454be99f021ff257dc4e517d1297657d830d14b945668ac8abe960b2c141868a66a5572cc41b58b46962b0d9458a52a983ae2c9a950c2c1064a206a94ccd15018143de2e790f688670b0421952839dc60302318c6311add49fe11491daa4fb0d9c1b28a9c836f120c08681b6a4d316ec36c4d1980f2346292bc14d0611461e0858c8c831739c40c5513183c603025fdd27d17f539c60128e70a25344c4894517da2ae15342a991cf1bcd45d64e9831110f5396e1168d671cb616ec696513d845a34b2898c23122592bae934918719b122fe5758311117d43f65be90fd061a43f400080918622024287ed13d062a0004898913d058607744ff913b21fa41bc4fb51638a9a473a89ed1310586077400088b1227622a48379156a2630b0c0ee917d1e753aae1ce8cd89b770c4445a41db858e076a6c0c5c322792e260fc8a4e85870b0c6dd82c31d5510662b6876485872df4161830d062202443bd879b185d0b0e1618419211500f624a803c914b174c15f4419a2ae0d949578d810ef626346da42c3a2ae49fc5c488a5217636d44c6877b05863e341929191043644c2161c77b058242ec6da83ff0b9a3fe42e7917522c61064161835722d944c61b2812524ae43425c4d15724fe44c45c8877b1f1a173c8b1835706d62e246da441b86d6106a898c2c11756206c8988662a4ff2df400091570a8e198c116898d051636d41b586451bce49fc9418ba71f1a153411c8f10a3c3113c77d4f718a8a1a240e88f70a1c30c648cf502197b640848f0501b944a42ec5094f9386ce36023c2c4d70f092e162f58b849967135c7c9452d8b9614b20edc4e703b507f62ef81fc8bc310c42f0456b8ad643821ebd01b25410f162e683c484e709cc1eb4135826a32ca4f1c5d913c544c60649130a4fb0e445fa47e9845a33843f4498d845a4aac0ca898d001e004c7a1927b0b8a437c83d527b875619422fcc7110bf149ce0f19172a167173485952678b9a120c1bc523f863215348cf45278aa2149a859c54721650e9e79b83a6a453154c65b517d8ea60d948b943a7a2fa0f741b28c2f0916123c1dd83a7072d17e61b585f8a4430d9c500521986d613ca585cf4d027210ba0eac1d50a7924a64948b0aa423237c18988f6a41f3c9c8ab5203815a06f409e51cb9efe35724aec5ef12b946d60859210a36732dc90b91878a9a472a893c3250e5e449c8c351759e761d4c3a8877b2406379a8b6c3ff17cd4406880908a81ff03fc4ff513d86a614ea886c393192543e6891927a87a7006c959434187a60d02871c31510d543767138c93042a399a869c3df14253e5e7cb8bae832b4aac0248baa828706d40de8b9e827f050c09f8195025542761218d0a9fff02247ff50758b2e05ba80fc0750f3e33dc3c34b8589be407c2e440a580f201d404d80a51709407e64b846721393dfe04f84ae843f3dfc10f500581ee03bc2234f718ada17ac26f8f709fef45d46284ff58a92186c7fa4fed839e407a2bcc579015918ae2a4862a9fcf153c1d08f728f8f15143e34f938bbe07e48d98c22907b3f9c41e4b3b96760dac5914f5f880e43726a4c6851a9122ce1f183df1165164e1b5859282eb05d45df84d29b8314f47f6853e931b4aac0228baa915f0d8c1b388b490f322bc43c898c9a5f31a470383911c0521e64578878846702ac11992be99fb153467e4d2d86064afc1974c959c0638341ca8c68969b34b460d4537a48e12d2297cfcf0a5e01e46b7452d881214b2297c57d1f9e14dc29780a516991f962ed86130fca1da243cc31110f12d065a28551168d2c9e9548256913f227c5a0836306ce2c9a44fc36506ce2c4a439c873113d22be18b88ae978f3a5c64a83931d252da67c98b68889b17042e381a508992ece1fa8bc6969b160c6b74a63969a2ecc531848916b92ce680b844896172ce41b18b1e92530d941b38b0a924f24a424589268be317c43c485149a5b37046874cb5996a323a2d0c4d301ae16841f54d2584ee1a3a66ac2111ca132f665c8c090722335465e8d2d02ba3492696cd2d072234ba491c3df12453cbe6478e73072639ba73dc36720e937c6241836e9b830e4c685458f8aa2163a6dece4d1c960e3c72846a58b8a14f2289c5130d4936962258d6f8a7a14fc03d8fce8f3f35bc3cf8c6f0426388a6b7ce431b4a384a69ccc6f1c6e0e4c7194cd39b0a08441ca8e3099930dbc0b74cb5a4e639ca643cc7d1c960e547284c1f983e31f263acc7d1c9a0e4c7284c1f9c960e447264c0b9dda05ba5ceccd318a106be05c81ae95cb15446484a1b87ce05ba451d20f0b2120761b392191c8118ce87c87fc899f44f42fd4433a1a61e2463a434180b20d04219863287fb2a8c1b58ab480030004267800107fa4b142ff915b0ea62a0c3888c2e87fb00041fe881d1e4e043468d8cc9221a4b141ab91b522c5207696b92ec87fb00041fe92d707fa000440e92c5061a275c85d89d4903b0ff40008f27021a443447c830d13b227744ea89e51ade0f8493389da87fb00045368a7713a639ec85d8a6f1e4e46d48b6400187fa000491447c988f237023c1cfe504b91cae2d6841a87fb0ff4000877a891b11f40a88d4087fb0ff40008a6487fb00041fe848d1e4e2aec2ea8aa90bf61d4c3748f550e9e2b622fccb9d1e5d0ff600083fd15fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23cc52181fd14523f7488b41fd89ae344c38787030e8246644ee40e59b66277406084dd140e35942f183bd14921f5c5218d130e1e1bdc35b87030e3607f44798dd70e8207e42a6855914523c748928fdd134a0c649668a3501ca02bc36391f69b6746646b2ca4b0ba2359450c85fb0ea61c445038d4b148535961de8a491a7f27cc645c8cb11f243fa1dec8cb1486281c26b83df06ca3cdc91587170e2215342a786e50e7203042c88547045a0a2c29f869d073a01f41de4c798bc6322a3cdca070e7615342a88a4d0f36313e1928f1c8f3713645038a4b0f36344a39dc4d924551a4e4f990ff1196281c3498fa323264a84192910323221cbc2438145018228d410d8c4e8d27232c47985e30b0e27742c887390e761c44349871318f2291410b923703ba03045d58663200244fa63cca07119641bc0608c2f2585313e2a68d6493f30a9c4fc4a599a7e36ca4e8c469254d253e4e8894e923b0a4c14b891c8f93078c2798c7905a114660f190bc8937492c2c6434b86961f2428c849b1f6e313c8ea449ba0ce126c23c8a5920d13ede28c9067093611e43108a598b7e006c2374519893614646d6851a8a33313c24d84790a32296426545198936449428c4f518aa21d5a51fca3f1ea228c22bcc57921f53d467a88a109d9b30ec76647a382de42c485387a28f0b154c3c291f30b153dfe23f86609edb443c89f4f6783da0b0a7b0cf53217e1ff27a8cdb3018109b62ab826d242640325a6c4351699272623f84cc85eb0b0417a499b933a155c4cd490392ee239c46781e5120525367b6894d1392077c52b451190e206a485b42ef85de14424e7c54902a211f46b391930b76002c70a89cf238a1e5c7ff85a49e5f05442a88bdb025a086c1ce8ef3a0fa0c2276cc07d19cd395e8e780c09b2746fc8e74aeb87ea2baa6bdc4d9015113f618c8d4c899f174426784fc970b49b45c24ab58116096250cca1915692cae23e8b2a9abb45848ab46a391de07844ac468f841617ac34743718ba20dc2152c30d11e1000e00182a50d45041606f815b020a3f4249fc93f0a41355e1f48c8188fe0dba638c0bf1f6d31a68588bf0970b3bec2214b7fa046429c779418b9862062a5a6c1631ec24652595c15119d11bb62d98d5d0dd92a6e23f842e945f171417882fb145d27e611282588e5713c4377872a938f320420545058bb215448cd42999db20fac7f4836f11320a6484a40b981723f8a0f5c6570c0614140f5851c8caf134409d8657138e134232bc7e119910dc62ef85d7153508ce7288e73042632a20f5c7e106de13440de84d10996182424082330586395c3f0837120ea4abc80580250026141c5bf859903d631fc0a1c1430cad0dc6006801f06e2402c83a42338fc2134411989f91cae0dbc4e3907493f3132c2408fa68467132c24082331f4d005e07780171e1908ce26884cb138e16643f0836f08f21204304816f019a1e64770825d257a04ec008800d001e2e7c30185c10465271e957900b0f5e179c20489bb8262111a3abc48f0eae29424b3ce0718d20e4c70644ad889e12b24a5cb2b165a3d9c59848e391c6252c92a918512cd252e4a59255138d26ce0d285b2927f180c2f2851c8af7120c33041b587f6125480841939ce249ea051d199036a028c201840507fe10042e385c30af626cc893819302ae33c44fc822f1b252086410893e9367355c09d83ff08063bb40da851709ea0f9c0b785091af626ea2bdc51709ea100c1ff84010b8e170c2e691e51dce447409d832713663b7c2bd85092072302c4ddd2b31a723cbc5a680b518e915ee8f2911d1f8a44940e88f511efe09545c29292836b028c0da81bd137615ec0568327241926ee1ff84011f9a145c7e387e0927f2bc4489829313091dce4dd828f127d028e3b98c7101451dce28b800d003a07bc0529161001a00740f780a50ee5472606690248cab4ba4431420f9faa3f5c2d2420180b201cc1e6865483ff098c10781fe816b070c05a820f040142de8aa90b713ea077c4c24ff98c12096c12e82750eb92db657888c503522db25acc5cd09062d6493191c896d30c340f1891688673fe42194b598b9a120c8524b4996d22d245ac474b88761d2a965d07b0b8a194288cc4d91d92446437d52c986ca32dc66384f2a58b05446b485bb06114ade1b58ef0a06704340dc9032a5673fa461e4aeb8ea61d4437c8ec315d54abe283838aa55311048675231a192073a5b4cb4916d147960cb81991b593ee60558fb8a30339341078e329f73027c1594e6184a20ab24d9c5e517c924e64d988d7121a0a5c49c49b393664b9c5664e5f990a39841c88e5e8b37166c7dc517f9efe0fa2895c1d118420952893d12b06093dbe32983aa9e6b03448f242338466055c8c04f1781420fa2694c16f0c02487265cc2791e3926ce14d89b2850b1dbc1428f1c981330240af83931971267e1c68e84929325241ee83df1381252696a899e8db70b1478b45a98b521b6a410c821051e3cd2410c8dd052e25220afc15f1b72057c4108d289abf357c7b78f1c8e7f411c12e403b8e7e00ea63fd2b718fd3cc62458f311e4141ce0e792a89c8311fc2694de5890e11126f0d17f12c105561c081551c81259614d828f12c924c6918907303c2256a493c927126131766f28de107223172384c3650e123cda856c37308552f765ee90ac9f03) (ReplayFast.packedGroup 6 0xc5c1fe82df153a25f453783650a8e17541ee86450bfa2ae43a987590dbe126c1dd905115790b7e93e82de87fb0ff416f8a188af7415c2bd8ebe8bdb0c34501451396b214821b4c30d000243f407283690a26280c5958a0520ae354c2bdc145073a4b2a289c30d239a17ec3a88ec3000243f485d8a1513ae2cac8c68a2520de445c289452d8a8e2cac550848b15d6171421c4513800217dc62587d707c242ec11186bd143912f65499116894b453c4aa43cd940e3d0a1b4d1dd2176450a18bc31306d22bcc2ff875b0e161d6431b8317046a17dc18790790f821ef48a190bb13da173424190a5097a1f5a1bac58b0c4a12ea1b4c23522ad0cfe188877684df0a447938a6083cf176c57240ef81de151c80c85cd0bda0ffc077898d039e079c23d88411f8212920f3c0ef052208b42a385ed0fd237041948797200a2e149654105a052095a077cd871b3612ac7678ee7195a17b414883ff0b9a15ec1408105237a187c641854d015e03bc8438bc1025e0c1c224821b1d8e141c2bf81370272161c154859724ba32d46438c950f3e098c11a82a10d4e1a0c0f3833710c5079e11a851304de43447fb836903861d240f3426f922606a44a040ef9b0e17b4082861f0a9a46f4767857b0502320c33086091b363b9c656829107fe17341ab850f1dea03bc09881331a8a0c1c3478c3d04360dd44b3826f055214b2137c2910b9a0ffc6c385ed1d9e15ec1408661084a041430f850f0d1e3b9c8de8c83195a366c77a813301de18246a28c3d06ea31d45e3826f0262259c0c38d39060e086c1ab80af0a9a0ebc218857f09ea14b489f8c090caa084419f88b316da078c447433f9846329465086cb067e0f341c1452d8f3e144c868912e820b04142969086820b361c6cd82910f2e17b4767857b0502198430484ab07fe393c9599009020a356415492e4820b361c2bd8f11195a361c1f38d9b0bda3b3c2bd828107fe393c80484ab1132055c2e68ee72566198421282910f2e1824209868f218214746c58ef518ea34e42f88131005201244b38c09116619541088c2d020a31626c5c4410a1604f417d8edf18fd14b61ff8d870bda3b3c2bd8ee7025e11240878d8b207a0ffc213860906be2c9c8b682fb06a214b26cdcee70bda0ffc4f98447025e421a6c3cd87052200026c3cf271f4d35161ff80110042009416390ad25b2351423d92d09ab315247d7825c99733e8412e4a619f4e139e87e912e87570c6c6ff422b804a151c273822b075517d687c8c8c8813385c65c8c8c878b45a40f74291878a0b04204926b070a17d41ff85cd039e30c4607829122d9102693585cd1ab20e221e2c3c51e4e04a416085f507fe17348438427021e18241af8b270812075c53043c5a4d604a416083ff1fd2226472783451d6a298464683890c120f1402480430cbe0974326813c87570eac2a0437586ea361a6b2c2111c5d34fe346902a9a2749fc01c4cd3885e010c74a4c11833202b22f0cc110bc22d72655ccab1ca6084c73a4cb9839a072c86f8efc98430744610825698e308a418148ef98e223ba0efc1e303be2662641d2cd1b592bee446825c85c33b041708d9a9457101c07b472b87fe421c76b84488d67427c0f646b183c60dac16886b10d661c5439546a395f61a8c5154afb83c62bea16ec2b90bbe1adc381913705ba13fc1f881151905322e12e8041111931c618a8864989b3ac475483911961308e650820119491596326856496733e0c5684afb83be26c24a1c5ef23260c948c88fa3033e472c30f486ba0ca02b430f82790b49144e48b886b0352250a017c513005d09ee13d8cb891b747c446d4657893e1d942cb86568ae715240509177054e15cc2d284c307d12bce18980e494cf18248a84a5582a23bca526cc510181292e5798a54949340c46474a458a1a0722521cc23198e481a51ac3811d5928a618a88e8940f120c6218151068e0eb467491f893e73f7c287912493bb16e478949bd830e31c24c4c1c922550b1626f8afa82430b14090433b8ba60cea0f4c0d503d123ce07588248faf496453341f583ea334a3cec079203d1e6e2518ff48813102459c452f89be14ba3a4c30d1b41102e1d0840b1f163b723a0c1730d391cf626e8c4c8d2713d428e45598a8e126e31b86e30e2a344c1b284d523650ef626c8551245503964798a4301ca03040aa8a49077a29342a889f305361e6c2c689dd0e6e3b0c8fa43bd91e60ef40aa8a49140e27cc14d83df0d250ef60aa8a49140e27cc52585ff11e61d6414d863724e903964f990ff140e0ef450c8a4306d6039452284df1196055452489f320c219442a6839d11e60a6c2c6879d0e72077436f898917550ef693388ca866347d48069163018107f639e900c82ab232c0728a45174e03040aa8a4b1a7e28648ad8a4282ab039428b8a4481cb13d44f980e5149a055452589bd0ea23b0c6d989dd201a1ee42a68487119600042a3822d20c2290c2e190fd20da37020aac0e5149a13d44f98155149207f43a48dd513ba0ef416080c1219a1c9c39c8331093507f63b5863702aa29240728a4d2452281a0aaca4303fa23cc0728a4d0bae27cc6458c0314320d9c0aa8a28877b232c18c91b083fb27cc87f89f313ba039452688f304da030469f8a1914860d9c4658549245a3d84116854d1b8103966b283bd1492232c50380e50ada)) (q (ReplayFast.packedGroup 6 0x180c33d83e52332195c2d185971e3a44942d981e9098614ac12a8fe502ea023450f813c8a57303c1078825067a04f225cc60d00c215242e580ef0b2e449476d917e867f42d451b428d861a28e2030c28d147a0c34030428d851a0cfc22cd055142d0cfe030830d00c211643da8061244e147483780c11a2e1c4439c927514090186487828d0f6a27c482a81e3103a0184561902f15420f9c1b789a915a50a3614684b9067e346c783433f851a0c34569833f07c60a3448781e315420f9c1b28ea3256638da25ccd7d051b0cfc46489f10972039468d828c897327c4478829b0b960f8c1888591110a1ce424191ab06f21c441ab929888b30a6c47843cf8ee62b6a1b4cbad1a450cfe8578a3c85db41bc000428d8622221211dd20911b226020eaccc3047608fc70d41ab869a0d5428a402b8312058c0158033061e3e12040c027030a03748ca86a90cca199c325867d01020a340d54193830a12e45a641739972158a039cab715823d1c55c407187c23d42037c36b212e478a036c76103aa0822035c7d9188d009e0138f8f03260da403786f900da01ac013807101ca0cfc7938b2b0f9e15ec3e84071a16601b2037c3cf00e205cc039806f0df24134036882b0f8a0c54595877e82e701ac18787b080e30bb436f81730df201c4036806b061e0c443d98b2b0f010f3e035830d0f9501b632287530dbe0bb41e7883100e601b466e43cf85da009c82d8f9f0e510da6186806a8327064c035407180d60c34038417380e601b4847407180de01cc3e5904d0fa101ae3e08d3b06d201ac411802700e601c432287530ea21c9c76183cf105214ac40f91b106323b146ea8172879f19143a9872706d24a8440f905b102d0da63e08d3b102e009c3f985d5000201bc03990fd0bf61d4c37c8b2b1022413422c880907f63c9c407406b80de01cc1e7877d0be212dc40b87c110060c4c3d688f900d620248a9836880d7009c30685f100d600041e7877d0902396a035c7c10be20f3c3be848100d618942a283130f5a0de4934800b0d3a206c04483208c4b1f042f88817096e0f3c3be802700de01cc40f831320b61eb4394872d11f21d5437f88091e7641341b445f18c4a205c2f887c08c4b189440f8631102d19162ff80268c63314484d905a8c4b20541e7877d004e205c09283170f5a0b044ae8b2b103620a440883191ced17c60f187928937300c4a143c1a326117c7d14027804e0f043be83cf862a1f021e0c027061a0cfa0b9d1630fbd009e01387ed004e0c344134027879e009c0b98193861e34ec3d34173804e34ec3e04027804e05cc039806d1a1905ce0c9822d02e60eba0c9c173004e22f40a583c103260eba1e0c2fd0b960ebc7b7869d0bd2178c34d41939756467c29a819282e7009c035806f00da01c423e815102fa33441128cf0804f01ac2e58173004e126c1e082ec8937022423e89631ad209341838437864e02b21e0c06b0116022420785cb00de01cc03883af1b96093480c8f6b0781103e83d822d05920c1c1948578878301bc0398071075e372c6db82491ba60cdc40188111012435c40f402782e601bc03980270a9223e4916849b078220bc4168803105641c424586fd0dfe1c943b6905b0f7220c43fb82c120f50f06176806f00e601b41e08845143241341b5909687830f04408830d0fa10f06037807300da41c424586fd0dfe1b8c392876d0782416c1b5880910761ee483d82c10ff10bb640b830d0fb5009e0b9802705da103c037807310aa212c41a85f120ba3c9c36e8875107d103e0b9802705da0224045840f102a0c34072440f80d601bc038840f20f6151c11682c9214635bc6e683070c623f846d884b91ba1103e0398625105633e441842ed80de01cc428882310ba2124838848b0dfa1bfc392876d0f722004160907b10b1009e0b9840f05da208c419885d07ba009c18c831b1a9a2002013c47d21460224045806f00e237346ed827f004e0e0e0d2911085db022c23e806b1656009c1768d41090e17d42069165086e200c40f8383105110de21b807300e2191441887f70bb60c6c6f74645a0ba0e0c36e8e790ffd103e23e8173011601cc038881510a221542078b2b004e350442784670aa214ac8b287250ff61dac806440f80d611d4207840d0be91896037807300da41641c186dd2212211a297c52f0ca117c6037807300da2174425884320b2417c7ca449b905210de18687f0877f0224045814b029a08b43318d931b4905ce0b985cb077e182a1fec34b075d0f3e1df90aa870701cc036807120ee41621b4c81110520d2c40a4125a1fa000416f85cd09060de418b90fd05be04944c189750baa17ec3ac863716b227044a485910536236a092c36909b61754092848700020e0c2fd87530eb21d6c38886df0da61c2c1d3888087070d943228c9722990da618b90fd05be0da44cb8383090e1e444ca84891e4e264a1c1d0fd062e00041b4896d132e0b7c2ea84830b9a3c2c852894886d343f416f84830b9a0de4000435d8b861004201927a85bf0b7c21b8a1885bf10dc18b82df15063a6c3a9835d1402146448f435d95063a6c3ac8637132200045878ba716220f8c8b1858a85bf0b7c87e8159062e04941b283dd0bfe19141b487530eb21d6c21887110dbe1b4c385835d09e60eec1e183971e560f3c059803501021b241c142df8002) (ReplayFast.packedGroup 6 0x6cc2ff87530e4e1be407280c12176281492683430a9a121c82591c6836717fc3a986e9061a17e40d98aa91e420b3c76542f585ea011c195432d8a9225bc056432b939e0c944a18cc50c710bd60239078836733d456a4047a4b20bd4195846112320cb4240862b0cf61ea400581b3015a011c0448bf8865717dc195800088c30bd41e4c95d12d50bd617a9156865710647b8851e85eb139c950832b09ce0d2c17683250502187c2bf850905e90cae3d4854909ce2464176832d06963ebc05682690ae20b0c36b832505e90c7e36c915685db17ac2f1851e84cb0c3455241d5998607545ba8cfa847331540ae8c14843f46ec7af82fd185506563bf88e8824706540914203843e080a111cac9061a28b20c8ca010182311c50b4169861a030e1768abd153a05a40ff8abf0bfe1d6431b87530e4e48940398ab9156e36d40618a191752153418f91cf15822aec8c8910304364b4c82740c3956e07fc55f85ff0ea61c440618ab113da06441958aba832305a4912819125422b020c8d22503222cac559419183fe2afc2ff87511d860c7c8d140c385da2af40b481ff157e17fc3ac863705a6201c5c88ac1063e08e42c58ec5092e099406183c90322088a18fd22500e62ae41768abd0a9a154423041ffa33205a2039cab702d20b4c1768abd09ae27b418f8abf0bfe174489d8fbf06261d6431b8073099e16342c580c303fe098c334407380e62b044f682ed157a05a4189897d0a9e4a8455d431f80e62b040b4831f0a9a313a18fc073158205a41768abd09ea242c5218c7912f901ce1768abd09ea1834276831f00e6242a276c2ed157a175c2a9864f1e96242a18fc2ed157a154c18f84ed0b150c7e1768abd0aa60c7c2c684ed8e721c444f68f5b12150c7e1e4819102d20b4c40382650186088e18f862482d30bb455e816915722adc26b82231582154c276422382d22ae455b8223157e148c5374223956e05a455c8a6f0bbe17ec3a9871124fa1ff20b4ca6f05da2af40b48abf0baa2a741ef82230ab2482c4be455985da2af455b8169157e29bc2ea8a9d0bf61d642ac800082d3242c1768abd02d228641f18ab714de36d44f682b903c62a741f3836f24fa4b246738e2f0f9215348ee807d1ce203ec8e783ad094e2aec9698e9e82d347740b48ac112160d2c55b906f157627b41768abd1eca1c5c3728a9d24fa4b4c90b4169956e17942e586b7157648942a388670d7215dc874854705da183489e822d0b8e0b240828fb902d11ae655b86b71576473c91246b785da2af426c855109db48ac54e4461a39e2aea176c90b156e1e043c88a6f05da2ae426b8461157613b438786b70e0627b48ee890b0bbe3c7c91f92348a4727b428c890a88c3148c35c8461007221ca230c5490d721e440928abf0b960bb455c8d670f262b046da847d08c11e4e35c8c510e1e3b0c50c82ed15724514243848b1b6a3854559479185da2ae426b919922722afa35cc6b912151e060f189ec8d731ae455f8ab705da2ae47e489ec8d7347742a485cb0db236d2195c6b918a10bb628b89ed157e1e0455b880b1216078c899897d05da2b0479d8753174e1c446288aba85db3314691879b06560bb23c0c781198a0c9455b81250a2e2afa3c0c9ed0f022aec5d391128f032b044f68ab709b2145c35c8dc3157d1ae60f1890a8a33135c2ef85190d721c7478f8d6b2469118650c8a9d13da2adc23092d315760c4c88b897c8eff4b7c4e9467f830e09944de867f01311df62cb917f0c3900c60188d028dbb17fc3a986e90efa1b743b9c30d0ee51df60f682c3220617fc3a98f230eef1c4418984b909e633044a688ed21de23aa3b9c95f12ae256445289548dbb25ec4be91ed12fd1b261f184ba8d7b0a6c4ff46b18522483a354c3e30b21009e6f18ddf0722316a001c0270005002601380088173009c05c4341804e0d02347c0271fc507ce01381f284e7009c1394683804e2f3a32cc0271ec5029e01380a68c97009c6bf462f804e18ba322c0271b8d18c601386a88c53009c3144627804e189a04cc0270131189601386588547009c151461b8c361a122f8c94f123a263c14d88e48b630f8c4d6459b8a8e37022bdc36b03c61ac42d785b109e23f6c20d457383923082295d28114b912e61b2922083eb122c24a8a8a82ab1834030815503da145c49881550cee12e4306806102aa29047ae81f50b36178c2cf886b019e34e20fac4b90c1a018476b8389004a004c6af80691c2607d463744b982aa12e44f8895b03da24c4478828f1c4512e60aa8d7c85cf178c2e582e6833f06740cf8dac82ab183403081551dce195c25c860d00c205541b485490b96359c28b847f0f520e2c6648faf0ac50da68f284a309a1055630680610a5615cc1b4857b222e05540f183291b5a3c740cf854d060e086c7fb902c82ab289c0aa8a390e1228122bdc93312762484384893c8ae715ec2b988130fa515ee17b8ee68ae7183429580610a2e0e2c25c8faf0a9212bc8bb911d0b96359c2b1816f199222649598425067a0974823813c8ac73f94645452b8c1a018425c85490bc603bc3d492b10ae61214678913510d63ebc0448c8b01b112e6306806109720236046910b0946158a046c08d1e2e14ac1f445638b2e4492295c0cb01aa035c04d85491ab2165c69f92b119723c7417f8cd7090902362a485e30b96))) (q (q (ReplayFast.packedGroup 6 0x41ac5958a57008e125479940978bee0dd40008f4514c23c8c5958097008e1d4c374874f036505565958046812f3cec04b40bb82a2011a05cc74f008d0186005867a808f077c05c804707b23da474c8ad2808f077c56a806115b6077c4878047047629cc0aa81ff06ce02ec2f3851715ae27c426b81f91f0e0b7438741558476077c53980470172418c4f8851707e21eec56b40bb8016077c561804702aa1ed405c8e7b222a2b4a030c1df15aa098c13b835713e2077c0308ad7008e05543da8ef115b2137c2c3890f03c62a8491e92c9252202ea13bc1df1586011c2c381550f6a02e48d581ff1cf62b4c6c885371ed1098e0ef8ad500c22b5c02381550f6a098c0ff83671de22b6426f8587121e27c40f1923d051602ec93d8e710cc501862c3804702aa1ed40ef80b90f0a0184768827715850a367d583e684ef0d5c92d81fe80c3011c03083671da1098e79380b883bf0c340ef8a36848b151c11684ce83bf0c340ef89db0477466402341df861a077c45b420f8aa203020efc1df061a28f4152804702aa1ed418d830d248a083c2a685511cae0a32107d2432019077e152804702aa1ed40ef826d14ca489c2a480b903be0c3480c822d142e28142cd836b0a9a3d820efc28d0a2e011a071c4971755011e05c852101c61ed466d8b59008d038e07190b5146e038e0058cdb01c6000429080b9024a1204852412986663952071c33f01c6336c2ff87530e22148405c8b5908b24a8c41b40e3825226e400580b90252336c29085450db2038c18b89b68253002c29080b90252120c0ef90a516c9077e00580b902523c9c290854919b617fc0ef86d9041e1d6c3858cdb16c22d2c5a78e5483bf002c09485210172120c8528ad88253002c66d85ff0a4202e433d812915aa2b640618ad3217614b2094ccdb0bfe1d4c0ef820f163a04a4060420f8a4202e43d4854919b617fc3a88ec30b9e08b424b91b104b60c640ee8ecc83bf0c3451b41298bf22cd208fc00b0db1036e2a685530a5502ee11d83ce817302e418a87be81733c1c44240a7858607742ff87530e223d9c897913b18a2379c5d3877a812b0dd427383251bd21cbc2f78bb50586025405384af1a3e03bc2999190814f002c23d8d6716f50256185873481070b4c273400ba53a029c00580830c0a169410780d10106002c30386051fca3b8412e803f17d604ec04a8bcd174a2f0c0c09296814f020c00585cb17c2147c7f2929509ea14245d28bcd016a2f5204ac095010502161318084812b04e45d8408fa32a40dc339408397361734343800b17c20e5460080bb072a020c0478053090e4a742da81e9012a2f0c2cb84310882301c5db8267030a047c25b928b09322ef45ff83d10d8e029c05c8bbb01b605640ab411f8b96173408f889e811f1734047411f99c624a2041c5cd1736020c047c36f17f5020e0478beb1736181c04184cd0b6a16e44dd80958b9a0dbc5fa8fa51ab62f52041c083011e30145f58b9b253a181c2da85cd0b72462c2cb80950c3a0d342378bf5023e3e945a48bd506ce084c493411f811e4a740418b9b0b2e2fac60280950b964b7204ac5870b6a16e47768389088e13d405d80530b96301c1398bed05ca0be2047c00b17c1020e5cd8c0100164a7430285a5010616d42dc839517ea143c2214083a53a002c30285a5255e2f645cd405f81aa344201acb411685002e00585cb0b321482005c5cb0a3e020c2db85b5001614545cd8035019e34ca005c5cb0a42002c02f82770a1a023c06782aa811f020c2e68b99172a0e3c943408380be00d408f8fd90106172c2e685210a3e002c32d81ed011e0dbc094809511c61dcc85b4129810600d42e585cd132226844cc899d0676264a08fc5cd00be047c1b787a0823f017c2e683931791020e11a81ed0106047c7f28ba4823f08d4041805f0252172c29085990a3e16dc2da8b87171e047c11a85cb11c617341ba894d1e761d4c5cc80351fb24a245cb8b9317be1ddc1d981df141104a62e6808f17460e541b78ba0811f172c29085990a3e16dc2da808f023f145413b8f9a811f032401a808f00263bb2041c2451799017e2e5805e806b00d4041800b2539020e04185cb05f217340f68bc511c642dc48183750d36253418d8be2806b00d4041d1d91f7100d62dd803504f209dc32f403585a610c494e800b055e3e6c0f68f1b0556290417180af02524a942bc8b87171e2e345c58b99006a21c4288818507ba047c0414579a53a002c78d8129178607b415785cd0af21ccc5e545798b723c6c15792a5148216d42e685110e023ecc0858c0108920e547bc8bf480d701ac60e44ed891613b22acc29b0b1d148e394851b87ea1e92276c3f5100908767be821c899f46c424b8319175630ec665449781120c848d8440f8b62039215dc55105750f5e08683d685771ca43b482ba86eb011c20780470bee0dd2230c1a910c10dd61ba8a60881f00042ff87530e4e1dec6bd912e86eb4a848ab432d858e35c2023c04724b10b7e00085f720de146a0c8c0750112022c207814d029615e2023c19100020cac02382df1e450cae5959116832349644ae819085eb3ebc19641918bfe1d6c38587590c6e1d4c37c804705da0bd48c883252326440c10d814503222d9c961837507c206ce552830d141106462ff87530e4e011c0d980c3061a030426c81908367) (ReplayFast.packedGroup 6 0x9e04d802b224a130c1bc802b0eca449478e81a5002e3b9c6078f0d1ce207cc1a5809b1dd240547cc80270bc618341d88d97149200c4025813c80631b1460f8c4d04e2303c11a84b703de07040e781cb13ba14742c3806102ae03ac10982a10d4e190c3458067175e017401840eb8d8a09c461f8c3301d6062c312868f0e62159c11c418b87a20f5464f40eb98c231941308c62805700ac24f8017181e39c4140834b0bc603ac025818b0b8e3bac5fe840881d7005c015849f0946303c7868281004e04f2015c281099a026c2f18621202a005c446802908fe39c48a3900b0c1232e481e8c7301d612041a582ff1f7a009c11a8047096e307c65e81ad005635420d6c8af1b6900ae0158e0518ba06b4684402b8056314c2288c98805740c41098e030056341a140c09b002e131c2648c312281026e00b8c310136005c73881f3224a13442f191d50c4107ce24f8eec8137009c0b78017009e39c404d8017069607bc0e68c0f1ce206e4204409b90ae134a013c0171dce0d2c2f1813b00823f5426984d108fe127c29b81ee802f005c01380c901ae034c067809f013609ec3e688d523ae127c12d81f30716410c25f41f389a611fc0b78f01076e3c3409e4027802e09ec773868d05660da428b86571f5e393c1c5800d1dc205ba00bc5e31a32005c12a8c172132009c1d481b78696128c3764027802e305c79a8017182e34648a0909904aa178c14083d901aa46640e8833b09ea06dc78e89dd05fe0bec2738fff054a138c1b7879f17be23bc6da8c4d183e3c0c0138d2f1c6239b41ea81f2836f41bc12a81d1090e028410d8c17069615341f78501036e0d5c1b783d70f3e011c3bd90d107fa24da0dbc25503a2121c10d8c170696011c3cf84e1036e2f7c29c83fd01820c3448b4539a3f6069a270c4870436163418285c7084e2f7c477834b008e0ff487180c087fb434452c892486770a041f2851c8503005c61a40eb8a720ff200bc2810c12095c68c852706d2150468c82810a4e0da4304847f04ae12043cc84e10696031c04384d1093e03ac19d80171a320a04304848108fe095c3cc84e10a4e031c04380eb02790cee2ad813c81d7134424f8ee70f32178c34b80eb0675156e268849f1dce178c078833b867615e22a0c0ad0b6648ea293c4810f32178c26480cb177e130c31091251fa604f2270c51706de4a3c25fc5e302de0cac28385030a1a127c78e89dd05f60a92140cd192282128c1de80a1050201841f58f68850334641a585e32282128c14083bda08e4a1405641f3830607ca195c1eb22490bae64084d28457100c27082ea83e31d941c58eed0a1a410c4ee8c68834f27bc0f88acb0a82069c56392f10a922a7c18a88a1092e047c47c8047158a030c1d090d715a2122c8af8517044507c60d392f10a922a7c4f783151142125c08f832b11f2011c5628ad115be030a0d3d08b04562b2c2a089ef034e29c40f88ad11666156c48641f1958e2a7c1de8acc834f27bc563822b159613645668a9f121a078c0f88f650e721c3c38c871b0d6a420c07d81a715a21544797852721b2011a0d3c22b15962b1c5668f650e2e1b940f887390e0a2a7c2a0855b158a0f845d4854d224a121c25f81a71ae6011c1b2922e8ab72b1c5668f650e2e1b9454f834b008e0e84624422ba5e215042a38867158a08b4595822b13de2b1c56692f1153e243422e81f105161ce436645198a2e146411145418a821d4c56389ef03e224322a0c5ff159d07c638881f11eb6088a0f8c1f1158a078c37c871118a20c4c565897f045a137c83785470a822b443c5839d0b5a0c5466c8155114107c60f88acf03c61c446288313159625fc433855a83e3078c3888c5106262b2c4bf8ba7045a41bc2a391cf159a2b4487b854d1d8a414c18c828b2571002e00581f0843f002c10f431f80160c7a082c00b0209163e00590728b1b002c4e842ef80160bba219c00b086515fe005874a8af3002c6944537801648c2299c00b0db5062e005818a86f3002c1bc452d80161b9a295c00b1fd9144600586528a17002c90e44e78016142a267c00b1a4912be00585a0892f002c6b4446d8016221a22cc00b17c90f3e00590a4879b002c2ca424f8016093a174c00b05d10ece005846c85d7002c1754393801649721b0c00b24ed0cfe005918e8677002c809433980163472076c00b01d90cce0058d668617002c3c741d78016075a171c00b202d0b7e005833884a7002c12942bf80163faa157c00b1ddd073e00581ce8557002c76d42a58016172213bc00b1da5098e008801309d1077e07d90828367002c3054097812e020c0d9800b024a43f400086e709b6175491182bf23b906ce04190fd0366396404180c3024a06cc1a581df21fa0afc7aa8f93153d077e2e785d5150106ce0418047012e0dd406192410dde1d6c79d8e9b1501025e041800b024a43f400086e722c1020e04b81b314ee020c0ef8f27158d077e0d98a770baa077c57085fd0ea21bc43a986f90106025c000810d04c60f34023426389120fec75f8f3d0d7e0e74576865b15e1077e7918097036629dc68d808283670d8404180971e4e0c3c0ef80830366025c08680831f560b7c1e689bf1362271486a8046847715b430e41df8016020c00086e71e4506ce791912f06c2025c7938a8f000206cc18d9250836717ec3a88ec3061a)) (q (ReplayFast.packedGroup 6 0xac60008a228547000458042a1800229fa14ec00115110a460008944851300045b8428180022c22139c001166109860008b5c84b300045b9425380022d1a122c00114d5090e00088908473000447e42378002246a113c001125d083e0008b44840f17bc1928de9176a33141608305066611a41e0853302ad066e37a80ac82e70004535820f0fad053e0a78046825310040234001800217dc28f40b9817e19fa041cfe51fae05ca00cc01913960a6c4c34019851e0a4c57c40018032000404140a78a8e137c113910f0aee0a22000c2c124b2066c05380010a8a02e40f6811f058502e62f984df054a196c233823b073a0fc42ff87530df2006409491fd017104a62f984df054a196c233823b0a8a0fc42ff86dd025102e605c80468337000426f85f3028f0a9432883530ca208b41d941298eb61c2c3a88ec30ea61be400c80471692114c1ce865b0d8215346a78b6f1652351c5bb40b99692114a053c00109be0ce42f982a5000217dc29083530cb5025663d8d608003025492c800109020ccc00c8f228003000405380b90bfe0b043a88ec3028e04a4023884d08fa054418c907f24dd051e00c925282531d5400c848b0c7a459c21c81291e4e2c5c1d08b5682532cf41d08b0c8173029c00c8b6f1e761d4c37480390a922c7c0d988f908fa02e450c412585520a72053c01906ea025492c88f91e45025689780198bfe1d4c3888095195e04a4053814700320d7406080a70b8e051c00c835d047217fc200804707fe0494186821b034e464431e8b02825317fc3a98711185e0252092c0950bfe051c0538401008e00641ae87530e4e1d441ff83f1024a13640944125988e030418682cb034e174c31640a98a8e095c7b6825a814f02a41618147021a0494053814701520b0c2ff87530e2210b41ab8d1502532da40604125803202a41619267028d02a62ff87530e2202540ee8cae814f17fc3a9871109e60d5c0a38c51149a1ab46b6877a812b025405380010bfe0b043a987550e4e049426c82370152424a092c207014f051c2fb801904de029c2f68a9e814f00642a38147203a00642a38147024a4a8416091b120f60c646069019028a011c8bc9057117d02560a38019014e025409490fd058617fc14881dd0ea61c446288aab258e2abc54f8aa91546474c8d84129814e2aac0a388f90031029e0538095828e496400c88f90129029e70581470032090c0a385f7003209bc79d875b0e16029c58c8b210252066a053c14716b2029a0cdcb1903362c82121d2c724b1051e0a38239a1fa000400c852d024908de2e782ba840f29945544147a4b217fc3a98711028e077411b92190bfe1d4c3888c510ea23b0c00c8b7d040e1ea41228a4d061a2aa211bc5ff0ea61c440a381dd18a200643a88ec30186430c6da8207061a20e412280c0828f17fc3a986e9028e011c92080c3046e286411c830d140108e62ff875b0e161d6436987530dbe1c441d38206846f006403082c2828f00640a382c2840f0dd4103830d018642ec557420786ea406a052cc310149063623780468033455c00c820722ae12042fb818c840f081c8ee831721761292103d1570bee144a100ca4f061a2bb20f9c3b516f907c60cb864d0e7d07a64368892836f217c2a480ef0f5206cc7d78563011a33220d7ca97152a46b454341ad84b20bfc0bc419f8cd63aca0c8c3fb14a208843b381450df23aac965418d879e14820c5cd73008d05360a6822d0a5e194429f8ab509be112a0a3c549092d04d62a2811f05e103ae0c88baa8137108c1bb407f87a20b542b7405d83c60d94279805d0e2e1b541ec839a80eb0c340d3405d81360194029806303c60d94279871700ba1b941ec8e311b1a1e7c7118e271fd23ed47ac8e3b1cd238b41ea807509ea03ac290858704e638e40f48df5236e061c33f807f054503ae27a836f00a6145c92383e705322e0c25b8e351af2063482482010cf21b2c3a38e391dca37d48db81ae8137078c1b284f30e2e1b541ec839680eb147c17b820880bb078c1b284f30e2e1b5407581e306ca13cc38b86d507b201740f1836507b201d404d85210b3a168c76c825c81d70f6404bc37b072d01d60f1836503da38c40f181ed06ca01d404d836f24d63c9c04b88788137026c28b83e681373dfc1b78e3080eb078c1b284f30e2e1b541ec81ed00bb0e6c28f851d07b23614718836f1fd23dfc78b82068063005c23f87e11c82119409a87a2805725a447f89e913fe1a5452f40279d0639fc2288dd8803f009c46e4017803e0dbc00b8d5c804f0c3c489401fa33200ac0138017003e00c48038dad1e3a121c2a682b10b2e2fbc957879f149224e428e88210aea017403c80750f0d017600b834b008e0174470925f11a500c601880171b22455a018c01f1dce4054013802b0062466400b834b0bc6128c24f84c3064e0ef433b879f040a0d84864903322ad01760158a49004e178c02e80cb0a4e450484c81b700eb01d472f82371c6101d603a83911cbe08dc719407598de08dc642405d949201746378243183501764e68391213a38ca018c01d1eb21e7200fc02b06d20cac7b4816f093e07cc957801f00463c740f88f0d064e480a015cee702763b9c0158ed502723f94007803102f2005c8ab40318696067c93281468057005c8eb831e804f07b400bc0170136009c03a852704a5) (ReplayFast.packedGroup 6 0x384a043cd2b173d01ce2a485a31faa1e0a02dc08700b603d44e7820d0f524ac42a485e3134a01cc7d5808d01c644940ab859919e2131c09240e380b601cc0438fab041a03d44e7808d0bc61ea44d280e319e2041a071c05b01ea08342f180730f523eac1b789a501c6022c04480f8820f016c03980871f56083407a89cf011a05b42f180e3020e04d4009810b04c60e240bc814b036e104488e82fd054904d602d8087041a03d43d480731f560dbc2f189a501c60e8c15480f9a59a3b8407bc38b02dd03d610685e3134a016c071828500e607b401c85450ada309409a823b145e0f3c0ed922d1b020a9487284e505fe03d43e38f9b1e36041c8c3817881eb08342f189a500b601cc523877d207603e40858178810f021c106854900b648b4039849a810f0f2402d405f93d6282c4ea869512a9016e8ab805b00e605b202dc05b0bde178c530405b840e26943d483330a9201cc07a848500b6017c30f91bb0c42165c2cc84a908be02b418284c701b20b24043812b022604f202fc33300e603d424289a50f5215240718329015a3ebc26380f706de06b43d483291f5e269405683330a92038c2cb80cb0c3a30e412e845b05f639c4295405b81ea038c3d485490aca31fc0bb802705f6017c02d82e7199105de2a4833300e603d424287a90aca2694071861f237618846088177098e09747389147071a41d207ac0730a92081c60680ef041a1df4071838b134a082c19981990b320aa430f8329037e03d410f816f0f323b8401f8dbd013a079413e82371bce1c245be4237913621a40fc88c0843f22642129025025604f20ccc0730a923034077820d0efa038c1c583330ac616940cc809f223a41d47f4821f05f6117210fc41f055e13a4900419980e6152460680ef0efa1694199856301c60e2c4d287a902ae02b40cc81a320ea109409e420d81c6147a0f2c8b91106219428c889682af1874310832920c903de1c5838921420d4410f40f582ae03dc07a8f15054906b683a85a481c7038c28b80271989038e28b83b080e7005c039832501c60c4c19540e3802e1402039c01701c60d2c0238017035e0e840d6807308120bb40f2861d090e114c37d870d097e3f0c628820d0561079600b834b008e06bc1d084bf0a9a15c409681e5093d08360f1822680e7005c0d784bf0eca01cc2a68b9c83cb1ca43868f36835b005c80e85490761038e071856d08320d2c4ae82ed0c3e439419382fb046215ac106850b093e07b424b82f91c21038e1a5911680e706bc0ee834b0eca32b4023854d00e60fbc86c832503ca0caa039c7650a9a32b40d7854907de434410d8e3c80df1d8c90f8774804f009c28084c2804f1404013816d004e0e9c59581ad004e1a2424f8073097e135c2a48257054e096c1af8501063209fc071808b17ee34b434d8efb089a08da013c549035a01cc12b825b00fa0a9c154835f0a0206bc25f82a3058e0b6c02383af074e022c01383231ff605142328513074201ba013c0471a5a1a6c17c82fd24e21134891834507de009a16dc3211a5a1a6c17e81a507a50b1e1518549035a01cc12b82a705520d7c28082c7064234b434285c705fa006c23b42c7874e140415181ad063206bc25f84d9046e0c240398a67066508de15b82c1046e1382151c549035a01cc12b835f06523eba039c1ad00e60ca419387a905ea0e9a0b6c4bd08d501ce0d68501063205b42708689093e12fc26b81dd0bae0a8c186831700e60dac27883a70e1e2cac76183bd0c290a8e26b843901ca13c41d3870f16563b0c787804682db0e9c0d68549258a07740d784bf008e05b40a284650a26092e1fa859282db0e9c0d6816d0612092c04592ba84ff0b2492b424b858e07ba11bc04707fa0f442528804835b06b4124822d035e0bfc0b684bf074e05f40bc848308fa03ec0238237064a2ecc1584237861a08dc18b857b018506b61d381ad008e0bfc0b6847d04fe05f20d6c22d0a0206b4114816d0a92113c1d38fab076612fc0d7821b0496097403e82db054506b60d682ff02da0f541d3827f845a0bfc13f8501139e11f4044838324dd0f5665f83a6835b06b41d342db89b20e8469b8c46835b011c11681af097e136413f821b0a0205b42a483d5065223e421b83ef011218ac0d681dd01f60b6c38787170e361bbc6238b6306750f567d583d48497092c0f7804b035910de19484368a031524280416d832e149c0b6452f85da1872293c2a705521ea40564501823e0e9a0b6c3a70a9205b4280451385460c5a280d2b519e1138612284c9861a0a021d1c549074505b613f89f924722ad40b6900e886f4ad421b44c7818a322a261cfab074d0a8e1868324835f29941514001800206ba01ac001006912fe0008a4a81b7000406d44a580021782251c001147d127e0008a5c892f0004471446f8002252a234c0012555119e0008b0488cb00048ac443980024a7a216c001167510260008b3687fb000453143ef8002227a1ebc0010d010f5600090c687a300043db43c1800225ca1dec00115b90ece0008c26876300048c443a98002460a1d3c0011f4d0dde00087ee86eb00045ad436980022a321b0c00116a50d760008a3086a70004574433b80022c4a19cc001150d0cae00089a0864b0004508431f80022c6a18bc00115590bc60008b2c8597000459142c3800227f215dc00113cd)))) (q (q (q (ReplayFast.packedGroup 6 0xa600d8243097e06bc014802700e623e402883a1043d014603983070436353426c823b209e0a8429180c28053119c000c243003612fc02881af0aa2000416583a1233a04b41b087291e4e1c34375842d14321d8c5b182cf00e500060d78551097e136424591ad00520c7c793833b07ea000410d82bd19de13f419c40018916161c183830906320adc16088050bb60002014d1ad0b0e0fec2ec80290ece1c9c3a282411a4d0146121801b0a8e08b4965907b060e036c2e282c120c201cc71482870f2e08341a6866d0322014403a401b81ea0a441218145045603d400d8073051212fc165806b1e4e06fc1b084571e8e08840d79163093d01ae165842d143249cc279824b0ece1c3c0d786f7240a01aa07ac22b028a090c25f814700e6095c0d784d9035e122c00085db057203d48d6855123de08843b3831f0df23c9c1a1833a81eb0bc41d0901101ea0fd41ba8f27041d095e03981470486122c0a28257211a467c1ce854d20e21bfc186876d0c22176c1504257845601cc0a3824302960c3418b82590d361d020a3c14704ae1be438282430456122c6a3846684b3119c1bc91ad035d095e0a3822b028a090c8388257073a06bc2a3814c828f090c245822b028a051c793831f00523e2c79441478456051412184bf0582122c19d83430dfa1bfc392876d08de17cc12c81af09be051a12cc2f103ee2f6c8658616845705141158027048612fc11d835304b206bc26c82570df61bf43928c4704360c0c03988f90582119428d82a084b3122c0138ba7211a467c8d8849f073a15341b88ffd20e1095e1d09071232e478c1b08f27143106d6139825308d206d2122c22d04fe151c2c586cd0a9a0a2c55a90fa84870a0411dc30d00e5021e233830d0aa20a0201ec49f07ae087c26e830d050200f404381a704de030a11cc309060e069415a423787ea1192115c073043f0c3418b4199817604940cc420d861a0d4a103c35b0c4e19220ffd22f185246920fbc2f10aa209ca0f2c0e70279076608b818c803712fc0f1801b092d070e0948117085106fe1d48259091209820dbc48f22b906d61fa9118835b113c25a41ab889e12c2023c471008d0666239804682ef11d4023417388ee011a0b6c463008d055e24e804682a312640234135881a011a092c47d008d045e23d8046820f11e402340f9880e011a07ac5d90369038e16f857e80f301e42a04091861a024204dcccd1b250216042876e811b0d2404d400980aa0022042c28305dd01ce03981af0036016c3eb8325097e023407283e1010a011c1d080e31b0e46a41ae40e3864a06bc02387d707c210e488d4085803602148ef83a6810b03d41ae808d01ca12fc192801b00b61f5c04282b10872479a042c01b01c603e42a68073074e10042f5875f22060eb465d81ab0456074404240f98036016c3eb832500e606bc39d84be81eb006c07185eb064a01cc0d78377073a0e8402382c30622090c246875f08fa29542e381b3049a08a4236810b094d038e00d805b0fae0c9404680e507c201cc0d784bf09b2127c2a787431fce3dcc21c8047073a310c1d3408d897e0c9403981af0036016c3eb834b008e0e84046849f0a9e0d9466f408d864a01cc0d7801b097e136402d87d7011a1534915408d803601cc0d7805b0fae12fc192834b008e0e843b28d21090e128c37e86e31891006e04687d700e6006a046c3250b0e12fc03981730119021e26e85d70e7a0e841fa872924663dec88f406b8ca2423426f83191baa127a00dc3a70586016c1228549004e047c07284c30562006c844804700d60c1c1818145058225e415d406b804e006c844804700b60b0c2a4811f09860ac407281af097e1364122821b00d60aec2ed831b09da3ddc1b6406b804e006c844804700b6152408f84c3056203940d784bf09b209146a6814500d60c9200dc0270a92047c68981af097e136402d8245073a0eb400d8355069a121c3b8915f060a0c1c6a6849f0b8208bc15d914b0bb633f2039c377045a01cc3eb8027074e42348cf83070a6a052c7d78087011230e2039c3a70b0e151c071871100e603d41ce814d2595038e16185870d22038c122906f254203ac24f82bb03ba0f0410b823881c71ce42a3822d01b63ce411c407380e6011c38886f901ea09148cb80e306b903d625f906f01d6470c24f40e39e4e0ac48268edd028a03942408ce8811b0f7c1228cb70e6e3b0c1b28ef1035e02341618319201a46c415d408d87be48ac2d38c90810b0c1c0a883a680e72cac1d3402985e209cc2478a5110b611bc2a691cf035d007e02d8f4d23323b54008800d002600fc00f8a9b23562f9c88585c719ca42a200fcf4d233201cc28b826b0b463f5476a8011041200a47f2801f010a023471081330276038c71185851bf639bc7218cff1b2a070c48180b306fe0df40fb8185022e1962071c0e301ea0a3c4e6836715d903d64e18de106ce38c2071c1ff051e269a046c38123020e0471f89771c3d02162c3808d070238cc74e8e4d1cde342c0ec8084811b251c46f80f51259007e8cc80730a2e09ac046921117be007c07188d1062623a2071c7fd0e1e3b0c02d830f11ae233c47287af0f7204cc6f2408da33201cc28b85970b4609ac7ea8ed50022038c104859d1c4204cc04682ab088903d61b389cc81c703441f4408d84461a8c7198e3b09f2) (ReplayFast.packedGroup 6 0x3e000842b0016180c09c816f001e139c285400f8002002c21584270c0604e40b792af1fb2003462b8609164e045c85885c50a76466409b82fb06023c7400785170052040c0b78fd9062a00a6072803d225d003e256800f062a103c0728029007a2daa007d10500ea043a006ce1908fe004c005800d085600fc7768044801b386423f8049009e305c07a80011c321824027804904b6305c13a828b0086109408b848308fe003c009800b001a145c7dc8edf053e3bb40c7809d024e3e34035840f01ca223c24588a2824f00046d68d2105f6093a087c19f1c7211446df406b9b9e122c026c7dd1d6d0036000804f1c32012460b800b00860034007847f0906045c212828b009a180c304825b04ea0d5c20a82e90a3a016c2cc919900d604f40f8810f062a048625680e5024212242458a32824343ac1ee8eb6821f12b408180e510f6222c43e88931106123c7234103861a069c4318895114e188c454406b80b612b4098866d219e0274035404d8002002c2f48601027d0116026804b008a05bc60b80f58b460f9a077c41f221605ba011c001002e134c9238022804f01dc01340db815613da058c12903b102ae05584b2813712ec2d48d76800300041d34087834a06aa03dc0bb008d00d687884268017002c79383a68017002c8408117210e31b42f380350a3a1cac02d81271dae06ac7ef406b80f201ac028914880f3016c03ac1e900e601d444d88bb0756229a03ac1e30ca901ce072887d075621ea028c05100d7039443f887d10f6224c1ee831b1c5501468b98691061a218c44a8217115100d60059087113242047a492b3022e0ffc11e8c6d0a2e0f9c01a8f2d024e04cc098829f00a203bc66782ad013a036403c8cf721e621ba028c00b07fe00d479681271fe631b484081ab022d00d60058c6d0a2e421c84092b3022e0d5c30483ff047a143c1a291e109ce42b43608049006a455c12d825d04360c04609828b013a014403581e91e221d245be877b20420392035cf111f022df2028c8b5118e231445d88c307ba07fa01ac00b210e0ffc1a290ad0092010c358850f18da179c7a492b301de27cc30f82ad16fe0bec09e800719ee1bcc4a8400b9efe483c11a800b021e0ffc83185e70d6210c401a85490cc2145c7a487a90ae6045c212858f025e04dc09c839322da111c2248b2705c60d3417d81ab013e442c5dc81f31b9244bc028806b072a02f41ed8e031b3e3a443258e4a80d7343c6c28f9680a30f7439083651a0a38047478e9f1c9202c41cf864a807b43ac06083dd06ca0a5201ac3ff0a3a00f401a8f2c807b483c28e80a50212043c1ff85e7070a00d4223803d0c8e0c2c8d0403da41e147405283850212043c2fa400b821e0ffc83185e700b63b9c077800b025e04dc09c82ad0a3a111c224850d09561e7c02d80ef055a005c1f3927901b201e467b89ae806b04bc3d740299c1e38242288db8804f01ec0bb4023835a133200dc12902ee46bc85840018762000402d85208003000400d852d035d006e00d800101760184011826f004e083c1fa8050804f008c13784bf09b2006c05d8145036a154428983a124661192011c07300ea008c18c801b0176051418691790501008e011826f003602ec01383fb0476069a013c001004609bc00d80bb028a120403084bf004e0c0c8ed85c7056e0b042528035035e0f14014403589b21c7c01e4027800209bc00d80bb028a018425f821b045a06bc26c80270e5a1c9437f876b1d920c7c139850505e1008e00d80bb0002018425f802310360c0c0d7821b006a014625f84d9003602ec0a2800100c201cc186808702060c5a01ac1af07ea094c061820f006a2f6c39387391e72089a011c01b017608dc000801b058202ec0a2806100461bec3b4803d035e151c0a6919f073a153482682530186403414e403d8ed21bec764827303ee0c5c8068338804701cc16084bf007a06bc26c830d004500f638686af000201cc15b801b0296120403084bf0052077416880fb2186127c0dc81c5013500a62a38015077e2eaa011c2810f4a0a8200dc0010902018425f801b00460c1c6a68305043608b403982b7035e136401387290e4a1bac3b5803d04de06e4014817a807b129438f83fb04c20dd40d391f506d100a607d8465061a0fd420d8316804700040148051034a006c00a80230b8e0c24854822904ee06b2011c001005201440d28015007a008c0908b7880a3069400a848101162f445e9805103760c84854403d80020184240802919d2069451d84870632006c00a84bf0bea01ac06d90a9065e17042e281ad050601cc930803d035d036e0d784d9058210cc184849f07ae086c0138cef0e5211a438687fc80d700a40d2801b04de06b2028c2c105f61a6c12a4029800206e4000848100c205f404483eb09a1009e2948c4703ed006e00084811256000400a848101160224013801b02ae066a00dc0010902005404580270112006a013c14f008e04d42fa401b800201cc2408ce91366009c26440018002049405d80150366006c1838225049a33c40be401b8036000409280bb04860c64013824d05f605f4893819700523f2c0cc4029835e0e7488f849f0be614441d64027863206bc09280bb0612171c2e085c5058205dc023839d197608e43cb911f0506145424f401b82aa000600d8001005208b4183802708cd)) (q (ReplayFast.packedGroup 6 0x319c07e86828133383c655846111d1022e7448133219e121c220816f06ae026a043ce890c1a0b940b581310cda0a1c141825f034216cc34d81150632021c075808b090e42a415b86350266274c47380e110f5022e00080f9008e05cc3048a0d06121a941d64087896e183424581ab1bda383c6b18e751ca6399475d8183017e056c7e880df00ae071c33a8ef70aba026203dce89000e1834172816b026219b414181a10b661a6c08a8319005e01c425b8133010e03a4184817b0b8e0adc092807b035618d404540e9896e18340a280bb09160db40d5808b9956239a043ce89000e183417281a1026619b4141869b046623b2003c00100e200bc003808b010e3a2417b831913ae115405d40878002067430682ff028a0c6425b8e8913c60bdc19780bb04be0a0c245808706da358c6d58e531cca274c08e830f038e0874332408b800e0c64017807113c6000417e819d096e183474482f702d60cbc34d86bb04be0a1c94d85e7145639cc6d48e0d1ac23ae415280bf030a037416286310aba0302003c319005e01c400389e3000212dc3068e8905ee05ac35d831901160c4443d8deb1b122f5c31a8dab056e26cc184408b90fa057c7f2813c800f056418c802f00e212dc3068e89000e122c0438dab1bda278c6c440078002183417b8015096e04946c7817f02f642a42e38047024203a4003808b23a103a60008685034a3f2c2f380f908920d345bc40e1835203ca017c001026a183474482f702d604dc09c812f063203ec03889e3028e36a46548e0d030a03846f582fd01d20bfc0ce80bb05ae209434b8e630d360a0c71b8d0f047e39cc0178e5081c3046c0708148828f3cc44eb812d08a904d600080fb00e23a2417b8139025e04dc74b812d024e32a46d48f31026a274c16a8e5103a204fc18185c70b8223cc2678e37042a39ca09fc0bb060d04d670684b706360cd40d48e7310f602ec092830702fa08bc1248f9a824f4b0447440f39bee319c1098df880e3000474480e505ee00047b48daf024e2df48ba85db026a21f4079851706c647047888bdd00e2324209ac00122ea176c188809110c203042ac8f110a2e09b46f341279ed245d400083191ed236bc18d80f30a2e27d44fd83671de203048ab80011ed2473c67081ea81e727dc0798127034d03ce7448f6901e612840ca887d1b5e0b844f583631c920edc7808d3d053e05846e2412d81860c6c4eb4035801a04a401a81c2824f0e2c51a4123820e132a090c685008d042637083e7001604842568108824304840058eb70212122459c412187c62cba08bc001001a002c214842f0b8e100c2028fe906e6334c02480a3027a433c19e8304821304247c6410fa24631c2084c12920c503de0f6894d0be20ab4711409d801a002c20a834e801f000407b831113f6003c4ff89f5002e03940068109000203dc18889fb001e27fc4fa801701ca0f8c474816713d60d9467383c30dbe0272084c3e309821c148ab871106f24b6c06040f7801e016c7c64071a2fa0302007c00b001e01c407b80e5021215343ab8a5107ba1db44f5870b036d04268ab80e501de043c06081090eae155c6f3410f81ca123c08490e11aed04261ee8b7c80e3003c28e847f00630ccc8ab400f8002145c00081030bca1834005800d00e2180c01888531616043c7278fe90532410c27182050a2a16040848651001d04269248853021223ea087c00d00162a6c8588137004604a2084c001001a2c2c1ec800b249e17947278fe92566410c27182050f3e145447388e90a9a0c6c648403180021794301800d09a600c43f3813701461f52038c0e5081e03dc3ab8b7d1e2245f403880c08207466400040f78622069a07acc03000103ce00087af0bce041c07c815109dd03c61b3863280f7121c245812500f503be2eb85d9044503ae0788308813b1b3c39c839b042a1b32041c517000101e61b3839b21221b3a03ac05b0a3901ae2cf81b280d3266c4d140519d3e11446ee404587c6248a01fd1bd0a8e03ac1168bab233e198c1838a67079a0efa01ec22315162d445aa865d126900ee540829b153100a600090ab07cd003e0f682ad0f3d0036000800b0c12466401e80290c0616fc006800f06e6109444c8e71218204fa014c0010016045c23f802900b6466428b8051007a120c300803f001e4acc01d8f3f02420c54081403f8002145c8cc848308fe002c2e3841f0842142c022816f01de3cfc01f40458002107c005811708fe016c2568483003e04ec88084890ce23abc1c78eb6805300f4241847f001618241f3893f0052100c20f804480a311fc07284831b9d0116605879901063fe201fc0f3027900f6241915680770004014851700b61824007803b207e4104091403b80024664006800f0052145c3048b270016045c23f805b095a10941ab825d051618042d18373068e0abc17d8301013a01e4028810f117500a6006800f08fe182401e803b005100f600081ef0c02073a014c0010016003c2129199007a40fc3cc809f005204f201ec001001e4664304800b084a3fe412e813d1f7200a644c812a801f109c858842b18ae00340078bbf0c1203d457d400f884e10ac62b800f0052000430185e90bca170400581171dce03dc7ba809f02d6042414f830480530004007842b0c020e4a007c001084e1824006800b001e179407b80690ac5) (ReplayFast.packedGroup 6 0x3bb480580e309ce14bc07c816b021e014202ac021025602fc0998098808b008404f802f002a03440128011003a448c03d8113008a05ac0384037811a023c010809f005e0054068802500220074891807b018a033c05781c1012601ac0b5804501020e3c6d18d0b1aaa015401b83b901ba19cc103880c8103367c6838e9d1cda01540c283c71aa20374019816303260204753843106fa186c32c82671d51024e01a8fba811f00d40178e07071e3eec701408d8042004400a8319013e00bc0688025003a448c03d8071021e455a03dc01709a649948544071804a0074008807a801300540688d61002200bc0b180091d5a3af41bf8059017100260198163030e005406780d1038201c47dd8da921ce0374004866706b219f44de8e6a80e3023c6d4406b9d263a5c1c78e90808b04e407940359fd200540068427085e16fc09c8098802b00bc04f80250042004400a8389011a002c006804500d60cb401a8373053e008c146816e80d701141188011003a00847e7806b004a00541c4802f0a8a3fc404d859702de1f8c06c4045811a002c0128015071200bc04f80210022024c038805b008a3eac1d684b301620a7c890409b804200740088fcf046214f2046c071004a00541c48fbb02de1674065802f008a01ac04f8021002206cc1d18093225a44841188039053e02340b681d6812701c402d810302d5023604f80bf0192037c0a0406b804a00541c480d702de3eec006806b00e3005428e4051804a004400e9123013e028401090a91a5a0a7c1188038808b0f94175816e802b00540228083004a00740089123021e0c0c118854a802b026c04c8015010e05aa00ac02500220dcc0418017002a286a022c045010e012e041893e808b0144017808300e20ab406c8045004a012c776843b09a2402c00e802100221e24049926d0a7600e2038c02500963bb4022843b201614bc0b5927e80a300bc022802500963bb421e800b00420044041813d0052044a025c045005e027c0258fbb011a002c00681e4809705bc06b80cb1972011402585c7003a00840088789010602840f6805101d207446964051814214240ed8580809705bc041801707cd01160128011003a00843c4809b22460a92017c1bd004a012c77680c701a603540668389010614340058fbb09ea00bc050804500a207340e580f51a59014606380d304520952022c1ed0f3e23ec5ef80451a0a39ac72480b51c5d012e06a80cd1fd205ba017c0c701aa03340798075002a05bc7dd800d014604dc2144015804a00740088eed201614bc89180e2801f3a246b08139026e003c00a8f691c820edc0178db4802b3a246b0813901be003c0438ca9002a3a8c1b78423072638dc10a82111ce6133c72840159d12358409c800f010e0d5c0b7804b023a0052025cca9046639cc52282151c6d00566b08e8906ae01440078087009603b408580148097030c0388e8902720d5c0b78ca9009626aa028ce891ac204e40078087082632a41b7816f0216005407680830a1a08cc730805082173a2409c836f02de042c119850d0231042e02d8e89027232a41b7816f0a3a012e02d82ad186e14340258050801f003c085407380e64b8c474400f9ac20434039800e82170dbc5ef8ea2820f016c8f4400f821a003c43040ed81da14742a4867681db3a246b081390d66021c170810a805f05bc26984d10902041c3238bf123c20e1c1c48eed0a06143407180ed11e61a5c0178051076a30641b38c6718b2057445a40159ac2005408ece8901be04e40b7800b001a109c2e38458802b3a246b08139025e021c0b7801501064b841c4838b1ce22fc421881591b5201440d98d8902e23162085cca900a3335471b40159ac23a2409c80df06de05bc28e850301da14342838015104a00bc00f805100e22c547a2405186ce0d8c6dd401f803e030a017cc9b1aca392200fc36706c62a9200acd6101da042c00a81b302e204948f0853b067e17d41c284ad003e0144017807106ce0d8c1324051962a494a025c04b1ce2303c12888250bea05c40d9401f80a23a92000c01f0001005e00b8000823709ec00040a38146000208cc285000104560a9800081fb435c00040f39dce0002075d0b9000103a686d800081c31ebc00040df8c020002064c5e9000102fe2f380008137179400040998c06000204bcb8913bd02562fc808b861a2422043c2f7000101ce18692ac80e305a4003c0011d120bdc0398007025a021c03887050e0e1ba436880950636022c4ef409593ea022e00085e706ce105c1f88097089101c600080870bce01c403984bb090e122c07c8446810f01c4003812d010e069c24783f309761c14374841706ce27d2043c071000e04b418d89d9091e0fcc25d87050dd2105c1b389de80f744a46894007800e3a5a039ce89026201cc003802f00e23a5c09684b700f6062c3068e8902663adc8ff84ad08820d5c0b7407b8916062a039c007005e01c47448daf026601cc03d8e89026238340b28d6080f721f443d85db063635da039c4910926121c25b8e89026201cc6ff807b0136021c0648094810f183c7ce8eb880f7183c000848f0916121c94d8eb90bce03e408c8442800f00bc038860d1d120c6400382e5034219b434d8283026201ec6d780870266022c04c84930922026c11988608137026c0d4823311d1026e6fc8d311bee))) (q (q (ReplayFast.packedGroup 6 0x35e467680b30c89013669a8df31aea33ac06e80b3030a18ba025c03505c60e22023d1311521010e0818a7c805b010c016855313f6155c060854d008b27d43e182d309ea18344748195008a01044a9404585a613d411a8219196607840f683810722069c0058e131c623eec1044043861e00b42ab85530a9a0c6c169860d0182024402180450a8e02443f5919f045a418413f85c51f9e44f413c8ab4808b1ea402040439e3215141e7811f20323c8c8a1812501ca255c1b589c6806700cc22e402d861a13d428e8043005a1eec18982d30aae18342a6891711a21e54020402d8626010c16985570aa618342a683f1005a030c005800d034e109c1ab87fd008a07740258333216d00b601a83130086135c2ab854d07e6069c01684f905ba1c3c02687fc805b0fcc0d3803509ae0ae42eb802d05ba13fc38787230c760b6418c8046805b0fdc1fc805703f207ec1b387fd0e2e1b5437783970732107405e802d00ce18a4320404d801649f2025caff007a262a024c36709ae1772023cd4b1552467c4bd40458e1e1c648b886b503be070a021c3130aae154c2a6830d05a61834578881915de2614020c54520c208b401e85c30b8a16f41238104807b198c8cf9061045a1a6c2e292be800304cc000403b8272000201cc13b000100d606f8000805f000409b80351fd2393c017800d085200e474a4035800200bc0068137085d00be000803d027600ec1b7816f0a1a020c0178c9d1c96010401a82131cd90106000808302760dbc017803d1d5200ec0b7850d1c9609c47518c9d017a014c1e584f505160ab476f8c370c9a131411a80a71d22071c65d8ea1074a149435082030d321b0c18e8568807b000409d803b06de05bc2868083005e00f40208395191e31f465882ad1dbe30dc3268275046a029c6428cbb038e329c179869f074901060008083007a2f7c09d803b06de05bc286802f001e39cc6548e511d720ab476f8c370c9a0194053843f1d2e32ec0988eb300fe36a201ecbdf003e0a6c5f98b2506c62cfa01dc0d501060faa01cc049014500d61b788fb17be1622017c5071f8e05ba013c05b02361d72012cd5d00490026006800b09a6008c1f58129004e002494640259196455c00691ab021a47e40008077001612dc8318129004a12b420185c3021a46ac00680870072052c01780712252334c02491b502120f9c051848b013a0132017c32f05fe0a1c7148542804b000483185c70b7e04348d5800d0016021c01280e70072385c80091b90159009604f81b10346409409e4021804225944664021851e00ba00ec3e307ba2aaa00cc1250665005601084c080270c342074003862a0c3444a400181c2000c00980150b56012c070838b004a399c00e8381003200041f287ab1aae0afa00cc01911be2454017c29711f5007600980e11272038400980150b5602642df804b0716045400081ed0f56322400e8676804b012c070802e802b012c009867701c2000c7448013002a00ec7138115004a03840778903216e1a8c18d80350c2a0c3c186876712be258402f87111e6d00ee7ba8c411e9e41140208009191900d62438495024500ce7dc869a8027012c019851d01c2004c01b80e101e600d400140379eea010400481ee806b00042a485a51fca346460b82550286134a019c04b01c20054744838b0f5624fc2d185490b2e000c1348d57066500560708014804b012c079803501e647a401980250506045410481d31f59009601280f323d200ce72281f9022a27a41868a80804b0454105401d834e03cc6358761010a26240ea8e7d12e20c6c4da4003809603cc00e8587013203240098e67004a165c9578bef1d123a141e3801500b20e3c740902500864724004816b03de37f473e8e210005004e2d18e89002a033c8138ee11d02004c1c7899e804b007401980151d120e2c3d5859d0132032401280f31e4a3c5c1b7910b1f620034073832f1c4a2412019ce8d01e63f940008e890b4a15243598d011c4e21c41ee854500d1009680181c921b9007607980251d164854055801d05663a3401b877911f600cc72e803b160e0114743803d0a4a2e0201dc0f3004a3a2c90a80ab0566007474680370ef223ec01d8045008e0c3494140338ec200ca023c03d0ec2400c71080411b4d0116079921501b6352201ec5430b7a026201dc0f3004a3a2c90a80ab0566007474680370ef212b457c855715fe3c64788822d017608e201bc0f307d90096012822301e600dc072830d15c500de247803594be0c3457e4033a0063dd47104025804a00be1c58e84804b00940178e4501e6112c7338099019200cc8f481f9007500ce04c80c9004a03cc2be844b1cce00cc01a803d006e06ca01ec1a703ea122c18d803c806f069c2be8125012100d606485bf090e10d424784951b3203948678047024a373a019c48701e618242a38531013203dc49c85bf092a0632017c11517dd00961c58fb1013217040648d9c80430d9c848833719e500760558582802b005488684151d09005674083951925004608d82b28013040c00a80d1005e0084706801d002a034401a80450042358401280330022027c0178055038200240b18e971d7a36a405b8e6303960bfc71b8deb0cde18fa012c01501a200840628d0e8043027c00a8055006e007604f802f002a0344010802500220074891807b0712) (ReplayFast.packedGroup 6 0x13d4005851d00b6295c000810313be025c18d900d0fca1da42d78ca28027003400981fc80170034014801b06ce002c00b801501c9002e0108025001603da014c02500163c62010c02500163c64006801b004a002c156802100520d9c8ab8df11cd900a6004800d003600940058021061e455c4aa8031229a00a401d83e7000d00c68628cc71a9500a600d802506ce00bc006800b0042134c26683d9090e3ea491e810312ed006e00491dd0017002400d8025006228847888a0f06d6002c060854702aa14b4072848b007200f452d803b0052001a01ec5d702221ff201cc54d0002473c52d400b80122884507836b1a2a1c5c37280391dc600bc01d83c3245e01f4005403b805e0f646c1840e807300245108a0f06d634543878ec30c1a003466f90d1201a43641ce821b13ca066405d916f047100c600484b90036003401c80c1012214b401880e48073154468a8cc71e7100c6006829b004a00c438887390d5100c62758d1509e6135406081dd045a02a200dc00909720024012801b002e0dbc207802b87ce3a8a00dc02500360024534836f21a63a8c9248e6c804b002402d8083004a297c512802b1a96284a015c00900b600940158a2506ce1c5c3778f9100323e32015c05b004a020c081802a804b040c0048025005a00340418031201a1d9c3b487110dd21c4c7a98a1d06ce34540608009143a00347c8831102aa222a018c00913c2275c26b836722ea13ac00c87170dde3e42012c009005a020c25c84db1ec24532006c9f5004a23a4006895322aa07b404189fb055a0a4c711402593ee009403a89fe804b0024012401d891647fa006c009018623a4006805b13f627d402d801701ca0d9c28e83e3212213d483780790d9e1c1439c80c100ca0e5c36484c10b16164487a818904ce0d02006c00d13fe0074018808313ee040c4e98195008a16645f78e42806300244fa80c306ce27d44fd800d00621ce493a89ea80631c4437484eb0b5a002420b80c2803b00244fa800d13fe030c06083671a2a1c4439c801d188a27ea00ec0c1010627dc77f800913ea23a406183671a2a1c3c38184d9246a0072006c9ff006227dc0818083001a27ea018c00913ea009647480c30002040c4e98f530e3a1c446a589ea803b040c4e9400d8012001400d829b13a6176c149895301860a2c0068367005e004c00e84f31a2a07748d3401d8e1e1c4476187390c22162c24383d907c61344072401b8d7a29a2002c8fb000a006c8f488f5001223b400e836b11d50076004801701ca23b44748015a1221c141f180148037002400288ed11ea23ec00e88cd00360d9c474810311ce049c2ed8bdd018214b4971401b800a039447a88fb000a007446680250062006c41e88ea80630cdc4744025801223b447590350d990076002830f11d10016081830d11f6009400b801d0cee0014489808b00122444061836b1752424439c4005802e244400283e1121100162a6852f090e005c4888009046a030c45184bb04ce1c1c00286d107360d8c4844025861a19dc00491e91202176c06188fb003a07744898315004a00c447d801d03ba47a42a68551007a245a018c613012a1d9a012c00910c6030c18c803f122e24242a892ef06d63d0409f401d80620c3447a800911da009400e91e900620c6c47d91eb11ee0d9c279870f1d860cc433b403191d20c54004801d23d223ec0128677046a030c484891306d617e490c87390e321ad484183df0202162c673923d0aaa1d3200ec8fb006200e44318009002e2444474890907c21e540618677122617e401b8739003900e65148031802e45ac03980090cee23ec18688ed11d60f8401880c111ea00de1b58ce701fa01f409280bb01d500c61f0878d20de091447b8739217a23d2012c0230206239a011c103061a240200ec245122d006e00088f7002715342a88e56801b23d414d89f4801702ec092817c801300240058fab001a00c2005c00d00120ccc87640098a3a00bc00980091ce2002a009c1030a3a0094052811701f60f9c01b800f00260072005c00d0206147401280a5022e04341bc84e3005e00d40058023139212bc0ba801b0b1a095201bc1030a3a00940528117021a3722019c01d15460f7c573402d81060004100800116be00dc01680010a9a00cc3068de70f520ccc020811f2032049401c831b061a030450580e50816287201cc9f715ee2a9c57180c303c6122c037403780024532019c549229900b60168001010600ca016c54d1a8615440168001006729e418689e0805b00b406091cf09b500b626d860d005a0c3453d402d9f12151c1168033233d00062ab802d020613d401c84f50a3a000400683ce800300b4081800125d62402000c10309ea1474306854d0076153427a8103000200dc28e854500da018c3cf85a3199100ee0f68c31008100de27a854d0aae00b40818039006e1472000c54d09ea155c016810300021a4c01b803994ca3c1201bd0a10a8a14ec2e2804a800300dc00081dd020600b42ab860d0a9a00e448340378002040c0168557006e011a01cc03d120500de00081dd020600b430689030a9a00f2000c00109ea154c2ab802d020600dc0e4860d1a8600e4548804d1fd200ea026ca9109ea07240f7804f007731dc1b28a84807330c40f6854d00810006016855f0ac231bc01d803900023f9402683811bea)) (q (ReplayFast.packedGroup 5 0x161c1b3836f001600140f1800d055a07b470e829312f60f7c02e8e2e801b002400180c306ce001c005800503c613cc38b86ef005e003400791070f91003e004800701860d9c0f18315113a13cc38b86ef01f6003a006c00900060004061800d06ce001c005800503c613cc38b86e507be0eec1ce8ce700fa15ec07d831524e61ce4017858b0a9a317c0088609030222ac95b80fe8023002400580030002030c0068367000e00140f184f30e2e1b941ef83bb073a49cc39c858b0a9a317c2bd80fb062a1bbc01781b300224adc91781251161004600480c31156003e7c8818a80173fbc000c0090006030c00080070016003c57c8aab000a00bc18a857b115a03ec24084d3062606041f580891315003e00080070106003c030917a801f000400383151151002e004836f0006030c1b380010016003c00883dd01062a9a008c00101062b8a007c00906de000c06183670002001c0418ea3122a2a9c0f1805d062a486c0f6801911510036004805b0186005c001836706de002e019802a800700240018af5002e016c5708af107c60f9c00f836f1d45000e0008aed000e040c53b85db010600245528af106260c5400f836f07be2614453802b002e36447b4852d00c22bd424383d915de1864578400180160004001800d09ea0024061851d00b6006457a806115c22a9400f83dd00390036000912e80170c3400340039e460006004800702d2040c003800100060034078800b0002135c0038693061a0b3426d8f5b1502006438a85d707ea1aaa006c0070016078c000801700b6040c7ad87110e720c3400184db001a29d402187f507c200dc1228a7a801b040c003830d14d9002e00380230003001c005836709ea147400680110002177c15c84d70e3a1d9c27d900d06f6069c7ab803507e24214221400d80b647a43dd83f510ee006477c400b800e0ae4024400581060012003c00b000e0034081800511ce020c47a802d11ee003c5f4900c80231c443fe400f801212e2005c007020e0012003c01b002a002c0068a4f14a6003c7f2800707b2040c4ef8011002e295c18d81e7061e03044af84df0a8e3c2434e4011800e006c1f340078012003c006801b0016294c14d801101ca0f8c0038e73004e295a008c00b002a293c0178010801f002c00a8a4f005e004c007801189a61204897400f8012004c00a800b149e006c0108507001a294c14d802f01ca0f8c18880071ce6003c4448a57055a004407d81030a5e022409e92a902f1004e00d801307cd008600d801307ce002466440138016005c52b800d0036294c14d8015149e040c4ef830f0026257a00dc0150016020c5274015801a) (ReplayFast.packedGroup 0 0x3830d0012000c06180070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28296 : (runProg 6 (evenMask 217) (s28296,get4 s28296 0) p28296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h96 h100 h102 h103 h108 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28296 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4359,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R Z5363 u90 90) u102 102),Z940,Z940⟩,⟨(R u121 Z2115 121),(R (R Z6674 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3106 116),Z7463,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z268,(R Z4942 u90 90),Z268,Z268⟩,⟨(R u71 Z1171 71),(R Z5442 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2390 126),Z6823,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z460,(R (R Z5089 u84 84) u96 96),Z460,Z460⟩,⟨(R u93 Z1490 93),(R Z5648 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u116 Z2640 116),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3756⟩,⟨⟨(R Z704 u94 94),(R Z5239 u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1773 36),Z5870,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2875 u103 103),(R (R Z7223 u44 44) u108 108),(R Z2875 u103 103),(R Z2875 u103 103)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4456 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1047 u29 29),(R Z5379 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2169,Z6732,Z2169,Z2169⟩,⟨(R (R Z3260 u125 125) u128 128),Z7516,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4982 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1205,(R (R Z5600 u96 96) u102 102),Z1205,Z1205⟩,⟨Z2434,Z6864,Z2434,Z2434⟩,⟨Z3525,(R (R Z7804 u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5140 u84 84) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u93 Z1590 93),(R Z5735 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),Z7054,(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116)⟩,Z3789⟩,⟨⟨(R u71 Z748 71),(R Z5266 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z6070,Z1879,Z1879⟩,⟨Z2920,Z7271,Z2920,Z2920⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4594,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1084 30),(R Z5396 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2233,Z6758,Z2233,Z2233⟩,⟨Z3352,Z7582,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z343 7),(R Z5042 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5616 u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6904,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3611⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5172 u84 84) u114 114),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u1 Z1674 1),(R Z5777 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2770 u125 125),Z7113,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3831⟩,⟨⟨Z811,Z5295,Z811,Z811⟩,⟨(R (R Z1949 u46 46) u54 54),Z6330,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z7320,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4263 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5412 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2326,Z6781,Z2326,Z2326⟩,⟨Z3417,(R (R Z7669 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z398 1),(R Z5069 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R (R Z5632 u96 96) u114 114),Z1369,Z1369⟩,⟨(R u121 Z2547 121),Z6938,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3674⟩,⟨⟨(R u30 Z658 30),(R Z5203 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1720,Z5819,Z1720,Z1720⟩,⟨Z2843,(R (R Z7163 u44 44) u108 108),Z2843,Z2843⟩,Z3875⟩,⟨⟨Z877,(R Z5322 u90 90),Z877,Z877⟩,⟨Z2044,(R (R Z6518 u44 44) u108 108),Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z7374,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4297 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4431 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5367 u90 90) u102 102) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2123 121),Z6713,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),Z7474,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z287,(R (R Z4946 u90 90) u114 114),Z287,Z287⟩,⟨Z1177,Z5471,Z1177,Z1177⟩,⟨Z2402,(R Z6829 u28 28),Z2402,Z2402⟩,⟨Z3500,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5116 u84 84) u96 96) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5652 u96 96),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u116 Z2646 116),Z7013,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3761⟩,⟨⟨(R u7 Z714 7),(R Z5243 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5958,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2888,Z7233,Z2888,Z2888⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4467 u96 96),Z35,Z35⟩,⟨(R u93 Z1054 93),(R Z5383 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2185 u108 108),Z6741,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,(R Z7530 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z328 71),(R Z4986 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,(R (R Z5604 u96 96) u102 102),Z1224,Z1224⟩,⟨Z2443,(R (R Z6874 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3550,(R (R Z7814 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z529 76),(R Z5150 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1595 93),(R (R Z5742 u102 102) u114 114),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7063,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3805⟩,⟨⟨Z774,Z5273,Z774,Z774⟩,⟨Z1914,Z6118,Z1914,Z1914⟩,⟨(R u57 Z2940 57),(R (R Z7283 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5400 u90 90),Z1105,Z1105⟩,⟨(R Z2239 u108 108),Z6764,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),Z5047,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5620 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2495,Z6911,Z2495,Z2495⟩,Z3644⟩,⟨⟨(R Z625 u29 29),(R (R Z5180 u84 84) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1694 65),(R Z5790 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2813 126),Z7123,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3839⟩,⟨⟨(R u65 Z840 65),(R Z5302 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),Z6374,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7331,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4273 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4915 u84 84) u114 114),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),(R Z5416 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2334,(R (R Z6789 u44 44) u108 108),Z2334,Z2334⟩,⟨Z3427,(R (R Z7701 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5636 u96 96),Z1376,Z1376⟩,⟨(R Z2556 u114 114),(R Z6949 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3708⟩,⟨⟨(R u30 Z669 30),(R Z5207 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u36 Z1728 36),(R Z5827 u114 114),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2851,(R (R Z7169 u44 44) u108 108),Z2851,Z2851⟩,Z3883⟩,⟨⟨Z887,(R Z5326 u90 90),Z887,Z887⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z6550 u28 28),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u121 Z3048 121),(R (R Z7384 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4439 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R (R Z5371 u90 90) u102 102),Z973,Z973⟩,⟨Z2131,Z6720,Z2131,Z2131⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7491 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4950 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1194,(R Z5495 u114 114),Z1194,Z1194⟩,⟨Z2409,Z6838,Z2409,Z2409⟩,⟨Z3509,(R (R Z7772 u44 44) u108 108),Z3509,Z3509⟩⟩,⟨⟨Z484,(R (R Z5120 u84 84) u96 96),Z484,Z484⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5714 u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2658,Z7037,Z2658,Z2658⟩,Z3776⟩,⟨⟨(R u7 Z725 7),(R Z5258 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1822 36),(R Z5990 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7242,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4539 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1067 93),(R Z5388 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2189,Z6747,Z2189,Z2189⟩,⟨Z3326,(R (R Z7542 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),(R Z4990 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u96 96),(R Z5608 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2451 u103 103),(R (R Z6880 u44 44) u108 108),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3568,(R (R Z7829 u44 44) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z578 76),(R Z5156 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u30 Z1608 30),(R Z5752 u102 102),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2748,Z7077,Z2748,Z2748⟩,Z3823⟩,⟨⟨(R u76 Z785 76),(R Z5279 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1923 u103 103),(R (R Z6154 u44 44) u108 108),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨Z88,Z4663,Z88,Z88⟩,⟨Z1115,(R (R Z5404 u90 90) u114 114),Z1115,Z1115⟩,⟨Z2310,Z6768,Z2310,Z2310⟩,⟨Z3382,(R (R Z7623 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5060 u84 84) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5624 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6920,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3654⟩,⟨⟨(R u93 Z635 93),(R Z5193 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1701 65),Z5799,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2827,(R (R Z7148 u44 44) u108 108),Z2827,Z2827⟩,Z3858⟩,⟨⟨(R u65 Z849 65),Z5311,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z6418,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z7340,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4924 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5434 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2344 u125 125),Z6805,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3443,Z7718,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5080 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R (R Z5640 u96 96) u114 114),Z1390,Z1390⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6967 u44 44) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3716⟩,⟨⟨Z685,Z5213,Z685,Z685⟩,⟨(R (R Z1760 u100 100) u102 102),Z5850,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2856,(R (R Z7198 u44 44) u108 108),Z2856,Z2856⟩,(R Z4050 u84 84)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5344 u90 90) u96 96),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2083,Z6606,Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R (R Z7394 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4448 u96 96) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5375 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6726,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3256,(R (R Z7508 u44 44) u108 108),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z317 7),Z4959,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,Z5507,Z1198,Z1198⟩,⟨Z2428,Z6857,Z2428,Z2428⟩,⟨Z3519,(R (R Z7791 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5124 u84 84) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,(R Z5722 u102 102),Z1553,Z1553⟩,⟨(R u116 (R (R Z2713 u100 100) u114 114) 116),Z7047,(R u116 (R (R Z2713 u100 100) u114 114) 116),(R u116 (R (R Z2713 u100 100) u114 114) 116)⟩,Z3783⟩,⟨⟨(R u71 Z740 71),(R (R Z5262 u102 102) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6010,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u116 Z2911 116),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1078 30),(R Z5392 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2212 u44 44),Z6751,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3337,(R (R Z7561 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z339 7),(R Z5023 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5612 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2463,Z6894,Z2463,Z2463⟩,⟨Z3574,(R (R Z7845 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z586 76),(R Z5162 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5768 u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2761,Z7094,Z2761,Z2761⟩,Z3827⟩,⟨⟨(R u76 Z797 76),Z5288,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1937,Z6242,Z1937,Z1937⟩,⟨(R u121 Z2952 121),Z7302,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4683 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5408 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6774,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,(R Z7633 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z386,(R Z5065 u84 84),Z386,Z386⟩,⟨(R Z1363 u28 28),(R Z5628 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2512 57),Z6926,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨Z652,(R Z5199 u90 90),Z652,Z652⟩,⟨(R u36 Z1713 36),(R Z5806 u114 114),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2837,Z7158,Z2837,Z2837⟩,Z3862⟩,⟨⟨(R u65 Z856 65),(R Z5318 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,Z6462,Z2030,Z2030⟩,⟨(R u57 Z3030 57),(R Z7354 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4290 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4935,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5438 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2377 126),Z6812,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,(R (R Z7727 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z436,(R (R Z5084 u84 84) u90 90),Z436,Z436⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5644 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2632,Z6981,Z2632,Z2632⟩,Z3735⟩,⟨⟨(R Z699 u94 94),Z5221,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z5864,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2866,(R (R Z7211 u44 44) u108 108),Z2866,Z2866⟩,(R Z4060 u90 90)⟩,⟨⟨Z926,(R (R Z5348 u90 90) u96 96),Z926,Z926⟩,⟨(R u57 Z2093 57),Z6634,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7439,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4427 u96 96) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R (R Z5364 u90 90) u102 102),Z943,Z943⟩,⟨(R u121 Z2117 121),Z6686,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7464 u44 44) u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z269,(R Z4943 u90 90),Z269,Z269⟩,⟨(R u71 Z1172 71),(R Z5454 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2393 126),Z6824,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3491,(R Z7745 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5096 u84 84) u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5649 u96 96),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u116 Z2642 116),Z7009,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3757⟩,⟨⟨(R u7 Z707 7),(R Z5240 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z5871,Z1791,Z1791⟩,⟨(R Z2876 u103 103),Z7226,(R Z2876 u103 103),(R Z2876 u103 103)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4459 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1049 u29 29),(R Z5380 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2171,Z6733,Z2171,Z2171⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7518 u44 44) u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4983 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1206,(R (R Z5601 u96 96) u102 102),Z1206,Z1206⟩,⟨Z2437,(R (R Z6865 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3545,(R (R Z7808 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5141 u84 84) u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1591 93),(R Z5736 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2719,Z7056,Z2719,Z2719⟩,Z3792⟩,⟨⟨(R u71 Z749 71),(R Z5267 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1885,Z6082,Z1885,Z1885⟩,⟨(R u116 Z2923 116),(R (R Z7274 u44 44) u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z5397 u90 90) u114 114),Z1088,Z1088⟩,⟨(R Z2236 u108 108),Z6759,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3353,(R (R Z7584 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z344 7),(R Z5043 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5617 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2482,Z6905,Z2482,Z2482⟩,Z3613⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5174 u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u1 Z1677 1),Z5784,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2771 u125 125),(R (R Z7114 u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3833⟩,⟨⟨(R u1 Z814 1),(R Z5298 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6334 u44 44) u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7326,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4264 u90 90) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4908 u84 84) u96 96),Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5413 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2328,Z6786,Z2328,Z2328⟩,⟨Z3422,(R (R Z7678 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z404 1),(R Z5071 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1372,(R Z5633 u96 96),Z1372,Z1372⟩,⟨(R u121 Z2548 121),Z6939,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩,⟨⟨Z663,(R Z5204 u90 90),Z663,Z663⟩,⟨(R u36 Z1723 36),Z5821,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2848,Z7164,Z2848,Z2848⟩,Z3880⟩,⟨⟨Z879,(R Z5323 u90 90),Z879,Z879⟩,⟨(R u36 Z2047 36),(R Z6534 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3045 121),(R (R Z7379 u44 44) u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4298 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4432 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R (R Z5368 u90 90) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2125 121),Z6714,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7475 u44 44) u108 108),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z290,(R Z4947 u90 90),Z290,Z290⟩,⟨Z1182,Z5474,Z1182,Z1182⟩,⟨Z2404,Z6833,Z2404,Z2404⟩,⟨Z3501,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5117 u84 84) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5710 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u116 Z2647 116),(R (R Z7018 u44 44) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3762⟩,⟨⟨(R u7 Z716 7),(R Z5244 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5962,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7234 u44 44) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4523 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1056,(R (R Z5384 u90 90) u114 114),Z1056,Z1056⟩,⟨(R Z2186 u108 108),Z6742,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,Z7534,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z330 71),(R Z4987 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5605 u96 96) u102 102),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2446,Z6875,Z2446,Z2446⟩,⟨Z3560,(R (R Z7819 u44 44) u108 108),Z3560,Z3560⟩⟩,⟨⟨Z545,(R (R Z5151 u84 84) u114 114),Z545,Z545⟩,⟨Z1597,(R Z5745 u102 102),Z1597,Z1597⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7064 u44 44) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3806⟩,⟨⟨(R Z779 u12 12),Z5275,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6122,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u57 Z2941 57),Z7284,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4647,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5401 u90 90),Z1108,Z1108⟩,⟨(R Z2240 u108 108),Z6765,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3373,(R (R Z7608 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z364 71),Z5052,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1293 30),(R Z5621 u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6912,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3645⟩,⟨⟨(R u93 Z628 93),(R (R Z5181 u84 84) u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1695 65),Z5792,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2821 u102 102) u114 114),(R (R Z7124 u44 44) u108 108),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3840⟩,⟨⟨(R u65 Z843 65),Z5304,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),Z6382,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7337,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4917 u84 84),Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5417 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,⟨Z3428,Z7707,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R Z5637 u96 96),Z1378,Z1378⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6952,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3710⟩,⟨⟨Z679,(R Z5209 u96 96),Z679,Z679⟩,⟨Z1729,Z5837,Z1729,Z1729⟩,⟨Z2852,Z7182,Z2852,Z2852⟩,Z3884⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5341 u90 90) u96 96) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z6554 u28 28) u44 44) u108 108),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u121 Z3055 121),(R (R Z7388 u44 44) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4440 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R (R Z5372 u90 90) u102 102),Z976,Z976⟩,⟨Z2136,Z6723,Z2136,Z2136⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7497 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4951 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1195,(R Z5498 u114 114),Z1195,Z1195⟩,⟨Z2411,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2411,Z2411⟩,⟨Z3510,(R (R Z7778 u44 44) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5121 u84 84) u96 96) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5715 u102 102),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2659,Z7039,Z2659,Z2659⟩,Z3778⟩,⟨⟨(R u71 Z733 71),(R Z5259 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1825 36),Z5998,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2907,Z7243,Z2907,Z2907⟩,(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4543 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R Z5389 u90 90),Z1072,Z1072⟩,⟨Z2200,Z6748,Z2200,Z2200⟩,⟨Z3328,(R (R Z7548 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z336 7),(R Z5005 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5609 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2452 u103 103),Z6884,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3569,(R (R Z7833 u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z580 76),(R Z5157 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u30 Z1609 30),Z5759,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2755,(R (R Z7078 u44 44) u108 108),Z2755,Z2755⟩,Z3824⟩,⟨⟨Z788,Z5282,Z788,Z788⟩,⟨Z1925,Z6182,Z1925,Z1925⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7299,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4666,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R (R Z5405 u90 90) u114 114),Z1121,Z1121⟩,⟨(R (R Z2316 u46 46) u61 61),Z6771,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,Z7624,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5062 u84 84) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,(R Z5625 u96 96),Z1341,Z1341⟩,⟨(R (R Z2506 u108 108) u128 128),Z6921,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3656⟩,⟨⟨(R u93 Z641 93),(R (R Z5195 u90 90) u96 96),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1703 65),Z5800,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2830,Z7153,Z2830,Z2830⟩,Z3859⟩,⟨⟨(R u65 Z851 65),(R (R Z5314 u90 90) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),Z6430,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z7347,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4927,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5435 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2345 u125 125),Z6807,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3445,(R (R Z7723 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5081 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R (R Z5641 u96 96) u114 114),Z1391,Z1391⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6972 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3719⟩,⟨⟨Z687,Z5214,Z687,Z687⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5852,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2860,Z7202,Z2860,Z2860⟩,Z4056⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5345 u90 90) u96 96),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2086 57),Z6610,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z7404,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4319 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4451 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5376 u90 90) u114 114),Z1023,Z1023⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6727 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3257,(R Z7512 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z318 71),(R Z4960 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1200,Z5508,Z1200,Z1200⟩,⟨Z2430,Z6858,Z2430,Z2430⟩,⟨Z3521,Z7795,Z3521,Z3521⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5125 u84 84) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1560,(R Z5723 u102 102),Z1560,Z1560⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),Z7048,(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩,Z3784⟩,⟨⟨(R u71 Z742 71),(R Z5263 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z6014 u44 44) u108 108),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2914,Z7266,Z2914,Z2914⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z5393 u90 90),Z1079,Z1079⟩,⟨Z2226,Z6752,Z2226,Z2226⟩,⟨Z3339,(R (R Z7563 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z340 7),(R Z5036 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),(R Z5613 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6896,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3575,Z7847,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z589 76),(R Z5165 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨(R Z2766 u125 125),Z7100,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3828⟩,⟨⟨Z799,Z5289,Z799,Z799⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6278 u44 44) u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R (R Z7303 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4711,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5409 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2322,(R (R Z6775 u44 44) u108 108),Z2322,Z2322⟩,⟨Z3390,(R (R Z7639 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z387,(R Z5066 u84 84),Z387,Z387⟩,⟨(R Z1364 u28 28),(R Z5629 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2515 57),Z6927,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3668⟩,⟨⟨Z653,(R Z5200 u90 90),Z653,Z653⟩,⟨(R u36 Z1714 36),Z5814,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2838,(R (R Z7159 u44 44) u108 108),Z2838,Z2838⟩,Z3863⟩,⟨⟨Z859,(R Z5319 u90 90),Z859,Z859⟩,⟨(R u36 Z2035 36),Z6474,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3031 57),Z7365,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4291 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4937 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5439 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2380 126),Z6813,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,(R (R Z7729 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z440,(R (R Z5085 u84 84) u90 90),Z440,Z440⟩,⟨(R u93 Z1484 93),(R Z5645 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2634 u52 52),(R Z6982 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737⟩,⟨⟨(R Z701 u94 94),(R (R Z5236 u96 96) u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨Z2869,Z7215,Z2869,Z2869⟩,(R Z4070 u96 96)⟩,⟨⟨Z932,(R (R Z5349 u90 90) u96 96),Z932,Z932⟩,⟨(R u57 Z2095 57),(R (R Z6638 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7440 u44 44) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4428 u96 96) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R (R Z5365 u90 90) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),(R (R Z6690 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),Z7465,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z270,(R Z4944 u90 90),Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5460 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2396 u102 102),(R (R Z6825 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3495,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z462 u12 12),(R Z5097 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5650 u96 96),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u116 Z2644 116),Z7011,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3759⟩,⟨⟨(R u7 Z710 7),(R (R Z5241 u96 96) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1805,Z5872,Z1805,Z1805⟩,⟨(R Z2877 u103 103),Z7227,(R Z2877 u103 103),(R Z2877 u103 103)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4462 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1051 93),(R Z5381 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2180,Z6736,Z2180,Z2180⟩,⟨(R Z3263 u125 125),(R Z7524 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4984 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1207,(R (R (R Z5602 u96 96) u102 102) u114 114),Z1207,Z1207⟩,⟨Z2439,Z6869,Z2439,Z2439⟩,⟨Z3546,Z7809,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1592 93),(R (R Z5740 u102 102) u114 114),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2735,Z7060,Z2735,Z2735⟩,Z3801⟩,⟨⟨(R u71 Z751 71),Z5269,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,(R (R Z6086 u44 44) u108 108),Z1894,Z1894⟩,⟨(R Z2928 u128 128),Z7278,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4189 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4623,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1093 30),(R Z5398 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2237 u108 108),(R (R Z6760 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3355,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R Z5044 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5618 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2484,Z6906,Z2484,Z2484⟩,Z3616⟩,⟨⟨Z599,(R Z5176 u84 84),Z599,Z599⟩,⟨(R u65 Z1689 65),Z5786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2800 126),Z7117,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3835⟩,⟨⟨(R u1 Z817 1),(R Z5300 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),(R Z6362 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7327,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4271 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4912 u84 84),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1137 7),(R Z5414 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2330,Z6787,Z2330,Z2330⟩,⟨Z3424,Z7679,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z405 1),(R Z5072 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1373,(R Z5634 u96 96),Z1373,Z1373⟩,⟨(R u121 Z2550 121),Z6941,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3677⟩,⟨⟨(R u30 Z664 30),(R Z5205 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1724 36),(R Z5824 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2849,Z7166,Z2849,Z2849⟩,Z3881⟩,⟨⟨Z882,(R Z5324 u90 90),Z882,Z882⟩,⟨Z2076,(R Z6538 u28 28),Z2076,Z2076⟩,⟨(R u121 Z3046 121),Z7380,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4299 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4434 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R Z5369 u90 90) u102 102),Z969,Z969⟩,⟨(R u121 Z2126 121),Z6715,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,(R (R Z7479 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z295 u102 102),(R Z4948 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1184,Z5479,Z1184,Z1184⟩,⟨Z2406,Z6834,Z2406,Z2406⟩,⟨Z3505,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5118 u84 84) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5711 u102 102) u114 114),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u116 Z2649 116),(R (R Z7023 u44 44) u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3763⟩,⟨⟨(R u7 Z722 7),(R Z5245 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u103 103),Z5970,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7237,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4527 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1058 93),(R Z5385 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2187,Z6743,Z2187,Z2187⟩,⟨Z3323,(R (R Z7535 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4988 u96 96),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5606 u96 96) u102 102),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2448 u103 103),Z6877,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3564,(R (R Z7823 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z573 76),(R Z5152 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1598,(R Z5750 u102 102),Z1598,Z1598⟩,⟨(R (R Z2744 u54 54) u61 61),Z7074,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3808⟩,⟨⟨(R Z780 u12 12),Z5276,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6130 u28 28),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u57 Z2945 57),Z7286,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4650 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R Z5402 u90 90),Z1112,Z1112⟩,⟨Z2241,Z6766,Z2241,Z2241⟩,⟨Z3375,(R (R Z7614 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5057 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u30 Z1294 30),(R Z5622 u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6916,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3651⟩,⟨⟨(R u93 Z631 93),(R (R Z5182 u84 84) u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1698 65),Z5794,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z7127,Z2825,Z2825⟩,Z3841⟩,⟨⟨(R u65 Z845 65),Z5308,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),(R (R Z6386 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7338,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4920 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5432 u96 96) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2339,Z6800,Z2339,Z2339⟩,⟨Z3430,(R (R Z7708 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5078 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R (R Z5638 u96 96) u114 114),Z1379,Z1379⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6955 u44 44) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3712⟩,⟨⟨Z680,(R Z5211 u102 102),Z680,Z680⟩,⟨Z1732,(R Z5840 u114 114),Z1732,Z1732⟩,⟨Z2853,(R (R Z7184 u44 44) u108 108),Z2853,Z2853⟩,Z3885⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5342 u90 90) u96 96),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z6586 u44 44) u108 108),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u121 Z3056 121),Z7389,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4443 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R Z5373 u90 90),Z982,Z982⟩,⟨Z2145,Z6724,Z2145,Z2145⟩,⟨(R (R Z3234 u61 61) u64 64),Z7501,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4953 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,Z5504,Z1196,Z1196⟩,⟨Z2413,(R (R Z6852 u44 44) u108 108),Z2413,Z2413⟩,⟨Z3515,Z7779,Z3515,Z3515⟩⟩,⟨⟨Z493,(R (R Z5122 u84 84) u96 96),Z493,Z493⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5716 u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2665,Z7040,Z2665,Z2665⟩,Z3780⟩,⟨⟨(R u71 Z736 71),(R Z5260 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1831 36),Z6002,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2908,(R (R Z7244 u44 44) u108 108),Z2908,Z2908⟩,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4551 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5390 u90 90),Z1076,Z1076⟩,⟨Z2207,Z6749,Z2207,Z2207⟩,⟨Z3333,(R (R Z7553 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5006 u102 102) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5610 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2453 u103 103),Z6885,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3570,(R (R Z7837 u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z583 76),(R Z5158 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1614,Z5764,Z1614,Z1614⟩,⟨Z2757,Z7088,Z2757,Z2757⟩,Z3825⟩,⟨⟨(R u76 Z791 76),Z5284,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1928,(R Z6194 u28 28),Z1928,Z1928⟩,⟨(R u121 Z2949 121),Z7300,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4222⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4671,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5406 u90 90) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6772,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3385,(R (R Z7627 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z369 71),(R Z5063 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R (R Z5626 u96 96) u114 114),Z1358,Z1358⟩,⟨Z2507,Z6924,Z2507,Z2507⟩,Z3658⟩,⟨⟨(R u93 Z644 93),(R (R Z5197 u90 90) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1704 65),Z5801,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2834,(R (R Z7154 u44 44) u108 108),Z2834,Z2834⟩,Z3860⟩,⟨⟨(R u65 Z853 65),(R (R Z5316 u90 90) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),(R (R Z6434 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7348,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4931 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5436 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2346 u125 125),(R Z6808 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3446,Z7724,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R Z5642 u96 96) u114 114),Z1393,Z1393⟩,⟨Z2613,Z6977,Z2613,Z2613⟩,Z3722⟩,⟨⟨Z689,Z5215,Z689,Z689⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5857 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2862,Z7208,Z2862,Z2862⟩,(R Z4058 u90 90)⟩,⟨⟨Z917,(R (R (R Z5346 u90 90) u96 96) u114 114),Z917,Z917⟩,⟨(R u57 Z2089 57),(R (R Z6614 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),(R (R Z7407 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4320 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4453 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u29 29),(R Z5377 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6730,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7514,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4980 u96 96) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1201,(R (R Z5598 u96 96) u102 102),Z1201,Z1201⟩,⟨Z2431,(R (R Z6859 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3522,(R (R Z7799 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5126 u84 84) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1572,(R Z5728 u102 102),Z1572,Z1572⟩,⟨(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),(R (R Z7049 u44 44) u108 108),(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116)⟩,Z3786⟩,⟨⟨(R u71 Z745 71),(R Z5264 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨(R u116 Z2916 116),Z7267,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4576,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1081 30),(R Z5394 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2230,Z6753,Z2230,Z2230⟩,⟨Z3341,(R Z7578 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z341 7),Z5037,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1251 57),(R Z5614 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6897 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3577⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5167 u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u1 Z1666 1),(R Z5775 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2767 u125 125),Z7102,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3829⟩,⟨⟨(R u76 Z802 76),Z5291,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1947 u54 54),Z6298,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2955 121),Z7307,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4261 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4727,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5410 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2323,Z6776,Z2323,Z2323⟩,⟨Z3413,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5067 u84 84) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z5630 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),(R (R Z6928 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3671⟩,⟨⟨Z654,(R Z5201 u90 90),Z654,Z654⟩,⟨(R u36 Z1715 36),Z5816,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2839,Z7160,Z2839,Z2839⟩,Z3866⟩,⟨⟨Z864,(R Z5320 u90 90),Z864,Z864⟩,⟨(R u36 Z2041 36),(R (R Z6478 u44 44) u108 108),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3032 57),Z7372,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z4939 u90 90) u96 96),Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5440 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2384 126),(R (R Z6814 u44 44) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z458,(R (R Z5086 u84 84) u90 90),Z458,Z458⟩,⟨(R u93 Z1485 93),(R Z5646 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2635 u52 52),Z6987,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3738⟩,⟨⟨(R Z702 u94 94),(R Z5237 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1767 36),Z5868,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2872 u103 103),Z7221,(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R Z4071 u96 96)⟩,⟨⟨Z935,(R (R Z5350 u90 90) u96 96),Z935,Z935⟩,⟨(R u57 Z2102 57),Z6654,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4346 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4429 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z5366 u90 90) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2121 121),(R (R Z6698 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3205 126),(R (R Z7470 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z285,(R Z4945 u90 90),Z285,Z285⟩,⟨(R u71 Z1175 71),(R Z5462 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2401,Z6828,Z2401,Z2401⟩,⟨Z3498,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z467 76),(R Z5098 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5651 u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u116 Z2645 116),(R (R Z7012 u44 44) u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3760⟩,⟨⟨(R u7 Z713 7),(R Z5242 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5954,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2878,Z7232,Z2878,Z2878⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4463 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R Z5382 u90 90),Z1053,Z1053⟩,⟨(R Z2183 u108 108),Z6740,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4985 u96 96) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,(R (R Z5603 u96 96) u102 102),Z1212,Z1212⟩,⟨Z2440,(R (R Z6870 u44 44) u108 108),Z2440,Z2440⟩,⟨Z3547,(R (R Z7812 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z526 76),(R Z5149 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1594 93),(R (R Z5741 u102 102) u114 114),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7061,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3803⟩,⟨⟨Z758,Z5272,Z758,Z758⟩,⟨Z1897,Z6110,Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R (R Z7279 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z5399 u90 90),Z1103,Z1103⟩,⟨(R Z2238 u108 108),Z6763,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,Z7602,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R Z5046 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5619 u96 96) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2489,Z6909,Z2489,Z2489⟩,Z3620⟩,⟨⟨(R Z620 u29 29),(R (R Z5178 u84 84) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1692 65),Z5788,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2807 126),Z7121,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3837⟩,⟨⟨(R u1 Z823 1),(R Z5301 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z6370,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R (R Z7328 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4272 u90 90) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4914 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1139 7),(R Z5415 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2332,Z6788,Z2332,Z2332⟩,⟨Z3425,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5073 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5635 u96 96),Z1375,Z1375⟩,⟨(R u121 Z2551 121),(R (R Z6942 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3707⟩,⟨⟨(R u30 Z666 30),(R Z5206 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u36 Z1726 36),(R Z5825 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2850,(R (R Z7167 u44 44) u108 108),Z2850,Z2850⟩,Z3882⟩,⟨⟨Z885,(R Z5325 u90 90),Z885,Z885⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z6542 u28 28),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u121 Z3047 121),Z7383,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4300 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4435 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R (R Z5370 u90 90) u102 102),Z971,Z971⟩,⟨(R u121 Z2128 121),Z6716,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,Z7480,Z3231,Z3231⟩⟩,⟨⟨(R Z296 u102 102),(R Z4949 u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1193,Z5480,Z1193,Z1193⟩,⟨Z2407,(R (R Z6835 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3506,Z7771,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5119 u84 84) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5712 u102 102),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2655,(R (R Z7027 u44 44) u108 108),Z2655,Z2655⟩,Z3775⟩,⟨⟨(R u7 Z723 7),(R Z5246 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1819 36),Z5974,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7241,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4531 u102 102) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1064 93),(R Z5386 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2188 u108 108),(R (R Z6744 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3324,Z7541,Z3324,Z3324⟩⟩,⟨⟨Z334,(R Z4989 u96 96),Z334,Z334⟩,⟨(R Z1231 u84 84),(R (R Z5607 u96 96) u102 102),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2449 u103 103),(R (R Z6878 u44 44) u108 108),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3566,(R (R Z7827 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z575 76),(R Z5155 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1604 u96 96),(R Z5751 u102 102),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2746,Z7075,Z2746,Z2746⟩,Z3818⟩,⟨⟨(R Z783 u12 12),Z5277,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1921 u102 102) u103 103),Z6134,(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u57 Z2946 57),(R (R Z7289 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4204 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4659,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5403 u90 90) u114 114),Z1114,Z1114⟩,⟨Z2295,Z6767,Z2295,Z2295⟩,⟨Z3378,(R (R Z7619 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z366 71),(R Z5058 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1305 30),(R Z5623 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2504 u128 128),Z6919,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3653⟩,⟨⟨Z632,(R Z5191 u84 84),Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z5796 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2826,Z7145,Z2826,Z2826⟩,Z3854⟩,⟨⟨(R u65 Z847 65),Z5309,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),Z6402,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R (R Z7339 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4279 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5433 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2342 u125 125),(R (R Z6802 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3441,(R (R Z7714 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5079 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,(R (R Z5639 u96 96) u114 114),Z1385,Z1385⟩,⟨(R (R Z2584 u52 52) u58 58),Z6966,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3713⟩,⟨⟨Z683,Z5212,Z683,Z683⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5842 u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2855,Z7187,Z2855,Z2855⟩,Z3947⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5343 u90 90) u96 96),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6602,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z3057 121),Z7391,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4447 u96 96) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5374 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6725,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7502 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4957,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,Z5506,Z1197,Z1197⟩,⟨Z2423,Z6856,Z2423,Z2423⟩,⟨Z3517,(R (R Z7787 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z509,(R (R Z5123 u84 84) u96 96),Z509,Z509⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5719 u102 102) u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u116 Z2697 116),Z7041,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3782⟩,⟨⟨(R u71 Z739 71),(R Z5261 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6006,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u116 Z2910 116),Z7247,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4147 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4562,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R (R Z5391 u90 90) u114 114),Z1077,Z1077⟩,⟨(R Z2210 u44 44),Z6750,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3335,(R (R Z7557 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z338 7),(R Z5008 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5611 u96 96) u114 114),Z1235,Z1235⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,⟨Z3572,(R (R Z7843 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5159 u84 84) u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u30 Z1620 30),Z5766,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2758,Z7090,Z2758,Z2758⟩,Z3826⟩,⟨⟨(R u76 Z795 76),(R Z5286 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1931,(R (R Z6218 u44 44) u108 108),Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z7301,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4674 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5407 u90 90) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6773,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3386,(R (R Z7629 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z370 71),(R Z5064 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1362 u28 28),(R Z5627 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2509 57),Z6925,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨Z647,(R Z5198 u90 90),Z647,Z647⟩,⟨Z1712,(R Z5803 u114 114),Z1712,Z1712⟩,⟨Z2836,Z7155,Z2836,Z2836⟩,Z3861⟩,⟨⟨(R u65 Z854 65),(R Z5317 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),Z6446,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R (R Z7349 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4933,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5437 u96 96) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2347 u125 125),Z6810,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3447,Z7726,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5083 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1430 76),(R Z5643 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2626,(R (R Z6978 u44 44) u108 108),Z2626,Z2626⟩,Z3733⟩,⟨⟨Z693,(R Z5216 u114 114),Z693,Z693⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5861 u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2864,Z7209,Z2864,Z2864⟩,(R Z4059 u90 90)⟩,⟨⟨Z922,(R (R Z5347 u90 90) u96 96),Z922,Z922⟩,⟨(R u57 Z2091 57),Z6626,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,Z7418,Z3071,Z3071⟩,(R Z4327 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4455 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R Z5378 u90 90),Z1046,Z1046⟩,⟨Z2167,Z6731,Z2167,Z2167⟩,⟨(R (R Z3259 u125 125) u128 128),Z7515,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4981 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R (R Z5599 u96 96) u102 102),Z1203,Z1203⟩,⟨Z2433,Z6863,Z2433,Z2433⟩,⟨Z3524,Z7803,Z3524,Z3524⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5138 u84 84) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1574 u29 29),(R (R Z5732 u102 102) u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),Z7052,(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116)⟩,Z3787⟩,⟨⟨(R u71 Z746 71),(R Z5265 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1873,(R Z6062 u28 28),Z1873,Z1873⟩,⟨(R u116 Z2917 116),(R (R Z7268 u44 44) u108 108),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4587,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R Z5395 u90 90),Z1082,Z1082⟩,⟨Z2232,Z6757,Z2232,Z2232⟩,⟨Z3351,Z7581,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),Z5041,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1256 u29 29),(R Z5615 u96 96),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6900,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3579⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5169 u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u1 Z1672 1),(R Z5776 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2769 u125 125),Z7107,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3830⟩,⟨⟨(R Z808 u96 96),(R Z5292 u114 114),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6302,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R (R Z7316 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4262 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4904 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z5411 u90 90),Z1129,Z1129⟩,⟨Z2325,Z6778,Z2325,Z2325⟩,⟨Z3415,(R (R Z7663 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z392 1),(R Z5068 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1366 u28 28),(R Z5631 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2544 121),Z6931,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3672⟩,⟨⟨Z657,(R (R Z5202 u90 90) u114 114),Z657,Z657⟩,⟨Z1718,(R Z5817 u114 114),Z1718,Z1718⟩,⟨Z2842,Z7162,Z2842,Z2842⟩,Z3868⟩,⟨⟨Z875,(R (R Z5321 u90 90) u114 114),Z875,Z875⟩,⟨(R u36 Z2042 36),Z6490,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3033 57),(R (R Z7373 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z4941 u90 90) u102 102),Z267,Z267⟩,⟨(R u71 Z1169 71),(R Z5441 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2386 126),Z6818,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,(R Z7742 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z459,(R (R Z5087 u84 84) u90 90),Z459,Z459⟩,⟨(R u93 Z1487 93),(R Z5647 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2637 u52 52),(R (R Z6988 u44 44) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3739⟩,⟨⟨(R Z703 u94 94),(R Z5238 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1770 36),Z5869,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2874 u103 103),Z7222,(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R Z4079 u102 102)⟩,⟨⟨Z938,(R (R Z5351 u90 90) u96 96),Z938,Z938⟩,⟨(R u121 Z2112 121),(R (R Z6658 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7457 u44 44) u108 108),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4355⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28296 ok28296)
