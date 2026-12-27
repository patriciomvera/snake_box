import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33581 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704903854850076) (lf 90117) (lf 90117)) (node (lf 1564843) (lf 1080958476085837868) (lf 1564843) (lf 1564843)) (node (lf 136903762043081) (lf 13690945612) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056427) (lf 7010456379322219577356) (lf 2056427) (lf 2056427))) (node (node (lf 918828892453707908) (lf 8412670146501176623132) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2039993) (lf 8412679167994082541622) (lf 2039993) (lf 2039993)) (node (lf 6913040483) (lf 1053965465221333082) (lf 6913040483) (lf 6913040483)) (node (lf 3490077) (lf 8781442895090918227990) (lf 3490077) (lf 3490077))) (node (node (lf 14563860629) (lf 136347495383080) (lf 14563860629) (lf 14563860629)) (node (lf 112713432342661) (lf 15033172026) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 1130485979237498892) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 130854232637472) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 900819992575393836) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 136352327729216) (lf 6375989319) (lf 6375989319)) (node (lf 7584210993) (lf 1130514568553513002) (lf 7584210993) (lf 7584210993)) (node (lf 3391869) (lf 1044946176573243466) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1335443) (lf 8412535038512355262492) (lf 1335443) (lf 1335443)) (node (lf 16174686381) (lf 131952938975276) (lf 16174686381) (lf 16174686381)) (node (lf 50033349713947) (lf 136353133035596) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018097) (lf 999900281742016524) (lf 17249018097) (lf 17249018097))) (node (node (lf 1543675923) (lf 8412724189696705167388) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244511) (lf 128655075131446) (lf 35738356244511) (lf 35738356244511)) (node (lf 59930162520133) (lf 8634112177562782056544) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522857) (lf 8560262110191096102934) (lf 3522857) (lf 3522857))) (node (node (lf 50031738724379) (lf 136352864600104) (lf 50031738724379) (lf 50031738724379)) (node (lf 119310502109321) (lf 1026930679088971840) (lf 119310502109321) (lf 119310502109321)) (node (lf 58830516477995) (lf 1130507970007253012) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359067) (lf 101166210400294) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 1035922479140782124) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 1117009269243183188) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 138004682702958) (lf 974931) (lf 974931)) (node (lf 11543085063) (lf 8560289153779092930622) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1155205) (lf 7822284264148849655836) (lf 1155205) (lf 1155205)) (node (lf 34638307680295) (lf 7896071254737473241142) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305037) (lf 8486529211176512684116) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 855765297221861396) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 94561892663336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624272048) (lf 125357748158522) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808365607) (lf 128658296356966) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522871) (lf 8781415875692177211418) (lf 3522871) (lf 3522871))) (node (node (lf 15944730714125) (lf 1053958868151468072) (lf 15944730714125) (lf 15944730714125)) (node (lf 13691871426) (lf 8412670166292385923136) (lf 13691871426) (lf 13691871426)) (node (lf 7584194637) (lf 1130496975293464602) (lf 7584194637) (lf 7584194637)) (node (lf 3506533) (lf 8560262121186212380714) (lf 3506533) (lf 3506533))) (node (node (lf 1333122667527872520) (lf 105564659515436) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 990910679573217476) (lf 1035953272043389028) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1728691) (lf 1130534363252768862) (lf 1728691) (lf 1728691)) (lf 14362001419))) (node (node (node (lf 106507) (lf 1053952274437324828) (lf 106507) (lf 106507)) (node (lf 135802505322647) (lf 13423263798) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827030) (lf 8412724221582542372950) (lf 1827030) (lf 1827030)) (node (lf 3260687) (lf 8781343815899115896854) (lf 3260687) (lf 3260687))) (node (node (lf 10537312389) (lf 1008906378532012072) (lf 10537312389) (lf 10537312389)) (node (lf 1017928978064244931) (lf 1035944469373550650) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1908841) (lf 137997836353544) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 1071941381092065306) (lf 3178821) (lf 3178821))) (node (node (lf 2214846487) (lf 1035953265466703912) (lf 2214846487) (lf 2214846487)) (node (lf 121509793849485) (lf 8412724209487914467392) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 138003608223776) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 8560262124484747264048) (lf 3457393) (lf 3457393))) (node (node (lf 11068532865974057410602) (lf 9150503889449974857772) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1108004270019068054) (lf 8265096220299510841420) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577650871) (lf 5682263784414951669772) (lf 16577650871) (lf 16577650871)) (lf 109961632088092)))) (node (node (node (node (lf 155655) (lf 8633850931400998748188) (lf 155655) (lf 155655)) (node (lf 1958079) (lf 8855446056262632734764) (lf 1958079) (lf 1958079)) (node (lf 15101272277) (lf 123158993305676) (lf 15101272277) (lf 15101272277)) (node (lf 958525) (lf 909804095509102604) (lf 958525) (lf 958525))) (node (node (lf 9961593097067841011718) (lf 116558702215196) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 34638576050203) (lf 1026920777310224438) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772459235) (lf 1053968763756265562) (lf 15772459235) (lf 15772459235)) (node (lf 3244321) (lf 1071957876451164182) (lf 3244321) (lf 3244321))) (node (node (lf 12416360585) (lf 963875879145439272) (lf 12416360585) (lf 12416360585)) (node (lf 125908377247941) (lf 1053968763756265530) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803273) (lf 765688910721662988) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260753) (lf 1071964470836232224) (lf 3260753) (lf 3260753))) (node (node (lf 1368227) (lf 8264961094718503436332) (lf 1368227) (lf 1368227)) (node (lf 7584096333) (lf 1008918480139583564) (lf 7584096333) (lf 7584096333)) (node (lf 132507192107241) (lf 101166881923120) (lf 132507192107241) (lf 132507192107241)) (node (lf 3506557) (lf 1044957171689521246) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1089541) (lf 918820090991296540) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 918834384642457654) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 8855401042256591503444) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 999876089399001100) (lf 17248952513) (lf 17248952513))) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (node (lf 1432179870104207390) (lf 918839882200645690) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 13134604257418382426180) (lf 9150666047623862812768) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309867) (lf 792718200034033690) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897477251082) (lf 1008918473160097832) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 118760746287240) (lf 13423345728) (lf 118760746287240) (lf 118760746287240)) (node (lf 131407411765419) (lf 1130494776001740822) (lf 131407411765419) (lf 131407411765419)) (node (lf 3490139) (lf 1044936279760633894) (lf 3490139) (lf 3490139))) (node (node (lf 10847144904496058220550) (lf 11543199788) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14430134419) (lf 1080981571735781462) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 1130525565012131902) (lf 811091) (lf 811091)) (node (lf 1080963973643681803) (lf 972888576092618822) (lf 1080963973643681803) (lf 1080963973643681803)))) (node (node (node (lf 1613957) (lf 8412580074508629049372) (lf 1613957) (lf 1613957)) (node (lf 65424633159703) (lf 8633941017687197483062) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832738461) (lf 125358553464916) (lf 14832738461) (lf 14832738461)) (node (lf 3227913) (lf 828759098391920660) (lf 3227913) (lf 3227913))) (node (node (lf 10182981046450943836164) (lf 1026915279751708712) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140750441873584) (lf 1638458) (lf 140750441873584) (lf 140750441873584)) (node (lf 108203214755541699262988326) (lf 131957099724906) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506491) (lf 855785094605422618) (lf 3506491) (lf 3506491))) (node (node (lf 51129505521677) (lf 1008923970718318632) (lf 51129505521677) (lf 51129505521677)) (node (lf 15705137346) (lf 116561118134336) (lf 15705137346) (lf 15705137346)) (node (lf 7315497005) (lf 1130511268944838682) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 101166881488944) (lf 3359083) (lf 3359083))) (node (node (lf 10994736873683535806474) (lf 1053952275511066668) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 990910679573102740) (lf 15302459492) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958549) (lf 828747002958528520) (lf 958549) (lf 958549)) (lf 15033171979))) (node (node (node (lf 1155085) (lf 7822338307344378200092) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 8412634131997808754742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338081) (lf 123159664394326) (lf 6510338081) (lf 6510338081)) (node (lf 3195157) (lf 999881586956828694) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 1080963973643681832) (lf 1237015) (lf 1237015)) (node (lf 55531042021381) (lf 117653784674362) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642343) (lf 138001058430984) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 101166210138144) (lf 3342661) (lf 3342661))) (node (node (lf 4228112411) (lf 15301640232) (lf 4228112411) (lf 4228112411)) (node (lf 990904631520952460) (lf 123158187999296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503521126143666995278) (lf 101166210785318) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3506547) (lf 909831590682116158) (lf 3506547) (lf 3506547))) (node (node (lf 11068532865974057410572) (lf 8265096202707324796972) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 66526426882133) (lf 8855392030659290234956) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583256) (lf 6493920523659648335884) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1008892084880736284)))) (node (node (node (node (lf 548875) (lf 819740897981153308) (lf 548875) (lf 548875)) (node (lf 62126769446957) (lf 9150611975841031946284) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272265) (lf 125358016593996) (lf 15101272265) (lf 15101272265)) (node (lf 14020074998952721350716) (lf 8191102043237306908684) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 139277) (lf 8634040082585348653084) (lf 139277) (lf 139277)) (node (lf 4362575931) (lf 8855446061760190873654) (lf 4362575931) (lf 4362575931)) (node (lf 15504007363) (lf 15704342618) (lf 15504007363) (lf 15504007363)) (node (lf 3162407) (lf 8781505945485701529622) (lf 3162407) (lf 3162407))) (node (node (lf 101165137297544) (lf 1053947873035026472) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412634141899923931268) (lf 15704342586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664621465800) (lf 1130514566540247052) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424597) (lf 972888576092618784) (lf 3424597) (lf 3424597))) (node (node (lf 1417379) (lf 100067101294636) (lf 1417379) (lf 1417379)) (node (lf 1513271053890732048) (lf 1117004871196672076) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 1153054011731837160) (lf 138000521019440) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3892641803) (lf 972881979022819390) (lf 3892641803) (lf 3892641803)))) (node (node (node (lf 1409392645) (lf 1008892084880883740) (lf 1409392645) (lf 1409392645)) (node (lf 1466515) (lf 1026920777309962294) (lf 1466515) (lf 1466515)) (node (lf 6241869853) (lf 1053958868151517268) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 8560262104693537964044) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 8634112140179386712092) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 1008911876090232890) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 9150621013826612281444) (lf 15638241477) (lf 15638241477)) (node (lf 3457325) (lf 972862187813208090) (lf 3457325) (lf 3457325))) (node (node (lf 1278107) (lf 1080976068271767592) (lf 1278107) (lf 1278107)) (node (lf 1663051) (lf 8412634137495366893632) (lf 1663051) (lf 1663051)) (node (lf 9224435015574619766954) (lf 1130507970141470742) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3342687) (lf 855785095679164458) (lf 3342687) (lf 3342687))) (node (node (lf 15503646887) (lf 7896071249239915102252) (lf 15503646887) (lf 15503646887)) (node (lf 51133264076869) (lf 125357748158554) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 1130525565414785092) (lf 2023651) (lf 2023651)) (node (lf 475143) (lf 1071975465952673862) (lf 475143) (lf 475143)))) (node (node (node (lf 581639) (lf 9150449837458353291292) (lf 581639) (lf 581639)) (node (lf 93696104730988573316399126) (lf 954873084379824182) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690034767) (lf 8855491114249139077204) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 1071957876316946452) (lf 3178765) (lf 3178765))) (node (node (lf 10537312403) (lf 1116987273641295912) (lf 10537312403) (lf 10537312403)) (node (lf 5033746499) (lf 1026932871938015290) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 138001460928574) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309887) (lf 1044936278955327514) (lf 3309887) (lf 3309887))) (node (node (lf 86322065875085) (lf 1080981565829988392) (lf 86322065875085) (lf 86322065875085)) (node (lf 5167996941) (lf 8855401031261475225664) (lf 5167996941) (lf 5167996941)) (node (lf 15906726093) (lf 1130531060154433562) (lf 15906726093) (lf 15906726093)) (node (lf 3195245) (lf 1071957878195994672) (lf 3195245) (lf 3195245))) (node (node (lf 128654404575394) (lf 7822338316140471222316) (lf 128654404575394) (lf 128654404575394)) (node (lf 52232775720983) (lf 1080992566852059242) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 909828288926007304) (lf 8121147447) (lf 8121147447)) (lf 15301640203))) (node (node (node (lf 81000834017446539126980612) (lf 8412634117704157593628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953526455) (lf 7896161326730020814902) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738600517664) (lf 8855473100950141190230) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227927) (lf 8560054944608236683286) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546408279781031942) (lf 13422247976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 112713432342723) (lf 14362001466) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454227497) (lf 1130514566271811592) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260743) (lf 972874282441244704) (lf 3260743) (lf 3260743))) (node (node (lf 6375858207) (lf 15435874344) (lf 6375858207) (lf 6375858207)) (node (lf 1062970472097415308) (lf 125357211287616) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192090855) (lf 137999849930790) (lf 132507192090855) (lf 132507192090855)) (node (lf 3424633) (lf 1071961177267748926) (lf 3424633) (lf 3424633))) (node (node (lf 11879686285) (lf 116559775957036) (lf 11879686285) (lf 11879686285)) (node (lf 1549304248956297302) (lf 8412679180088710447180) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410315186360) (lf 666609715362562060) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 10469310492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822239228152575868956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11216124826914660876304) (lf 126455380754476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52233044189211) (lf 8855491109851092566092) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105581) (lf 8191120057635816423436) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 1026906483659063324) (lf 3288604689) (lf 3288604689)) (node (lf 4362575901) (lf 125356540198966) (lf 4362575901) (lf 4362575901)) (node (lf 8634112179769926238370) (lf 8634103170363527299168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309863) (lf 1071939182068809750) (lf 3309863) (lf 3309863))) (node (node (lf 118759605059720) (lf 112163608428584) (lf 118759605059720) (lf 118759605059720)) (node (lf 12027736546106338197510) (lf 954873085050912832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930565173291) (lf 137998641659924) (lf 59930565173291) (lf 59930565173291)) (node (lf 3178841) (lf 8560054953404329705510) (lf 3178841) (lf 3178841))) (node (node (lf 1876141) (lf 954857684640153644) (lf 1876141) (lf 1876141)) (node (lf 6107603027) (lf 1008922878186094676) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731804336) (lf 1130534360165761072) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 327691) (lf 7969903271426765963326) (lf 327691) (lf 327691)))) (node (node (node (lf 10000343173) (lf 1116978477548388380) (lf 10000343173) (lf 10000343173)) (node (lf 1466517) (lf 12214288438) (lf 1466517) (lf 1466517)) (node (lf 6241820749) (lf 8486511196778003169364) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 828747003763834900) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 128653330300956) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047702560) (lf 1080969471201902650) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 61029942616135) (lf 9150666049822886068324) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 828755800259641370) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 116554273030184) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291179273090748661770) (lf 9150503900445091135552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 1130525562327777302) (lf 7315742821) (lf 7315742821)) (node (lf 3375461) (lf 7969849217236121141290) (lf 3375461) (lf 3375461))) (node (node (lf 57727112241161) (lf 8486367059599694495788) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726246480931749908) (lf 1638490) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 138004682096710) (lf 2056403) (lf 2056403)) (node (lf 1638411) (lf 8560262138778398425162) (lf 1638411) (lf 1638411)))) (node (node (node (lf 9740061023700435124228) (lf 963880281889751068) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015642841239) (lf 1026930678417883190) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034212566) (lf 136353669906516) (lf 15034212566) (lf 15034212566)) (node (lf 3326221) (lf 7010456384819777716246) (lf 3326221) (lf 3326221))) (node (node (lf 14295474325) (lf 918834384642424872) (lf 14295474325) (lf 14295474325)) (node (lf 14161584323) (lf 963886874261880890) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 1130480481410842632) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440961) (lf 8560145018799807512602) (lf 3440961) (lf 3440961))) (node (node (lf 120956816408716) (lf 1035951066443415592) (lf 120956816408716) (lf 120956816408716)) (node (lf 7315496973) (lf 1026926274868363328) (lf 7315496973) (lf 7315496973)) (node (lf 16175177901) (lf 138000520839200) (lf 16175177901) (lf 16175177901)) (node (lf 3309935) (lf 999895880608301104) (lf 3309935) (lf 3309935))) (node (node (lf 59926672416811) (lf 8412634126500250615852) (lf 59926672416811) (lf 59926672416811)) (node (lf 122610110881943) (lf 16107765872) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 1071957875511640072) (lf 16712130775) (lf 16712130775)) (lf 16643981323))) (node (node (node (lf 94568470126724) (lf 9150503880653881835548) (lf 94568470126724) (lf 94568470126724)) (node (lf 136902151184567) (lf 8486457137089800208438) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589668572) (lf 9150666042126304673878) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195163) (lf 792716002487304214) (lf 3195163) (lf 3195163))) (node (node (lf 118209782145171) (lf 6040272936) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311491) (lf 737338) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 1130534357481406472) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244363) (lf 12348604448) (lf 3244363) (lf 3244363))) (node (node (lf 10625612834976808796176) (lf 16107044904) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 909391) (lf 8855491103254022799424) (lf 909391) (lf 909391)) (node (lf 131957436268774) (lf 1130534359494672422) (lf 131957436268774) (lf 131957436268774)) (node (lf 3539321) (lf 118759604551750) (lf 3539321) (lf 3539321))) (node (node (lf 1450151) (lf 8855401020266358947884) (lf 1450151) (lf 1450151)) (node (lf 14564384981) (lf 1008918473160212556) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 8559955859918876213260) (lf 2056315) (lf 2056315)) (lf 900814493943431196))))) (node (node (node (node (node (lf 155653) (lf 8264916049926136627228) (lf 155653) (lf 155653)) (node (lf 1958059) (lf 11543461932) (lf 1958059) (lf 1958059)) (node (lf 14564384969) (lf 8412724216084984234060) (lf 14564384969) (lf 14564384969)) (node (lf 1007725) (lf 7969687071156861091852) (lf 1007725) (lf 1007725))) (node (node (lf 253969) (lf 8486457122796149047324) (lf 253969) (lf 253969)) (node (lf 34638710399019) (lf 8855401025763917086774) (lf 34638710399019) (lf 34638710399019)) (node (lf 7181475939) (lf 15033172058) (lf 7181475939) (lf 7181475939)) (node (lf 3522845) (lf 855785094336987158) (lf 3522845) (lf 3522845))) (node (node (lf 12416376969) (lf 475176) (lf 12416376969) (lf 12416376969)) (node (lf 125908377215173) (lf 1053967664244621370) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803301) (lf 1130488178260787212) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178833) (lf 972881979022753824) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 7527091331768779194412) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 954875284611039308) (lf 7449731143) (lf 7449731143)) (node (lf 7584194609) (lf 1130525563669954602) (lf 7584194609) (lf 7584194609)) (node (lf 3416479) (lf 999917876880851032) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (node (lf 16174817457) (lf 136350985551916) (lf 16174817457) (lf 16174817457)) (node (lf 104576584825608357357961290) (lf 8265105231896812109908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018081) (lf 1044936278015803404) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 8486511165991677591580) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211743) (lf 131953610063926) (lf 35738356211743) (lf 35738356211743)) (node (lf 59930430971973) (lf 8855473106447699329120) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162411) (lf 8781623039076013375510) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 1638440) (lf 50031738740763) (lf 50031738740763)) (node (lf 128106595131529) (lf 1053952276853243968) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261609034) (lf 1130514567077117972) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391835) (lf 909828290939273254) (lf 3391835) (lf 3391835))) (node (node (lf 56628540153895) (lf 1053936877918699564) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 14228717652) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 138001460543550) (lf 974899) (lf 974899)) (node (lf 11543085067) (lf 1071964470836248644) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 13221601413) (lf 7896071240443822080028) (lf 13221601413) (lf 13221601413)) (node (lf 30239992635415) (lf 8265006136212335362102) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 8634103163766457532500) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 972858889278324756) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 864785690750451752) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119024) (lf 126457259802682) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 65428391780391) (lf 9150666050922397696102) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359035) (lf 828759098794573850) (lf 3359035) (lf 3359035))) (node (node (lf 33537051025429) (lf 1080980466318344232) (lf 33537051025429) (lf 33537051025429)) (node (lf 128656552321218) (lf 8486457142587358347328) (lf 128656552321218) (lf 128656552321218)) (node (lf 7584194605) (lf 1130500273828397082) (lf 7584194605) (lf 7584194605)) (node (lf 3539301) (lf 8781623050071129653290) (lf 3539301) (lf 3539301))) (node (node (lf 1400875) (lf 918844286689706028) (lf 1400875) (lf 1400875)) (node (lf 990910679573217428) (lf 1053967670552903780) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1126035161941164210) (lf 5460866824533992112136) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 131948912263179))) (node (node (node (lf 221195) (lf 1080973872201596956) (lf 221195) (lf 221195)) (node (lf 135801968320663) (lf 7822338321638029361206) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 8486511197877514797142) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 101165136347158) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670533) (lf 1026920777309929512) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 1053958868151468090) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 1130494775062216712) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 8191327230915257237530) (lf 3195205) (lf 3195205))) (node (node (lf 4228128799) (lf 1053967664244621352) (lf 4228128799) (lf 4228128799)) (node (lf 130305886871693) (lf 8486511185782886891584) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929895) (lf 138004682096672) (lf 62129856929895) (lf 62129856929895)) (node (lf 3482023) (lf 8781623053369664536624) (lf 3482023) (lf 3482023))) (node (node (lf 11068532859376786292748) (lf 112161729380396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1108007568553951382) (lf 8412670172889455689804) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 666609712812425228) (lf 2039929) (lf 2039929)) (lf 918820090991149084)))) (node (node (node (node (lf 286727) (lf 8855211860285916020764) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 14564368585) (lf 8634103159368411021388) (lf 14564368585) (lf 14564368585)) (node (lf 893021) (lf 972854491231813644) (lf 893021) (lf 893021))) (node (node (lf 1140957193) (lf 963856088204754972) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550665770) (lf 12214550582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15369789635) (lf 15435874394) (lf 15369789635) (lf 15369789635)) (node (lf 3277089) (lf 7969849206241004863510) (lf 3277089) (lf 3277089))) (node (node (lf 14563844233) (lf 1008911876090232872) (lf 14563844233) (lf 14563844233)) (node (lf 117111747289221) (lf 1080990361923141690) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621465828) (lf 1130496974353940492) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293521) (lf 118753161953312) (lf 3293521) (lf 3293521))) (node (node (lf 1400995) (lf 8412535047308448284716) (lf 1400995) (lf 1400995)) (node (lf 1513262256589733904) (lf 1026932878649098316) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 141303419363561) (lf 138001058758704) (lf 141303419363561) (lf 141303419363561)) (node (lf 3539325) (lf 1071978769453793374) (lf 3539325) (lf 3539325)))) (node (node (node (lf 872488965) (lf 954848888547131420) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 954863182198292534) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 117661971955796) (lf 6510321755) (lf 6510321755)) (node (lf 17248821441) (lf 1071933684510670860) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570224147) (lf 8634103132980131954716) (lf 5570224147) (lf 5570224147)) (node (lf 1432179320012849182) (lf 954868679756480570) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 13134604257418583777348) (lf 131956428636256) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3326251) (lf 101165404782618) (lf 3326251) (lf 3326251))) (node (node (lf 85232590957989897410068490) (lf 1026932871938015272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127556839309448) (lf 7822338327135587500096) (lf 127556839309448) (lf 127556839309448)) (node (lf 129207851638955) (lf 1130496975025029142) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539291) (lf 1071957877524906022) (lf 3539291) (lf 3539291))) (node (node (lf 10847144912192706764806) (lf 900825490133614636) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 963886882651390098) (lf 1117010368754810966) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 679987) (lf 1130531062570352702) (lf 679987) (lf 679987)) (node (lf 12214255623) (lf 1044946171204288582) (lf 12214255623) (lf 12214255623)))) (node (node (node (lf 73735) (lf 8486367050803601473564) (lf 73735) (lf 73735)) (node (lf 11437512784544503578662) (lf 8855301946572114755638) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008927826794610844) (lf 8634112170965712289876) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260681) (lf 7010555462912068419604) (lf 3260681) (lf 3260681))) (node (node (lf 10537312403) (lf 1035922479140667432) (lf 10537312403) (lf 10537312403)) (node (lf 1597507) (lf 954875276826345530) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 136355146301546) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522875) (lf 882806692369694746) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663781805736280084) (lf 1026938369496236072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 137999044624410) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391851) (lf 972878686393663536) (lf 3391851) (lf 3391851))) (node (node (lf 10994736881380117200906) (lf 1080973873275338796) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 1080990367828803686) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 828753600028393480) (lf 2023543) (lf 2023543)) (lf 1080989262411497479))) (node (node (node (lf 42334217805837) (lf 7896125283639350624284) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076626847213796245654) (lf 8486421108292781178934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332555800609) (lf 8855464093750886432854) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227925) (lf 1044917583901622294) (lf 3227925) (lf 3227925))) (node (node (lf 10256632915856606773254) (lf 1116992771199516712) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11953868503918561476612) (lf 1008923970718318650) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129454243881) (lf 1130507969201946632) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162439) (lf 101166881308704) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 1053968763756265512) (lf 6375596059) (lf 6375596059)) (node (lf 1062962225558880396) (lf 8486529200181396406336) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1648379043718709326) (lf 101166210834470) (lf 1648379043718709326) (lf 1648379043718709326)) (node (lf 3252619) (lf 972881985465417790) (lf 3252619) (lf 3252619))) (node (node (lf 11879686315) (lf 8412670155297269645356) (lf 11879686315) (lf 11879686315)) (node (lf 66526963769431) (lf 116561923440716) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988130267224) (lf 828743704692031500) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1035913683047612444)))) (node (node (node (node (lf 286739) (lf 7084369465202851627036) (lf 286739) (lf 286739)) (node (lf 35737416572945) (lf 125355869110316) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711950553) (lf 8634112166567665778764) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 8560036924712169029644) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 8855401011470265925660) (lf 2214731785) (lf 2214731785)) (node (lf 4094124077) (lf 123157516910646) (lf 4094124077) (lf 4094124077)) (node (lf 15504007331) (lf 16107044954) (lf 15504007331) (lf 15504007331)) (node (lf 3211559) (lf 8781532967083465801750) (lf 3211559) (lf 3211559))) (node (node (lf 118757323341960) (lf 1080969471201902632) (lf 118757323341960) (lf 118757323341960)) (node (lf 8412670170696942895236) (lf 16107044922) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117024664621449416) (lf 1130525561656688652) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490133) (lf 1044953867785797664) (lf 3490133) (lf 3490133))) (node (node (lf 15369347235) (lf 864785690750566444) (lf 15369347235) (lf 15369347235)) (node (lf 1513271053890715664) (lf 13691846732) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 9445818464107210014896) (lf 1130514568956166192) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 116553870016523) (lf 999903577189695550) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 4630618117) (lf 1026906483658801180) (lf 4630618117) (lf 4630618117)) (node (lf 12282388643) (lf 1035927976698921014) (lf 12282388643) (lf 12282388643)) (node (lf 6510321749) (lf 1080980466318393428) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 8781623033578455236620) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 8855473069064303984668) (lf 12013707411) (lf 12013707411)) (node (lf 35738356260897) (lf 1026926274868150330) (lf 35738356260897) (lf 35738356260897)) (node (lf 15906676933) (lf 126459138850916) (lf 15906676933) (lf 15906676933)) (node (lf 3522861) (lf 999883785980084250) (lf 3522861) (lf 3522861))) (node (node (lf 10470252690) (lf 1117004865827602472) (lf 10470252690) (lf 10470252690)) (node (lf 58829979623499) (lf 8486421113790339317824) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444022773874507946) (lf 137998776188950) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3440993) (lf 101166478835754) (lf 3440993) (lf 3440993))) (node (node (lf 126456052375714) (lf 864785692495446060) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933972254741) (lf 128656283091034) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 1130534361507938372) (lf 2023635) (lf 2023635)) (node (lf 475147) (lf 1071978764487606342) (lf 475147) (lf 475147)))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 963880283634581558) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001999) (lf 128657088397396) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 7969849205141493235732) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670547) (lf 11543085096) (lf 117108525670547) (lf 117108525670547)) (node (lf 5570617411) (lf 1035940071326974010) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941351) (lf 16845283398) (lf 135805726941351) (lf 135805726941351)) (node (lf 3350935) (lf 1071957876719599642) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 14362001448) (lf 121506572230797) (lf 121506572230797)) (node (lf 42336231399437) (lf 9150548936441364922432) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 1130534358689366042) (lf 15906726061) (lf 15906726061)) (node (lf 3162479) (lf 7231979457584931782704) (lf 3162479) (lf 3162479))) (node (node (lf 1417261) (lf 7896125292435443646508) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 1117021363871088746) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 972878683709308936) (lf 7986798679) (lf 7986798679)) (lf 15435874315))) (node (node (node (lf 112710479093893) (lf 8486421093999130017820) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515703) (lf 954863182601158710) (lf 1515703) (lf 1515703)) (node (lf 141302345490649) (lf 126458199326806) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277079) (lf 828759098526138390) (lf 3277079) (lf 3277079))) (node (node (lf 12282159251) (lf 112155286781992) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853827) (lf 123151745499194) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738601) (lf 1130522262853320712) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293511) (lf 999895880608120864) (lf 3293511) (lf 3293511))) (node (node (lf 35736342749213) (lf 1080992560946429992) (lf 35736342749213) (lf 35736342749213)) (node (lf 647243) (lf 8634112159970596012096) (lf 647243) (lf 647243)) (node (lf 16175194347) (lf 1130514568285077542) (lf 16175194347) (lf 16175194347)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251))) (node (node (lf 15906218125) (lf 8265105209906579554348) (lf 15906218125) (lf 15906218125)) (node (lf 1549304248956297300) (lf 8634040108973627719756) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1153058410315055288) (lf 7453151215494289850380) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 6715389547731715719196)))) (node (node (node (node (lf 1204357) (lf 7896026204447548293148) (lf 1204357) (lf 1204357)) (node (lf 11216124835161333661712) (lf 8855491092258906521644) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 51133398212635) (lf 128656551526476) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105565) (lf 855785093665898508) (lf 2105565) (lf 2105565))) (node (node (lf 270353) (lf 1053928081825939484) (lf 270353) (lf 270353)) (node (lf 4094009373) (lf 8855473083357955145782) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 8855464099248444571744) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 7969903249436533407766) (lf 3326247) (lf 3326247))) (node (node (lf 118759605043336) (lf 125357748158504) (lf 118759605043336) (lf 118759605043336)) (node (lf 12027736550504854511622) (lf 963880284305670208) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 59930564976683) (lf 1130494775867523092) (lf 59930564976683) (lf 59930564976683)) (node (lf 3227993) (lf 828759099599880230) (lf 3227993) (lf 3227993))) (node (node (lf 15369347205) (lf 94564040261676) (lf 15369347205) (lf 15369347205)) (node (lf 5704933395) (lf 1026937276695609428) (lf 5704933395) (lf 5704933395)) (node (lf 1153054011597586608) (lf 138001461477438) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 819749693805658119) (lf 8191327250706466537534) (lf 819749693805658119) (lf 819749693805658119)))) (node (node (node (lf 1122437) (lf 10469457948) (lf 1122437) (lf 1122437)) (node (lf 1515669) (lf 900825490804703286) (lf 1515669) (lf 1515669)) (node (lf 6241820701) (lf 8634085149367948017748) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 7010456383720266088468) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 131951865233436) (lf 14161207443) (lf 14161207443)) (node (lf 1441187618913386528) (lf 1116998268757737530) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 61029942616103) (lf 131956697071716) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359031) (lf 765696603746287642) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 1008922871206674472) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385788735498) (lf 112163071557696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 1130534358420930582) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 972870983906541610) (lf 3391845) (lf 3391845))) (node (node (lf 57727649128457) (lf 8633941012189639344172) (lf 57727649128457) (lf 57727649128457)) (node (lf 102762974726248130400518164) (lf 1053965471529648224) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056371) (lf 1130522267282505802) (lf 2056371) (lf 2056371)) (node (lf 13690830859) (lf 8781623067663315697738) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 1188972292932182022) (lf 109961632497692) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 100617327796375) (lf 1053952276182155318) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034212566) (lf 1026938369496268886) (lf 15034212566) (lf 15034212566)) (node (lf 3162383) (lf 7969687076654419230742) (lf 3162383) (lf 3162383))) (node (node (lf 1220741) (lf 954863182198259752) (lf 1220741) (lf 1220741)) (node (lf 15235326147) (lf 116554273030202) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963174) (lf 1130484879457419272) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3473729) (lf 972862187813519386) (lf 3473729) (lf 3473729))) (node (node (lf 990878240020267148) (lf 1053965465221333032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 100344827939107644646129676) (lf 1035933474257322048) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 138001460477984) (lf 15906676941) (lf 15906676941)) (node (lf 3342703) (lf 1044931877553094704) (lf 3342703) (lf 3342703))) (node (node (lf 33538124898317) (lf 8486421102795223040044) (lf 33538124898317) (lf 33538124898317)) (node (lf 122609976631447) (lf 16644636792) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130743) (lf 8560145008904202862600) (lf 16712130743) (lf 16712130743)) (lf 774704900767809564))) (node (node (node (lf 112160656171140) (lf 112160655638556) (lf 112160656171140) (lf 112160656171140)) (node (lf 16711622839) (lf 8855392018564662329398) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668568) (lf 131955757547606) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244315) (lf 7969786155846221561878) (lf 3244315) (lf 3244315))) (node (node (lf 117659959222418) (lf 125351036928040) (lf 117659959222418) (lf 117659959222418)) (node (lf 125908377182403) (lf 1026943867054456890) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608659657) (lf 666609718516678668) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375437) (lf 118759604551712) (lf 3375437) (lf 3375437))) (node (node (lf 10625756950164884652048) (lf 16643981352) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5302214727) (lf 128655746220096) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 1130500274902138922) (lf 1974385) (lf 1974385)) (node (lf 3187075) (lf 127555697705030) (lf 3187075) (lf 3187075))) (node (node (lf 1564849) (lf 117659287601196) (lf 1564849) (lf 1564849)) (node (lf 123709622509769) (lf 1026932871938129996) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007723) (lf 8781316788803793485836) (lf 1007723) (lf 1007723)) (lf 7527046286976412385308))))) (node (node (node (node (node (lf 286725) (lf 8412490002516081475612) (lf 286725) (lf 286725)) (node (lf 1564839) (lf 8412724198492798189612) (lf 1564839) (lf 1564839)) (node (lf 16711885015) (lf 8634085144969901506636) (lf 16711885015) (lf 16711885015)) (node (lf 1007709) (lf 101164465258508) (lf 1007709) (lf 1007709))) (node (node (lf 647185) (lf 8634031075386093895708) (lf 647185) (lf 647185)) (node (lf 34638710399003) (lf 117659958689846) (lf 34638710399003) (lf 34638710399003)) (node (lf 7181492323) (lf 1053967664244621402) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 101165136658454) (lf 3178785) (lf 3178785))) (node (node (lf 14563860617) (lf 918839882200645672) (lf 14563860617) (lf 14563860617)) (node (lf 117111478853765) (lf 1080989262411497530) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789388489) (lf 137998104789004) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211601) (lf 999903577189629984) (lf 3211601) (lf 3211601))) (node (node (lf 3422871587) (lf 7822239236948668891180) (lf 3422871587) (lf 3422871587)) (node (lf 7449862223) (lf 963882483865796684) (lf 7449862223) (lf 7449862223)) (node (lf 7584161841) (lf 1130534359763107882) (lf 7584161841) (lf 7584161841)) (node (lf 3441021) (lf 1044953873154637912) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597603) (lf 864776894657544220) (lf 1597603) (lf 1597603)) (node (lf 132504104607917) (lf 864791188308705334) (lf 132504104607917) (lf 132504104607917)) (node (lf 104576584825608357357961242) (lf 8412679184486756958292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018049) (lf 7453340366678639755276) (lf 17249018049) (lf 17249018049))) (node (node (lf 3422724115) (lf 8634085118581622439964) (lf 3422724115) (lf 3422724115)) (node (lf 11732417495893935570974) (lf 136351656640566) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 107598678076773038304280644) (lf 126458870415456) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195179) (lf 8781650060673777647638) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 954875276826345512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 128107668906121) (lf 1080973874617516096) (lf 128107668906121) (lf 128107668906121)) (node (lf 109412288176133265261609002) (lf 1130488178931875862) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440987) (lf 972878685722574886) (lf 3440987) (lf 3440987))) (node (node (lf 56628540137507) (lf 1080958476085575724) (lf 56628540137507) (lf 56628540137507)) (node (lf 14295916691) (lf 1008923977697722454) (lf 14295916691) (lf 14295916691)) (node (lf 1007715) (lf 1130514569895690302) (lf 1007715) (lf 1007715)) (node (lf 109963377033223) (lf 8560262135479863541828) (lf 109963377033223) (lf 109963377033223)))) (node (node (node (lf 1220741) (lf 864776896402423836) (lf 1220741) (lf 1220741)) (node (lf 34638307581975) (lf 8412580088802280210486) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 8855464092651374805076) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761))) (node (node (lf 46731190509573) (lf 918828887084204072) (lf 46731190509573) (lf 46731190509573)) (node (lf 140750441922744) (lf 131954818023482) (lf 140750441922744) (lf 140750441922744)) (node (lf 61029808136231) (lf 131956831289446) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 792718201510559770) (lf 3391803) (lf 3391803))) (node (node (lf 18143888187405) (lf 1117009263874179112) (lf 18143888187405) (lf 18143888187405)) (node (lf 15705145547) (lf 8634031095177303195712) (lf 15705145547) (lf 15705145547)) (node (lf 7315693645) (lf 138001058578458) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 855785096081817648) (lf 3359079) (lf 3359079))) (node (node (lf 58827831877675) (lf 1026930677746794540) (lf 58827831877675) (lf 58827831877675)) (node (lf 972894631594852500) (lf 1080989268317175908) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 991349) (lf 7969660047360073564168) (lf 991349) (lf 991349)) (lf 737287))) (node (node (node (lf 352267) (lf 1117002669220626460) (lf 352267) (lf 352267)) (node (lf 7010591510958326464662) (lf 918834385582129206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338137) (lf 8634085150467459645526) (lf 6510338137) (lf 6510338137)) (node (lf 3326223) (lf 855766396733489174) (lf 3326223) (lf 3326223))) (node (node (lf 14295474325) (lf 1035927976698888232) (lf 14295474325) (lf 14295474325)) (node (lf 55531042021443) (lf 1080980466318344250) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 1130496974085505032) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 8560262112390119358490) (lf 3227973) (lf 3227973))) (node (node (lf 6375612447) (lf 1080989262411497512) (lf 6375612447) (lf 6375612447)) (node (lf 130305886822541) (lf 8634085138372831739968) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929871) (lf 1130496976098770982) (lf 62129856929871) (lf 62129856929871)) (node (lf 3359091) (lf 882809992917844030) (lf 3359091) (lf 3359091))) (node (node (lf 90673421238059478307651596) (lf 7896161321232462676012) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1777753) (lf 8486457149184428113996) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 6124985642184786214924) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 954848888546983964)))) (node (node (node (node (lf 155659) (lf 9150359765465805717532) (lf 155659) (lf 155659)) (node (lf 35737416605737) (lf 8634103141776224976940) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885013) (lf 8855464088253328293964) (lf 16711885013) (lf 16711885013)) (node (lf 892989) (lf 1071933684510359564) (lf 892989) (lf 892989))) (node (node (lf 2214731789) (lf 8265105201110486532124) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665754) (lf 8412724203990356328502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15369789603) (lf 1080992560946430042) (lf 15369789603) (lf 15369789603)) (node (lf 3293473) (lf 8191210135125922136086) (lf 3293473) (lf 3293473))) (node (node (lf 14564139157) (lf 1026926274868150312) (lf 14564139157) (lf 14564139157)) (node (lf 125908377182341) (lf 15435874362) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080992019110461640) (lf 792710508083281932) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342673) (lf 127550328717344) (lf 3342673) (lf 3342673))) (node (node (lf 1466531) (lf 8633895976193365557292) (lf 1466531) (lf 1466531)) (node (lf 1513271052682756112) (lf 1053954476413370444) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 132507192074417) (lf 855780694075883568) (lf 132507192074417) (lf 132507192074417)) (node (lf 3383707) (lf 1071984267011932264) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 963856087936090140) (lf 1409359877) (lf 1409359877)) (node (lf 1499315) (lf 100061598400566) (lf 1499315) (lf 1499315)) (node (lf 6241869909) (lf 1008922871206723668) (lf 6241869909) (lf 6241869909)) (node (lf 1157561459784024256) (lf 7969903243938975268876) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 5570256915) (lf 8855464061865049227292) (lf 5570256915) (lf 5570256915)) (node (lf 12953575607) (lf 963875879145439290) (lf 12953575607) (lf 12953575607)) (node (lf 15638241507) (lf 136354475212896) (lf 15638241507) (lf 15638241507)) (node (lf 3391789) (lf 855768595756744730) (lf 3391789) (lf 3391789))) (node (node (lf 10470252690) (lf 1035940071326973992) (lf 10470252690) (lf 10470252690)) (node (lf 127557845983368) (lf 7896125303430559924288) (lf 127557845983368) (lf 127557845983368)) (node (lf 9224444023324234498250) (lf 1130500273559961622) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3277151) (lf 8560262118987189125158) (lf 3277151) (lf 3277151))) (node (node (lf 10847144912192639614982) (lf 7527136367765052981292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1744981) (lf 14362935382) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 1130534361105285182) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 12214255627) (lf 1071967769371164742) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 188423) (lf 8633941003393546321948) (lf 188423) (lf 188423)) (node (lf 11437512784544503578646) (lf 105565330604086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 8855473099850629562452) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 8560081965106489327636) (lf 3293449) (lf 3293449))) (node (node (lf 1220755) (lf 1053936877918584872) (lf 1220755) (lf 1220755)) (node (lf 4765294659) (lf 112156226453562) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 136355548954736) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162431) (lf 909828290133966874) (lf 3162431) (lf 3162431))) (node (node (lf 85837127663781805736280076) (lf 1035945568885194792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5167996997) (lf 8412679173491640680512) (lf 5167996997) (lf 5167996997)) (node (lf 16175177963) (lf 1130514567479771162) (lf 16175177963) (lf 16175177963)) (node (lf 3441003) (lf 999900284157935664) (lf 3441003) (lf 3441003))) (node (node (lf 15772000427) (lf 1117002670294368300) (lf 15772000427) (lf 15772000427)) (node (lf 48934106587159) (lf 1117019164847833190) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147495) (lf 828759097586614280) (lf 8121147495) (lf 8121147495)) (lf 1080989262411497483))) (node (node (node (lf 80999653353768227677749252) (lf 918820091930968092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651826838) (lf 8855355989767643299894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321697) (lf 9150611998930776129622) (lf 6510321697) (lf 6510321697)) (node (lf 3277077) (lf 828753600967917590) (lf 3277077) (lf 3277077))) (node (node (lf 10256777031044682629126) (lf 12214255656) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11953940561512599404548) (lf 1026938369496236090) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500754985) (lf 1130511267736879112) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211591) (lf 882802288551657504) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 1080990361923141672) (lf 4228112407) (lf 4228112407)) (node (lf 1062970472097464460) (lf 8634103152771341254720) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1648379043718676558) (lf 138001058676774) (lf 1648379043718676558) (lf 1648379043718676558)) (node (lf 3375481) (lf 999903583229689918) (lf 3375481) (lf 3375481))) (node (node (lf 97318390292621) (lf 8634031084182186917932) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 963882476483821644) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956185305) (lf 7010429357724455305228) (lf 141303956185305) (lf 141303956185305)) (lf 1053928081825529884)))) (node (node (node (node (lf 548883) (lf 900819991501651996) (lf 548883) (lf 548883)) (node (lf 62126769446953) (lf 8634112148975479734316) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711885001) (lf 8855473095452583051340) (lf 16711885001) (lf 16711885001)) (node (lf 2056429) (lf 828755799320117260) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 117658213859356) (lf 3288473609) (lf 3288473609)) (node (lf 4094124061) (lf 8634103147273783115830) (lf 4094124061) (lf 4094124061)) (node (lf 15772442819) (lf 16643981402) (lf 15772442819) (lf 15772442819)) (node (lf 3227943) (lf 972859988790263830) (lf 3227943) (lf 3227943))) (node (node (lf 118759605059732) (lf 1116998268757737512) (lf 118759605059732) (lf 118759605059732)) (node (lf 8412670172895966150788) (lf 16643981370) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 1130485979774369812) (lf 1925227) (lf 1925227)) (node (lf 3359063) (lf 1071975465952673824) (lf 3359063) (lf 3359063))) (node (node (lf 1876131) (lf 109962705977388) (lf 1876131) (lf 1876131)) (node (lf 1728595) (lf 963886881912307796) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 1130525564072607792) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 117653515862027) (lf 1044939574134489150) (lf 117653515862027) (lf 117653515862027)))) (node (node (node (lf 4630683653) (lf 1053928081825677340) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 1053942375476838454) (lf 12282388627) (lf 12282388627)) (node (lf 6510321741) (lf 14227816532) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 8781650055176219508748) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (node (lf 35738356162593) (lf 1035933474257109050) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070778040516) (lf 8855491123045232099428) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178801) (lf 1071941381091754010) (lf 3178801) (lf 3178801))) (node (node (lf 1269906) (lf 13690830888) (lf 1269906) (lf 1269906)) (node (lf 58829979639883) (lf 8633995066380284166208) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 1130514567211335702) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 999900283755282474) (lf 3490145) (lf 3490145))) (node (node (lf 26940786663433) (lf 8265006130714777223212) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726248130400632900) (lf 131954818023514) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 138002265882694) (lf 2023603) (lf 2023603)) (node (lf 12885426187) (lf 1071984262045827142) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 9740061023700435124228) (lf 918844285615964188) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015777091735) (lf 109963377328182) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690001951) (lf 9150666041026793046100) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244301) (lf 8560145015501272629268) (lf 3244301) (lf 3244301))) (node (node (lf 14295408787) (lf 100059450884136) (lf 14295408787) (lf 14295408787)) (node (lf 6644359235) (lf 1053954470104891450) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365787996386) (lf 138002266234954) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375425) (lf 7969849208440028119066) (lf 3375425) (lf 3375425))) (node (node (lf 86321998758028) (lf 737320) (lf 86321998758028) (lf 86321998758028)) (node (lf 6241755205) (lf 117660629778496) (lf 6241755205) (lf 6241755205)) (node (lf 16175177957) (lf 137999849668640) (lf 16175177957) (lf 16175177957)) (node (lf 3244399) (lf 7969849220534656024624) (lf 3244399) (lf 3244399))) (node (node (lf 33538393350187) (lf 918828888023990316) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232641372183) (lf 15705112682) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 999900281473581064) (lf 7986798647) (lf 7986798647)) (lf 15704342539))) (node (node (node (lf 112711552835717) (lf 8633995046589074866204) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622839) (lf 8265096208204882935862) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564942040) (lf 8855491115348650704982) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293463) (lf 7010555464011580047382) (lf 3293463) (lf 3293463))) (node (node (lf 14429642899) (lf 116553870164008) (lf 14429642899) (lf 14429642899)) (node (lf 125907571876035) (lf 126450683035706) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642281) (lf 1130525561388253192) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 1071953475719790624) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293661) (lf 15704342568) (lf 53330676293661) (lf 53330676293661)) (node (lf 647239) (lf 8855473088855513284672) (lf 647239) (lf 647239)) (node (lf 16175194343) (lf 1130525563401519142) (lf 16175194343) (lf 16175194343)) (node (lf 3473785) (lf 999906881764573252) (lf 3473785) (lf 3473785))) (node (node (lf 1062946280693907596) (lf 8412679162496524402732) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709622509781) (lf 8855401037858544992332) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531562716496056) (lf 7969660049559096819724) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 774704901707366428)))) (node (node (node (node (lf 1335429) (lf 819740900128636956) (lf 1335429) (lf 1335429)) (node (lf 11216124835161333628944) (lf 128654404042796) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 52232909905947) (lf 9150666036628746534988) (lf 52232909905947) (lf 52232909905947)) (node (lf 1941725) (lf 882806691430170636) (lf 1941725) (lf 1941725))) (node (node (lf 401425) (lf 1080949679992815644) (lf 401425) (lf 401425)) (node (lf 1564735) (lf 126456051843126) (lf 1564735) (lf 1564735)) (node (lf 59930430972003) (lf 9150612004428334268512) (lf 59930430972003) (lf 59930430972003)) (node (lf 3408169) (lf 8560199059796312801302) (lf 3408169) (lf 3408169))) (node (node (lf 1269787) (lf 126457259802664) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 109964048416832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801067) (lf 1130496974890811412) (lf 61030076801067) (lf 61030076801067)) (node (lf 3277145) (lf 855785095410728998) (lf 3277145) (lf 3277145))) (node (node (lf 1876101) (lf 1008900880973905964) (lf 1876101) (lf 1876101)) (node (lf 6107619411) (lf 1053958874459881556) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 138002266783818) (lf 1007735) (lf 1007735)) (node (lf 819749693805658123) (lf 8560262132181328658494) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 13221568645) (lf 900825489059872796) (lf 13221568645) (lf 13221568645)) (node (lf 12349489300) (lf 7527136373262611120182) (lf 12349489300) (lf 12349489300)) (node (lf 6241755165) (lf 8855446078252865290324) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 7969687075554907602964) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 12885426234) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 136354743648356) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 8191120065332397817882) (lf 3408183) (lf 3408183))) (node (node (lf 33537319477275) (lf 1026937269984591912) (lf 33537319477275) (lf 33537319477275)) (node (lf 129206375243971) (lf 7896161332227578953792) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742765) (lf 137999044313114) (lf 7315742765) (lf 7315742765)) (node (lf 3424613) (lf 1044928579018211370) (lf 3424613) (lf 3424613))) (node (node (lf 1333122667527872550) (lf 8855301941074556616748) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 119311307530437) (lf 1117015866312949856) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 1130525565817438282) (lf 1859795) (lf 1859795)) (node (lf 14227767307) (lf 8781650096957661364312) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 13490004101) (lf 1008916278163537948) (lf 13490004101) (lf 13490004101)) (node (lf 105015642742935) (lf 1080973873946427446) (lf 105015642742935) (lf 105015642742935)) (node (lf 1835231) (lf 1053959967663145046) (lf 1835231) (lf 1835231)) (node (lf 3211535) (lf 8191048005539336503318) (lf 3211535) (lf 3211535))) (node (node (lf 14295408773) (lf 963870381587218472) (lf 14295408773) (lf 14295408773)) (node (lf 14161633475) (lf 1008922871206674490) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996326) (lf 1130485978969063432) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3522881) (lf 999883785980395546) (lf 3522881) (lf 3522881))) (node (node (lf 120956816359564) (lf 1080987063388209192) (lf 120956816359564) (lf 120956816359564)) (node (lf 130305886871749) (lf 1053947873035239488) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 138002265882656) (lf 15906676909) (lf 15906676909)) (node (lf 3408241) (lf 1071953475719970864) (lf 3408241) (lf 3408241))) (node (node (lf 59926672416781) (lf 8633995055385167888428) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804653068439) (lf 7896161338824648720460) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 8560262102494514708488) (lf 16577781975) (lf 16577781975)) (lf 85765799608348))) (node (node (node (lf 112161729912964) (lf 954848888949997596) (lf 112161729912964) (lf 112161729912964)) (node (lf 1581241) (lf 116560447045686) (lf 1581241) (lf 1581241)) (node (lf 140752589652184) (lf 136353804124246) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375389) (lf 8191147084731138834454) (lf 3375389) (lf 3375389))) (node (node (lf 10134659209) (lf 128649974464552) (lf 10134659209) (lf 10134659209)) (node (lf 117111747322053) (lf 1053965465221333050) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803303) (lf 666609718919331852) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391821) (lf 122058139484192) (lf 3391821) (lf 3391821))) (node (node (lf 10625756967207516225552) (lf 819749694074175532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6375989323) (lf 9150666030031676768320) (lf 6375989323) (lf 6375989323)) (node (lf 7584211049) (lf 1130507971483648042) (lf 7584211049) (lf 7584211049)) (node (lf 3219847) (lf 130854232637510) (lf 3219847) (lf 3219847))) (node (node (lf 1958065) (lf 1008900880974168108) (lf 1958065) (lf 1958065)) (node (lf 136904298930391) (lf 1053954470105006156) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007707) (lf 6272586616372495335436) (lf 1007707) (lf 1007707)) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 548869) (lf 8486276978811053899804) (lf 548869) (lf 548869)) (node (lf 1958055) (lf 8634085127377715462188) (lf 1958055) (lf 1958055)) (node (lf 123709622493385) (lf 8855446073854818779212) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007677) (lf 855760899175350284) (lf 1007677) (lf 1007677))) (node (node (lf 647199) (lf 8855392004271011168284) (lf 647199) (lf 647199)) (node (lf 34638576115739) (lf 1008906378532306998) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504023779) (lf 15301640282) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 1044936278686892054) (lf 3211553) (lf 3211553))) (node (node (lf 14564139159) (lf 954868679756480552) (lf 14564139159) (lf 14564139159)) (node (lf 125907571875973) (lf 15301640250) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 1130494775330652172) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244369) (lf 1044939574134423584) (lf 3244369) (lf 3244369))) (node (node (lf 6644097059) (lf 819749696221659180) (lf 6644097059) (lf 6644097059)) (node (lf 6510207053) (lf 112163608543308) (lf 6510207053) (lf 6510207053)) (node (lf 13577312605488510992432) (lf 101166881873968) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3473789) (lf 1071975470918910040) (lf 3473789) (lf 3473789)))) (node (node (node (lf 106663500726404) (lf 109961632235548) (lf 106663500726404) (lf 106663500726404)) (node (lf 131954281685164) (lf 109963377066038) (lf 131954281685164) (lf 131954281685164)) (node (lf 104576584816600607743361050) (lf 8634040113371674230868) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17248952545) (lf 8560145011103226118156) (lf 17248952545) (lf 17248952545))) (node (node (lf 5570207763) (lf 8855446047466539712540) (lf 5570207763) (lf 5570207763)) (node (lf 1432179870104240158) (lf 109964048203834) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 13134604257418583777378) (lf 8855491120846208843872) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3244331) (lf 8781695096670051434518) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 963882476215304232) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127557845983428) (lf 1117002671636545600) (lf 127557845983428) (lf 127557845983428)) (node (lf 109412288167125515646877738) (lf 137998775877654) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3473755) (lf 999900283486847014) (lf 3473755) (lf 3473755))) (node (node (lf 10846928731713944436742) (lf 1116987273641410604) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14430134467) (lf 1053959973971509334) (lf 14430134467) (lf 14430134467)) (node (lf 1007699) (lf 1130522266477199422) (lf 1007699) (lf 1007699)) (node (lf 918834384642424843) (lf 8781623064364780814404) (lf 918834384642424843) (lf 918834384642424843)))) (node (node (node (lf 13221666949) (lf 8265006121918684200988) (lf 13221666949) (lf 13221666949)) (node (lf 65425170161703) (lf 8486367065097252634678) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832803997) (lf 9150611997831264501844) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 8560054943508725055508) (lf 3211529) (lf 3211529))) (node (node (lf 1243008891726479364) (lf 954857684640038952) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 140750441922736) (lf 136352864600122) (lf 140750441922736) (lf 140750441922736)) (node (lf 108203214782563847118798886) (lf 136354877866086) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 7969786158045244817434) (lf 3440955) (lf 3440955))) (node (node (lf 33537319477269) (lf 14227767336) (lf 33537319477269) (lf 33537319477269)) (node (lf 128656552321218) (lf 8855392024062220468288) (lf 128656552321218) (lf 128656552321218)) (node (lf 7315693613) (lf 1130507970409906202) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 882806693846089776) (lf 3457383) (lf 3457383))) (node (node (lf 10994520700901422022666) (lf 1035937877001551916) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 990909030104334484) (lf 1117018065336205412) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958565) (lf 7969669054559328321544) (lf 958565) (lf 958565)) (lf 737291))) (node (node (node (lf 614411) (lf 13423050780) (lf 614411) (lf 614411)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018337) (lf 8855446079352376918102) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 972859988789952534) (lf 3178773) (lf 3178773))) (node (node (lf 14295408773) (lf 1053942375476805672) (lf 14295408773) (lf 14295408773)) (node (lf 55531042086981) (lf 14227767354) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 1130500272620437512) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260741) (lf 8781623041275036631066) (lf 3260741) (lf 3260741))) (node (node (lf 2080595991) (lf 1117018059967332392) (lf 2080595991) (lf 2080595991)) (node (lf 1062970472097464516) (lf 8855446067257749012544) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1648379043718709350) (lf 1130500274633703462) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 3391859) (lf 104465953243198) (lf 3391859) (lf 3391859))) (node (node (lf 11068532865973856059404) (lf 954857685043019820) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332287348821) (lf 8634031101774372962380) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264583272) (lf 6272559594774731063308) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 85767947091996)))) (node (node (node (node (lf 286731) (lf 94568469331996) (lf 286731) (lf 286731)) (node (lf 62125695672361) (lf 8855464070661142249516) (lf 62125695672361) (lf 62125695672361)) (node (lf 136904298930377) (lf 9150611993433217990732) (lf 136904298930377) (lf 136904298930377)) (node (lf 761917) (lf 828753600296828940) (lf 761917) (lf 761917))) (node (node (lf 3288473613) (lf 8412679153700431380508) (lf 3288473613) (lf 3288473613)) (node (lf 94905178115550791936065562) (lf 8486511180285328752694) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15772475619) (lf 1117021358502264922) (lf 15772475619) (lf 15772475619)) (node (lf 3326241) (lf 8560145016600784257046) (lf 3326241) (lf 3326241))) (node (node (lf 14564139145) (lf 1035933474257109032) (lf 14564139145) (lf 14564139145)) (node (lf 7822338331541218279556) (lf 1080992560946430010) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020816129425608) (lf 792710508485935116) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391829) (lf 130849266253856) (lf 3391829) (lf 3391829))) (node (node (lf 1859747) (lf 8855256905078282829868) (lf 1859747) (lf 1859747)) (node (lf 12396716473472877428752) (lf 1080976074177642572) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 132507057856689) (lf 1130507971886301232) (lf 132507057856689) (lf 132507057856689)) (node (lf 10469212171) (lf 8781532989073698357310) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 4630585349) (lf 85767947239452) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 1008906378532044854) (lf 1466531) (lf 1466531)) (node (lf 6241869901) (lf 1035944469373599828) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 8191264172823892541452) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 12886466742) (lf 105559156588602) (lf 12886466742) (lf 12886466742)) (node (lf 15906709733) (lf 8855473108646722584676) (lf 15906709733) (lf 15906709733)) (node (lf 3440941) (lf 84667093221402) (lf 3440941) (lf 3440941))) (node (node (lf 10470252690) (lf 1053954470104891432) (lf 10470252690) (lf 10470252690)) (node (lf 1044953874296242312) (lf 8265060184905422045248) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234498218) (lf 138001058545686) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3318163) (lf 828759099868315690) (lf 3318163) (lf 3318163))) (node (node (lf 127005875298467) (lf 7822284272944942678060) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132995625029) (lf 123158724870234) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056439) (lf 138001863196740) (lf 2056439) (lf 2056439)) (node (lf 131948912001035) (lf 1044953867785797702) (lf 131948912001035) (lf 131948912001035)))) (node (node (node (lf 319495) (lf 8855301932278463594524) (lf 319495) (lf 319495)) (node (lf 11437512780695877238806) (lf 918844287360794678) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 126458065109076) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 855785094202769428) (lf 3326217) (lf 3326217))) (node (node (lf 14295408787) (lf 1080958476085461032) (lf 14295408787) (lf 14295408787)) (node (lf 5033730115) (lf 1008918473160097850) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288167) (lf 137999045009434) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277119) (lf 972878684917268506) (lf 3277119) (lf 3277119))) (node (node (lf 85837127663780156267462668) (lf 1053959967663112232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6241755211) (lf 8634040102376557953088) (lf 6241755211) (lf 6241755211)) (node (lf 15906726117) (lf 1130525562596212762) (lf 15906726117) (lf 15906726117)) (node (lf 3506539) (lf 1044936280431722544) (lf 3506539) (lf 3506539))) (node (node (lf 129204227498147) (lf 13423181868) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775721031) (lf 15436677222) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 101164197134344) (lf 8121147479) (lf 8121147479)) (lf 15301640199))) (node (node (node (lf 81000833945388945089052676) (lf 8265060165114212745244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288929) (lf 125358687682646) (lf 6510288929) (lf 6510288929)) (node (lf 3162391) (lf 7010528442413815775254) (lf 3162391) (lf 3162391))) (node (node (lf 10256777044239291965446) (lf 105557411708968) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11953940565910645915652) (lf 1080981565829988410) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642341) (lf 137997836664840) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227975) (lf 96761721258016) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 1117019159478976552) (lf 6375596055) (lf 6375596055)) (node (lf 8707854107422429315212) (lf 8855464081656258527296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648378493627318350) (lf 1130507971215212582) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3408249) (lf 1044939579503476798) (lf 3408249) (lf 3408249))) (node (node (lf 11611234445) (lf 8855392013067104190508) (lf 11611234445) (lf 11611234445)) (node (lf 1549291054346977364) (lf 8265105227498765598796) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1153058410315186392) (lf 7231790286609372577804) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1080949679992406044)))) (node (node (node (node (lf 548899) (lf 7527091322972686172188) (lf 548899) (lf 548899)) (node (lf 11215908654132547092496) (lf 8855473077860397006892) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9150593986187843240136) (lf 126457528238156) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2056413) (lf 7453250294686092181516) (lf 2056413) (lf 2056413))) (node (node (lf 139273) (lf 1008892084881145884) (lf 139273) (lf 139273)) (node (lf 4362575917) (lf 8855464076158700388406) (lf 4362575917) (lf 4362575917)) (node (lf 15772442787) (lf 8486529217773582450784) (lf 15772442787) (lf 15772442787)) (node (lf 3260711) (lf 1044917583901933590) (lf 3260711) (lf 3260711))) (node (node (lf 972878684649324680) (lf 12885426216) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12027664488512300269574) (lf 918844288031883328) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030211084331) (lf 1130488178797658132) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490135) (lf 828755801064947750) (lf 3490135) (lf 3490135))) (node (node (lf 1417349) (lf 918828887084318764) (lf 1417349) (lf 1417349)) (node (lf 5839167571) (lf 116561655054420) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837104) (lf 1044931878828441648) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 125351036780555) (lf 1071961172301365310) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 9463472261) (lf 1080949679992553500) (lf 9463472261) (lf 9463472261)) (node (lf 1515699) (lf 1080963973643714614) (lf 1515699) (lf 1515699)) (node (lf 6510321693) (lf 8412724220483030745172) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 7969669061156398088212) (lf 3285391) (lf 3285391))) (node (node (lf 10403111059) (lf 8855491083462813499420) (lf 10403111059) (lf 10403111059)) (node (lf 1441187619047702576) (lf 1053947873035026490) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 128658162139236) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 828753601236353050) (lf 3211569) (lf 3211569))) (node (node (lf 1286173) (lf 963886874261880872) (lf 1286173) (lf 1286173)) (node (lf 58829979607107) (lf 8855355995265201438784) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194667) (lf 1130522263792844822) (lf 7584194667) (lf 7584194667)) (node (lf 3514795) (lf 1044936280029069354) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128487) (lf 8412580083304722071596) (lf 57727649128487) (lf 57727649128487)) (node (lf 102762974726248130400632852) (lf 136352864600154) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 138003608223814) (lf 2056419) (lf 2056419)) (node (lf 112163608428555) (lf 8191327257303536304202) (lf 112163608428555) (lf 112163608428555)))) (node (node (node (lf 1188959098322862084) (lf 954873082634993692) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101717107859607) (lf 1008916279908368438) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393488019486) (lf 131955623329876) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260685) (lf 693636808134836246) (lf 3260685) (lf 3260685))) (node (node (lf 1286293) (lf 109963377033256) (lf 1286293) (lf 1286293)) (node (lf 13624713411) (lf 13690830906) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 138003608412254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408193) (lf 8191210137324945391642) (lf 3408193) (lf 3408193))) (node (node (lf 120956816408724) (lf 1026943867054456872) (lf 120956816408724) (lf 120956816408724)) (node (lf 5167947789) (lf 1008911876090445888) (lf 5167947789) (lf 5167947789)) (node (lf 16175177933) (lf 138000118136864) (lf 16175177933) (lf 16175177933)) (node (lf 3285391) (lf 972874282441424944) (lf 3285391) (lf 3285391))) (node (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151126) (lf 1117024662405972080) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 1044936277747367944) (lf 16712130791) (lf 16712130791)) (lf 16107044875))) (node (node (node (lf 112711552966797) (lf 8855355975473992138780) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953526455) (lf 8412670160794827784246) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095064) (lf 128657222615126) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326231) (lf 7231916392896497319958) (lf 3326231) (lf 3326231))) (node (node (lf 14429905047) (lf 117653516009512) (lf 14429905047) (lf 14429905047)) (node (lf 117111747289283) (lf 131948912263226) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404901) (lf 1130531058946473992) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195211) (lf 104465953177632) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293649) (lf 1117024657037197352) (lf 53330676293649) (lf 53330676293649)) (node (lf 778319) (lf 126456722931776) (lf 778319) (lf 778319)) (node (lf 16040943847) (lf 1044926381270302758) (lf 16040943847) (lf 16040943847)) (node (lf 3506553) (lf 1044942878038360132) (lf 3506553) (lf 3506553))) (node (node (lf 1450155) (lf 8634040091381441675308) (lf 1450155) (lf 1450155)) (node (lf 119311441764553) (lf 117661435084876) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153058409375531192) (lf 8191020978444014092300) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 7084324429206577840156)))) (node (node (node (node (lf 1597573) (lf 8264961085922410414108) (lf 1597573) (lf 1597573)) (node (lf 12953460909) (lf 9150666019036560490540) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 131955086458956) (lf 52232909840411) (lf 52232909840411)) (node (lf 140754267504860) (lf 909828289194442764) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1204243) (lf 10469720092) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 8855491097756464660534) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139264581) (lf 125359358771296) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457321) (lf 8191327228716233981974) (lf 3457321) (lf 3457321))) (node (node (lf 32437539397651) (lf 131954818023464) (lf 32437539397651) (lf 32437539397651)) (node (lf 128107668906181) (lf 1008916280579457088) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076604459) (lf 1130500273425743892) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342681) (lf 882806693175001126) (lf 3342681) (lf 3342681))) (node (node (lf 125355869618308) (lf 1026915279751823404) (lf 125355869618308) (lf 125355869618308)) (node (lf 5839151123) (lf 1080980472224153684) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 138004280049768) (lf 974947) (lf 974947)) (node (lf 1080958476085461003) (lf 8781623061066245931070) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 10000375941) (lf 7527136358968959959068) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 123159530176596) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 101165002129428) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 819749693805658152) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744817) (lf 112163608428602) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808365639) (lf 8855491124144743727206) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424567) (lf 8560054946807259938842) (lf 3424567) (lf 3424567))) (node (node (lf 51129505521691) (lf 1035944469373550632) (lf 51129505521691) (lf 51129505521691)) (node (lf 128656552321218) (lf 8265096213702441074752) (lf 128656552321218) (lf 128656552321218)) (node (lf 7584194661) (lf 1130494776270176282) (lf 7584194661) (lf 7584194661)) (node (lf 3457381) (lf 7969903260431649685546) (lf 3457381) (lf 3457381))) (node (node (lf 1333122667058085896) (lf 9150449846254446313516) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 119311307415701) (lf 15034024032) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 1130534361910591562) (lf 1859763) (lf 1859763)) (node (lf 1035945568885194763) (lf 8781695132953935151192) (lf 1035945568885194763) (lf 1035945568885194763)))) (node (node (node (lf 13422895236) (lf 1026930676673052700) (lf 13422895236) (lf 13422895236)) (node (lf 135802505322663) (lf 1117002670965456950) (lf 135802505322663) (lf 135802505322663)) (node (lf 15034212566) (lf 14362034262) (lf 15034212566) (lf 15034212566)) (node (lf 3244303) (lf 8559982887014198624278) (lf 3244303) (lf 3244303))) (node (node (lf 1745045) (lf 100061598367784) (lf 1745045) (lf 1745045)) (node (lf 15235375299) (lf 1026937269984591930) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 1130488177992351752) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3547567) (lf 1044919782925189146) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 15033172008) (lf 2214846491) (lf 2214846491)) (node (lf 112713566560397) (lf 12885639232) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 138003205521440) (lf 15906480301) (lf 15906480301)) (node (lf 3441009) (lf 8191327243009885143088) (lf 3441009) (lf 3441009))) (node (node (lf 11068316686594672508940) (lf 8855355984270085161004) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1108007568621101266) (lf 954875277229064268) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577781943) (lf 5534689831825006821388) (lf 16577781943) (lf 16577781943)) (lf 864776894657396764))) (node (node (node (lf 112161730035853) (lf 8265096193911231774748) (lf 112161730035853) (lf 112161730035853)) (node (lf 16711688377) (lf 8265105215404137693238) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 1026943867054456922) (lf 1859683) (lf 1859683)) (node (lf 3391773) (lf 8560081966206000955414) (lf 3391773) (lf 3391773))) (node (node (lf 12416376981) (lf 131948912001064) (lf 12416376981) (lf 12416376981)) (node (lf 125907840344261) (lf 1080987063388209210) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 1130484879725854732) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457357) (lf 127555697704992) (lf 3457357) (lf 3457357))) (node (node (lf 10625756967207516209168) (lf 7084369473998944649260) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 7449731147) (lf 131954281152576) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913457) (lf 138000118366250) (lf 62129856913457) (lf 62129856913457)) (node (lf 3375485) (lf 999910180299456586) (lf 3375485) (lf 3375485))) (node (node (lf 1400999) (lf 1053936877918961708) (lf 1400999) (lf 1400999)) (node (lf 15101272279) (lf 1080976068271882316) (lf 15101272279) (lf 15101272279)) (node (lf 1007675) (lf 828747003226963980) (lf 1007675) (lf 1007675)) (lf 7895981168451274506268))))))
set_option maxRecDepth 524288 in
private def p33581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x444e3618d4500a609cc8328d1902211b163c186c4a21f185c309847d08b544363778318a2131c3436986589a8b1b0c1398d44a20307c486b50ff8ee21b62361c6c30c2643f487f829d2201440e2f390e18c221dbc3c187808d3f1d8c34f50618112418402b502f803600dc0ae81328c8319043894723a05e11c215ec2bd055d1b0e361900c84ab09546b346d58f061c8a361c6c30c022dec13e85bb22051b0e88485f905620a441578cd11b364384115828d0d861b1c3c687730daa1db435f910d0502443a888c215056d443e3008ccaa21b17442f3824b036e0ada885d0a70d4d44263008974a0af1b0c3c690568ee31dcc3b851078cc60222698cd4720ca34c2387c7830e1d441606b823ca20708f468c8d44a20309f416250fd856243f480650ff8c022adc87ec60121c20a7c5bd50fb8c0207440108134a1f313947f850f78162054409950f59a82147c6a650a9841241cc10590a8a003400466f4d19816204d268bcd191a2e33fc09c8d029a2f051409d8d169a33346469e81411a0943ce6ae81611a69424e6ab815f02c235048328d2aa10f072404490870d49424630081832122424c4ba50f1830613140d650ef8ed61a52872c68921bf1dac3244631809e06d486f4255a0e608141bc863521ca18c483282551a7e0abc6aa82b102be040c07f8ce31a36012c09c90808c63081487286351a5218c40b08d54a1cb01941008d648c6b02646aa4631840a34a4026907306f2022432d865f0c6218d434286711aaa439402680eb01da08fc1e582af056205f4231845b1aea0f546b850ed809a022485280f0a1cb027c05490e4a1d70f2c1ea84611ae943a604e8088a1cf1e3436150e5826a34fa871c099012a338235bc6a50d6e0862870c6011541437e0168054a1bb35cc2628db48ca71df43295063a0c6086286dcd3f098a352a7f9c5ad0c223fcc3b25071894e16b48388738a1b3158c64850d7808201e2864d0c921954356032804f030642d40e486938d26434e3be86a4a147428c34a50d1809e42d2867c65b0ef61942866c04300f9432e01b8078a193185c863c0fd02ad431630b80370072056a850c37f070636d231dc6f5011218ec33246398d221a6431886390c8a1bcc85050c38c6a430632f8088a17f022432d865f0c6218d432286ef2143428402c50bd811242ee18c865f21731dac37750b78d321cbc37950b5830606a2859c2d1063942c62628318a15f0e0c6c850ad815218da855c055000603aa35cc6b9011142a630a86130b2e160451046b78efa1ada31bc6370111429e3b58670a14b19c4851c76b0cbd18de31b86608d73198c10d86390d7142860038318a13f0144699509d8a3e34d284dc06300ca350284cc77b0cdd425e02a9095811241868308644a12707144814c238766308a31bc6370ce603aa848c04f0112085c32f82b10c6a0abc34a823f034d41de83b8690a11f059c075508d8c2a08040fa508b8ef61baa844c37500a205ac044865b0cbe18c431a87030dde0e2c2278316a10f1df432e50858c62420e342817aa10305e483fc08920c21a1283ec1fb05911a5e33987570d2d41ee075805520f319bc83bc77b0c8941d634386698efa19a2839d07304fa3682839c2af04e63682838c78d0ec941be31c86988e971e0c3a5506d8d32022431c8662a0d71954834c6350cd6031a833c183034d419605b8134842f085c831c0890d6a41863bd865aa0bf00fc03c505d870236e23b0c5870c7f18fc3b0505b85fa1b0622283c08c87190c36050598a0217ba320c6410eed415e36a82b8a0ab03dc13550538242052a819d0330d854146116823ca09f176c13a85f284f3176c31282790be5413607b83e0a09706340135049842a283a823c18b0082067a822c3a12071410e15c824d0daa1aee3c686baa0830a0411e503f82ea0ae281ec0d902ad40ee1d083f92073111c06c83c2a06f09f406f823c8bd317142f447218bb21014312827f0be51c463b987108cfb1c843c6867c8d931ca439b86c8a06b1e3439050338f1a1db238ac78d0e2916262c4861e893300840118498a06316dc7fd463d8c221e1431e873d094d40be3b887730e6540b625a861d078140ae00d8023061d40a631185f6a04f188c31385128d9b1dec36650258de2408e3ab8672a043171c255901f8c221cf43b98784831b06340c785c2a03b16440fe859aa03702d41d5501988820db280bc5d70be90e3e1b9838ea02b0b6416d82390b85404e2208370a023103c2fb500f8abe187a806c6011621402e191805ea0130e2c37590078ef61c0a802c0cd20070644013500199e2107c67a4fff8c220adc3c087830dad3ff60ce8195004d3fee224861e9ff310bc2fe83330a763fde2118ff58c221c847f9c78d0efd3fc62e285e7094e3fbe3b7873b8f061cea7f6c1e11fd7184435887630f0d3fa62af8fe78882187a7f2c5fd085e0ccc2134fe3885610927f0c62304f63f7e20985f29fbb02fc0974fdb8b7a16cc26d8fd9840e1352633cfd9187a0fa46334fd987d60fb46144fd78b8a17442f4484f909e0a4414c8836909f213c14a8ab89fab2d1c14b89ee9fa70a6414d89bc9fa3213c14b880a9f9f0e8c1d280269f9b14f44b94fcb8bfe08ac14f829105153f2621585fd089e0e742114fc796360fac58f4fc594a60fac52b4fc38422150c0f04fc1834606f22f2c5c50bc9) (ReplayFast.packedGroup 6 0x954031804b0112197c3b586ef0cc607fc6c08db11afd198e20c82551b6e07dc331816900c635c402580890557196c3bd86b50c0236440da82ab0b020862331c06302d2012c044865f0ed61a5432d877b0c8a198c6b990dd1b2606d40d4800500a9198e031804b0112197c3b586ef05a2198a6dbc06302d2012c044865f0ed61bbc6c08d651afe13148b8441984aa10646df837302d2018c02580890cbe1dac3778db91b630b446d6c04b0cc70c5c20dc3cb08c1106620d84188c9b06d4122864c88370dd41b98db4883305a4031804b0112197c3b586ef22ea11841e5804b22da0b4418b4255883609546db8dad012e36c46d4917b1b8210641c180630096060c0fd84c50cc641b26d8c09700c605a41448dc11b6236546d9c6130c2a16042cb8b129b6337046db83830096022432d877b0c8a197c3b586ef03f237046db8383009635d42629169063136b620d82551b8236dc1c180631b0607fc6ba84c5012e08046d4816903fe35d46db81f7217e198e0da8d94898713145844419840a35d2155c1d3050f062c0e84255812e106420d828704aa0aac260838502d6018c02580890cb6197c331877b0ed61cbc38186ef0eb236b41028d8f1b461604261856a9b5b07e412a44c38096180426185631b59130e0258601098536b61c8838d089e0d2c18b82cb068d0aae0b580630512025c1c2804b0112196c32f877b0ed61c0c37781f90556180458883850096184c30a85971626158c2c08d910987443418d82cb089e456c1a342ab870a012c04486610eae1b3c30986151b32165c1538b13042a240a12ac09708360a1c20c82ab098218041a482cb070a05ac031804b0112197c3b586ef1b5a07ec26190c3098a09526d6c41b0982012c6d190b11add0aae300834506960e140b5806300960a2489e85af0b6e137c0b5860105562c34588856323050aae33087570d9e16bc2db84df055635e212ac2551ad9130e6d18d7108423642155cb0d0556068c48144c1a0e636b220cc2870c020d141a4834b059610640ff84c088330a1c3008349004a130c0fb81d1012e106c2d78601050e16dc26f834905ae0d141c2816b00c6012c044865b0ef6191466b86170c26185430083710b2e01dc20c812116222c342b18b128833180420c4cd7809635e46cc8db3036a00bc02c44c3850e18041a482cb068a0d2c260d0891afd10760158070883322ec45c856311690ace6df85b70b5e1302143c41b083e106420e838502d6018c0258097011219843ab86cf050e36041598da5040a07ec6b98d93084306d484842b3883e36fc309861505120acc0fc84208567107c1598dbe8983137c86e8b0c850f0e14031816b012e012c04486630e5e1d646df8cd50bf2184c30a820103fe07dc6d28d730b2e364c2c081b50ad62c4c2b69063050e0a1426184c10a7a3fca210c5971b26160458942b382d6107c1598d5c883718048b7841b069236dc16b8db1005e018c025809706ea07f410382091b2a35d46d481b502d2425a20dd16f1b7a106c2108cd722e6018c02585f90c02025c1b981fd040e08241018d951aea36a46c181b5030605a48368089096e197432f85790efa1dac2bd86a50d2a418c0e5906703b20754290913ea2f7057c6b0517186e6012c1688318a21b012c18c50c380960e04861804b221945be104841f0c0245c46d1916f1b4945c610381fd0832107420f816b22e6018c300917122f60d141a4834b059645fc25b85790af6460e0b580630096025c1bb91818112196c3bd8703071945fe0b580630096025c1bb90891ae236440c1917d836a41b28bdc04b0bf2180466a8d931ae6025c1bb8183036a0224836865b0cba197c25b877b0efa1dac2bc86b50d4a1a542bd82190396069c29e81d5090a44fa8b8c20322e145de0018056a2e345c46bf5173a2e645dc1048da8a2ef0a241018d82a2e745cc8bb91798412368a8bbc41f22e618048b782091b4945ce144917322eb080c6bf5173851245c620f860122da45be1a2834906960b2c844c063012e42228b6c2031b0145ae6e083d51a7545a60038056a2cf0a2457c51658cca02228b1c2890c0245328b0cd39083e34d28afc3791b7145761a58344a2b70d2c1c55159809603b28abd11321eb43d46a951558a3e0cea855d0ab1a91454e20f8af8a2a311a4803514fa1be1c1a8a6c51f16210cde1448015002e04ac19b81caa17f012c85f514b85122af28a4c20f0422245a850d0a11b720dec6df51478cb602228a2d09b1a82060c83651438702352a8a0c28915e5147615a8b5e856717e43008289054e2be41558b110566107c20e84190a3a145c6b98cd5227f091c1208ff2a0db41b40d4513d812e022289dc379011144e607283c68ecf1e0c3b385aca26f2a2c14f8af8a26b11a40be513385120a92898d09500b544be231845aa25b07dc6c250ab805e015a83dc27304d1346e015802d1a0e43dc68d505d856a087233ac46907211936025864d0e5e1a640d38013000a41ea326c04b0c9a19d48554385870a4172851d0a3035544ae6c782451a5944a6853867aa1fb43f455b46a98e5e1aa2372c76b0dc91bd636986f4a19f433c04451278cba0222803c0890722401c32d51259af60a246c75123a1fe0aea890d0df0ca9447e215839d089e109288ec44f193d446e03281c6a23306f488bc69f0ee9445614b820d0575)) (q (ReplayFast.packedGroup 6 0x425e0958d4aa0c3348c032802d20c142460b68d3b1a6a403628f8d2a9b5f09140754d398b5e16dc26f8dc11aea34e42628dae9b6736142628d649b6335946958daf848a2a7266bc3171913422c32246f782da05c469c90651a9d1a8e02580670c7645c2095c097025519266b784c10b6e16bc30084df1b46131464443378dbe1b7415d42d386f241ca12ad13716bd08768578d9882570cdc095837506f236e432482091b220de41ba8db904aa35c46d181b50406403466b412b85a60cdc3098615043a165c0958255211236e2169c3370256364210ec2090256368c12a916722ea04ae19b82550b6e16bc30986150256165c10e820520e6137c84482d31acd087619b86130c2a04ac2cb8255043a07fc84b86a302d24292351c12b043a07fc12a8337212e018c02586010112196c32e877b0efa1c0c37b86a3098235f42c08db3071a45746d246a3825608740ff80630096022432e877d0d4a19e432d877b0c8a095419b86130c2a165c84b90910512428a10ec3370c261854095859704aa018c025821d011205a426090891b1d087630986150b2e196c3bd8645043a422402590b11af108762d785b709be359c1698d988257082419b8207025605a46d8846108ba0f2c23186a28257018c025812b0112196c32e877b0efa191433c821d1b5e0a246b790b1836a016a6d7c25500c6012c6d7421d80c6012c19b80890cba1df433c865b0ef619140e18255224a36ba095d0b10406018c02580890cbe1dac34a865d0efa19e432d877b0d6a191412a86011aca35f40da8cd300b212dc00180050af204ac0d3857b053e0872858c337040635ea852d0890981428e12a8063009604ac57b80030026016410781c6a12f449457c50919b0a42262c08c92a0c736541ea8d2ca01b0a2447c433783f20cda6dbc51f1b6936ce16891549b6305a40b58da89b5b185c30984691b590cde0fd83368ccb428c044433f89820cfc6b74337866e35bc12a81fd0982368c19fc5b70b5e0cfa19dc77d0ded0cde19b837506f207f46dc4337867611841e581fd00c605a402580890cbe1dac37785170cba1df437b86a50cf2196c3bd870308ba118c3008db907160d2c19b83451b690cde12a8063066e455433245178096145a6d7d1770255334e02580890cb61dec3228059000a41b219dc33b1b460cec6694dad88f2320a66ac04300f5334e12a8af90512199219bc16900c60cdc332c1f71afd0cee12a85b70b5e07f426f833b1ade0b4c260433b86ea018c025816901120dd40fe865f0ed61bbc32e877d0dee196c3bd87030c8a0954300866506760d141a4834b05960e3486c910c86770dd412a80631b5a443486e84c5067635d46aa85630ce91996309861708f209546e08d63225a11a48a04517862e0c6c16582d10d2243746df433f89be0b4e2628c8a8557012c1694255812e0954102851684ab0954155833f0982145c0fd86130c2a165c6b88d91036a16044bc451784aa0aac6d1439381124294076433f855609548bc42d380ae001c18b42558a2e095422e84630556018c025837505a6081c26082051b1e16041c8870d0da6199404481231b650b4e1ba851704aa1174231846107960aac031804b0d461304169812301120e4c19f42d38b5e16dc26f82d28d470dd40258209040635f46b78d8f030606d4351831705960b443488da48d47180437586f30ef61cbc3818699072206a42bd84b70af1145e0fc85168d2318041a44517855607f4260838304aa117423184610796018c0258691067e145c262808902be355228bc04b04aa11841e5845d08c60aac0fe84c10d220cfc1c185af0b6e137c031851716190cfe1c186010cb6197c3bd876b0e061bbc1c5831706360d2c165833f21b91a4615581fd09820e0c12a845d08c611841e5806300960b4418b86eb0dde1dec3b587030cbe0e2c199900d0a2f048c0444419836a25c21c9c65f0ed61bbc32d877b0e06012c1689171062e13141e58d6708b616046d842d3961a13146d98d668557025c155828905a6106428b83930c930de41038db88727180412a834905ae36bc669845d08c60b2c1a2834b00c617e46b8915f03fa36440da8183005e012c02c86450c8e19243bd877d0ed61a4435186e30e0e06a40e581c705d60bb41c984850a7a075421684e30c79145e1ba841984aa0b4c22e84630c020d141a5816900c6012c044865b0ef6198a169c2d306ea36d41b982d2871f0ad455b42d385560b4c1c791631b690e3e1698db9040e36d412a845d08c60aac03181690096022432e877d0d4a196c3bd8703051218046b8818303960ccc6dc81fd083215e42bd838e8833012c25b906d036a3642169c2ab00c605a402580890cbe1dac377865d0efa0a2412a844d0bf210648b18cd508c20f2c18b86a50cf2018c00a801705a604940e581c708620a6c28b8ff69b5b012c8b444199b5a10641038dbe9b5b36b41558289083235cc6c981b5120536c623183909b5b10640fe8dbe88330aac03181690096022432f876b0dde19743be86a50cf2095419b8dac855705a412a806308320aac66b820306ea457a66bc3751afd0aae23083cb0c020d2416b82cb009636c40ff820303ee022432d865f0ef61dac32286ef19ae36dc1558d709b6f012c18b4db188ba118c300834905960d141a58d7f201236b2331c7030715106620c837902d2) (ReplayFast.packedGroup 6 0xcfc262851f1612048486388b085670a2415986170c260c7422e846107b211f218ec2890c02453410b8dc0848343d46a2421980b216dc2d7860119c633ac6788cf90512147c26f84c319dd085e14491528357026c6ad412b80b2026c670408383fa426c6ab8d811b0a0dfc6b2804f0106026c04440839b0a0dfc6b2804f0cbe1dac3778d7f05a236cc18c405980b208143008219048e0164095808304023502041c1ab0256350c69f81b51a96085c043808300b2012c18e907321b618e485a421980b2080410c906500b20c74120907285a71d5c3364241842e04ac88990930a3e43ca10bc059012e08141208601048e09040d580590256012c69f8d4b1a8606d410b9073070613141009144848301641028059048207ec667424184820164169831d84120162120c0590402090403280671b01090609591130356016410c820104121064839804b0112196c3bd86450dda147c2108d72843301641008209215d06ae0fd80598256180402c8d47026a008c34c812b00b2444c0d58d6f03fe35f428f8207098106ae09580591a6206ac0b08d5a8357090402c8d8f025634c46a381350162348466786310c8a1dec337865b00ce027c025808901da0df41e584611b510166120812b009618040d5805903fe081c10c8083010e1bdc2308691068a34741e582cb069641946a18d4b1aa60c5c32686ea8433180409585170c020864123831c8c9b1dec381839b8b020e3218ec12b0096350c692909b1aa602541c180890cbe1dac377869105960c5c1e583d508c2353a10cc12b009641946a1909b1aa602541c180890cb61dec322869105ae42aa02cc1ab048204ac02582190106021c37b84610d2234741e582cb05ae41946a48d431a9634fc01781b519ae016210cc241025608646c88d4b1ae20254832864c843309040d586010432091e09a80230691086610b812b0096354c6a18d3f21b60e0c04a81b519a618e400781a8842f04ac02582030d22008c16b81351a92350c6a58d3f213600bc04a81b500b219143bd865b06ea02220d5c2471b6a1a8c0d582470256444c0ff8db90a3e35fa0d5c247212e41940d5816d1a6506ae1208247212e333c83281ab1b6e36420d5c6a30482091c84b90650b7616bc137831d06e643ec0e98067026a027c0988137199e419402580890cb6197c3bd876b0ca219c4851839b0356346c03681ef1a0d06ae033804b0112197c3b586950cb61dec35a865103a604ac88981b50432085c2b1913720da06ac1998005048a01c40f78d008737012c6968daf1acd0c7618e8db8848f1a8c120812b2226091c0ff90af20ca333c20c9091215e04d405890a100960e6c8308d808737012c03380890cb61dec34286450256444c09a80b1026204dc1cd851f1ac6199615a81788c67403469d44199b2635ec28f8d98848f1a8c120841920ca347412086a3083216bc83285b90dc21a8c120841920ca333c09a809f2142012c3df80890cbe1dac3388d150d46090420c90650f7e04d404f85bb0b5e09bc66790a1048e18cc87d81d30cc91efe2dc85af07c616dc26f80671b7e34d46de90dd07aa1efa332c1b50b5e16dc26f804b1a72085c2628b0d053e1992319cd93225634b4831806721d9091e20c9065199e428402586331b62091c6c98065030643748be44198b5e16dc26f812b1aa634fc262812b0832350a351c20704821a8c84b9065199e36446b88d1d0c9b193469946a3840e1a8c8328d1d0482333c10186331b2636de6b9864d1a6934760b681631a4d333e04980951ab118ce168837b00ce04d404f90650096022432d865d0cbe1dec3be876b0c8a18cc33886950dda333c68acd2921d603b2667c1350162027c832804b030600640168d1f1a2a06d412290668ddb04d40588d7b1a3a18c46b246e188c242c422e46a38256353410382d106f609040958d43012a34fc0da86a308c20f2c02583170dd61dec322805a8d4704ac69f81b5040635040c1837b00ce0254889804b0c021bdc044906d0cb612dc3bd85790d6a1c0c2bd8219038a0e341998af88737025c0258d1d005a015a120c12b222618040fe82411a8e130409a80230736147c34cc3491b490e6e12081f71af909060fc812b0c0209041cd85178692352c0118134873709040fe812b222642740fb8db91b6e41946c08d2b02da0c7609a809f20ca04ac889804b00ce0dfc28f8d651a56091407586730eae198404480931aad091e09586f7026a027c832804b1b0a37048518065070a19cc3ab86610d460222120c1fd0256012c300851708c20f2c861834506920d2c01182cb05ae04d46a48d531a7e436c0178383063a1bac37686f30ef61df439786e10c661a6417682eb03ee04ac88985390906333c02585f9213635040c190b521e200640dc824704820e6c83850c38a2e118422e81fd0b5e16e484e906521630ffc1f0509d83ee42ba28bc5af03fa16dc26f812b0096180437b85170692008c16581351aa6436c1c183190fa61bbc3b5865f227934e609a809f20ca04ac37b8d3b22d635e412290ed0d47024c6b1451783fa428409586f72226012c2dd85af012e1a8c832813504de027c0fb8db11a720194044865f0ed61bbc338851721460f5484e46a3812e42840958d531a7e353426286a2a15f04ac8ab50a580ca43b26d8c5af0b6e137c6d98db0a147012c69d8daf1af1))) (q (q (ReplayFast.packedGroup 6 0x4dc10b816d009a019c1218099056a4202121c083009a04a40ff811d1a3e081c20c86c3047e090c124c6730eae19841a7421780ce04a40419065213e09241bd8d328113419402c8ce721c63374670816d056a085c66d80a100b2419466e804d00ce04c409b81790d121a2c3b587570ce21984076808907960df42308cf4842f01646728ce70c2a43dc66c81f503ae2702075c1290106419408e805901d634c46758da51b1e043c0988da71ab6058410b82b3826e026403382b308de421432d40eb8106419410b812900b203ac6788d731b2643cc6ae8d350212091404c82b51a46090c087866f1b761dec342825588de05f2075c083025241942dd85af04de184c1638255023a1b0c19a9065042e019c124816d069e419410b8131026a04dc04f80ea869f019c31840eb82da196c32f877b0ed61a1433880eb048a359c6aa86350cc909268328d271a5a058c04c82b50112196c3bd868502f204dc0984243814203aa094c1f9025106ae0118314828f01646744129810604a46d281f700ce356c08e8d3102c235bc83282170b7616bc13786c31afa146c29081ab06e6022432d865f0ef61dac34287030ce2366c1b9816100b233ac66885f90212043c6908da7014211bc07580ed071605ec1218249079a0d3c0a38ff28433086412a412983ee020c83285bb0b5e09bc0fe861308420b1409442418072130a094c129023a1b0c83286170c26185401d84c10b22402c1b382411b39130668c84c08987185c817424184aa18cc199824114dd108630981290c2e042430a803b04fa13042c8900b06ce088403e84208983185c11381f1084305740984241848a359428f8d7884330ccc6978a6f048a35b210bc04d009e34a2094c11d0d86016467881fd19f2147c0fb8ce4810704a404181ff040e0902094c2171b4a020c0ff8d7d0252081c260851f1b1e016467586130c2e185430085970b022c3c64681211b36086445b42178c2604a4163808303fe085c6c98d5d1b020ad48a5438f81e6030210ec189033d085e04181290c260b1c1c781ff09860874144851d03fe184c163821d042e185c2d785b900be193423e845b07c2040c07b84211b41193620885178806116a10ec6130c2a165c3368d7a842f145c10b82891b2a358415a821c8a3b185c30a8601007200dc862803d1a2e0dbc4178835066620a2261c20701050e3e0ff805919ce081c1c741c785a242f2094c1f9010704a46a680831a8e350c30982c71a7a0ad40e384c31aa6350c30986150b2e1972261cd471a7e351426183350a39130e04c8163009e019c044865f0ed61bbc261809902c6013c04486610eae1b3c32d877b0d6a0ad482e86b90c9a080c6a0464d836e354402c8cdf1a8a07140eb82a51572340c0d1864d1569130e300857b0af212dc23086791a95071e04181291a8e34fc6a18d3d013235340338163009e353c8a180890cb61dec34282b51a9e34f404c9134825304a46d281c709851a5601d805e838f185c30981c68cf30f2c85944c39ab636a420f8dac8843180414484c2870b32442b18c8a843b18045578ab7083e147c6e041298c26020c163812902d2018c10e8d731b2636fc6ae804f056a02641c28dbd08ba19e434587570cc244ea1c2cd5d02d2018c1c2808916be2af432d81210ef61a140bc421d8c26020c0948617043a071c210467988c605f2210c0830252184c16386170c2a165c23c84211ac6358420f90888843184c30a8597056a19742108dc0843b05a40318d67043a36640278d910c620b4426290ba8cdb36146ab82b50cbb16045bf438f80b2180467c8ce519c2147c144838e8253080c094464d806e192627f805e8253020c0948d810512364c30982c71aba0ad455e431d8cc20222094c1291aca0a240418d670c2e184c1638d55056a2abc20f81c71ae90ace1b990e88253020c18e86170c260b1c1598129038f117423083ff08f904a6027816900c6145c14481830c6219743be86790d4a071c0e990cb219204dc094812501524582318c3730112027404d8d588a2f184c30b84791af6355c6c182b50843107c2348b568567184c04182c70c2e16ec2d7861506da0564210845d08c211f41ec826f0565108630a81f50c2e184c23c85170512108420f882f159a2bcc557899b00d605d468245178c26185c23c8d7b1a16355c6c18351056a11a4597431d82d2018c02c8ce319ca339c027809d06e6022433087570d9e0a240b480590c2e184c670831d056a1174230913308fa09141ec8cdc8987147c87e433f882211f2159c6170c2a0db40ac84c305120acc28b82451aaa0cfc68345179a4e0cfc68044c39aae35946858d2b06a204ec12288168843344c6b0833f82760d44414431d8c26185c23c8059200233d4670846915e50ace3008a35145a0ccc51442198212055a041c1f70105048e8678070810716dc2d78601010607f412081691b4a35bc6be84c10a3e137c6d18649098a048c5844083843207f412085af010601642dc82b319d63694260851f0c92107c6d48d9b021e0f8488742b38b5e07f42db84df043209042dd808304de0a241598d731a6a36fc86e824514650ace10c81fd0482020c18e85af0b721b8210cc1fd0b7616bc041826f1afa359469582450b6e16bc6bf84df1b662a72041c08303fa09042d785b709be086430b8601056636946b78da30982) (ReplayFast.packedGroup 6 0x161c31f87749af7335c18b45338a6615441a046e387e21b8c3274d7980560d440374d758b923ffa3b1c0350ec535ce2a8852e817b02f409a4393809a0e4a6b8c049004d35be2488d678bbe170a6b2c38309720c626b1c0b701f53586224807702b9181e2da86072081355e20990288c0f355c2ed85d90b9616d46a780df1ab2358414882950526210440988430fee08ac1cb81990fbe212427386069ac320ec14c8abc9abf20ac14c8aaa9abb12042534d5b872e0f9c1db4d598c4a0a04304d07d0589181e30686090c0e12048384d578bae16d46ab82951a9e22d26abc5d71619355614082c49a9f0a048824d4d887e187a6a4c43f19c5351e21f83c09a8b176c28186210be1350e058812c9a7b16d48204d3b8a9a187a69cc7290e9934d6310861e9a67010c1af8d3185ae0c3a697c70d0d3134b6311861e9a5710ac2384ce58a723392694c70f0e7612942d483b49a4f182c307806100ca0792692c5050969348e2f082689a430c0c68fc3a10789347618183c89a37189c23e42d98b7a12d402482d9061d345e1d083c29a2b178407b82689a27189c30f4d07891214b2340c6810d313416181902c9a071c343bb85e89a031c441db4cf98c52187a67bc48d0916009a675c43719d533d6376867299e70fb41da82e306e133862168ce099e343fc15c41e584220792677c10d02ad33b687085e499cb019c0328ce499d7018c0308ce9853205d40a647258cbe1c94673c7710bd13396241852699c718ac30f4ce18732109a1bfc06706fe1c7a66fc34506920b5c8094cdd99be059c66e4cdf99be39640b78ed699bf05b40b481711cb933760b581691d19015618c8c8900a9336e247852c854b0ad488382170549048e04783530066048a66cc44302b9335e644805699a700dc03d4cd1816e04b2667c55f06dd11ee208847788f6186c23b4b09817a04b251ac19f045e08f23bfc54f0efd28ce01d832500bd0ace24b82b2945b111c30f48b784da0c3a458c399084520be1bb871e905300ac1ab80570f7f4484037478d8aa214c23c5c489096919ee2ab861e824b0494834867a8f130fdc1d0905a8f0f11bc1c54785859a0c5a3c1c0af01f51e0613683128eff1224298477d8a9a14c23bdc35700dd1dce237817a8ed703b434b81ac83e707cc30f4769a1ce19ca078c3d501e11d9638f90828ec70ecc064412781da44a4093475ba20e1b3c2b54759859a0c6235bc6b703911d5e29f86788ea7154430f4751a03e12a2389c7130b591d2633380c680db41ac03642db8c221b7415c426d85b60b642e1426584ca16d41364747a16e0c62091c061024518e602886388e8b036c802473f812e0e2a33ac3770ce91cf602890f08e6f05848ac473586ea443220ec06108390156025805480af012c02b405b8096016a293c5fb0a4d14962fd85248a4717ec29144238bfa108a254c5c7095104960318124834f013c0d3407180c201c20e4c0650391049e03181268633014418c406d80c201b219cc06706710c5e02883168637014418d41ad809e06b20d4c04f035103c602680f081db013407640ef809a03ba037c06100dd0eee2e483ba877317241dc43b78b920eda0e5c0650395179e2e285e6851717fc14544278bfa109a212c5fd08491cc62fe8fe2851f17fc147428d8bfe0a322f5c5c50bd50ed62e483b48e5f3f4c7e8472d852e3f0a255c5c7095512962e384a4894f171c25346bf8ee61afa394c7730e7919e63c186788dfb1e0c37e46ad8f061ab233fc7830cfd1c6e3b5871a8cd71dac335471f8ef6451a00cc77b00311b7e3bd87528dbb1b7c36e46cb8dbe1b2a359c6df0d651a8636f86a08d071b7c341471d8e6e1cd238bc7370e511c4e39b87168e1b1cdc38947018e6e1c02340c7370d011bfe3b187468def1d8c37f46ef8ec61cfa317c78d0c5d1bb63c687488dd71e343a246d38da61d6a374c6d30e611b8e369871e8dc31b4c38646d18da61ba2367c72f0eb11ac63ab872c8d4b1d5c38e468b8eae1a2a2a5c77d0a951a8e3be86e28c231e2c30846998f12184233cc7810c2119ce3bf86108ce31e1c308466f8f0a18422d6c7690b5918be3b285ac8a971d442a540198c5e0062336c28902d20a92330c04d211d197e2fe911e8cbb0124805452f8c0214ba298c6010a6114ce30085328a5b1804296465b86620222326c05919f118d602c8cf28c670164678463180b233ba2fcc05919d9148602c8ce68a3b0164672451b80b2338a261c05919b9130602c8cda8843016466c441980b2337a1e6c05919d50d3e02c8cf6866b1a240bc42b3892a009a124c7630d61090e3158fe6848318ac7f442198abe0d9a10bc72f0da104a607e823c81d70bc41b3408983f6020e0448d9d0112366c04181290112051c075811d0b7616bc83282690d86184c1618219026a090483285b70b5e008405881b3022a081c02f832509a903ae04182410112419430b8615026a02c408a805f06420d9a044c059011233ac0878da7010604746988d5b0252363c6d28161009a0acc09840898252020c02c808919e2364c6ae810901320ad40878dbb20ca34d469180a1009a35748798131026e05e4344876b0ce203b41e583d1221e36f2044c12901d607fc30982c701060224084810f010604a410b816d009a04d404f837304860cd412480ec866b357c1e583d1221e3582121c0830262)) (q (ReplayFast.packedGroup 6 0x9aa697c5c91a5d477e27f8590a3bb17542e384e5220532762e68c9c8103010404051d7a3ae19ba2ccc2dd0b31476e31085030b2147661f483ed18c1474629c91d0a3af1ca46c251d58416166a8e9d1d30a8e15144ee51d3941a152460551d18a7a14ec4ec470180d61a64380835aa39f473c8e88869086a21fa8e8c437087a2f828e7c439086610ec43751cd808201ea8e5cb2b087a21028e4c17505b5471e29d85391661471629d853910e1470e2e78b54a38305d48914c9d89ca179a636cc9d07ce31b28dfc5dd09a946f6193803d065946ee5af8fc916a946e61f4888ca33b0e648ce51b78bf6120c29c863ca36b08242cb51b38ede1b547e451b18bae137a8d7c5dd09bd46b6090885ea3570a7c8b751638b9e458a8c6c53f231933ce1f68cf30bd546a617f8d98a34f0e9c0135123a24617a28d2c4f312e9468e1718d98a34317442f34cf388921dbc3878cf2a33f17741ef519d8bf612142e68767231d466e1dc91998e1a1d027facff519c10b7e16f82d70969465e1d48026a32b0bfc839519387d23f428c8c4ef0b0d463e3b785e6a31b13bc8c5c6790ede17aa8c4c4f9090e461e2eb84d49da704e47694b9587d62e528c2c3a90b85460e04e918088f3189c23c517f87da0eea31cc639023145f629c8d94a2f7158c62751798dae40fa8bbc04906e145d61808370a2e705d48b7ccf11fad44d61129134a2db14fc308516b8ede17928b4c2030b29052e0ba814a97570fb41f38baaa2cf14dc29c88aca2c70fac7e8515d812e44ea890c38122410aae04b82aaa1e7024c0bd4d858a723612829c29520a536961c18da48ef702443bd50c98c4e166a861c5570b3520a604888288ceb026c33a5029887e40a2808c03121e5366622490c89ab718a486145238a6e148a6a9c4e31b31352e2198d5a9a83188c8084d3f80c6352c0328d4103fe34fc1018d530b6e16bc8ae4d078a9e341a835c62320d5458606b909aa2bf00dc02f4005898a00128aec4c509be1f4a8adc3f70781456627385471ab9455e0c481b2a2ab14fc25245338a6614ba83cc5c104d51e0e050802d0e6e41e402b46398f06046a002c0050c71454e0c181ac9abf357c14882951081453614882951085451e44a829515e121b6216886c9f1b3e047c6851f1e6d36161738d849d633ac48a385410a7e302a8a3ceb1196a151460c4eb18a6e14ec29c8c0c9c0727b42a18c5090db10ec21c886c9b5f380c6d78eb0a28b10fc1e151438ba6173c6635141979e158c5ea513fa27e13a427a891ca27f24842758bcca27b2f1c27a891a8ebf14fc255875f0b0d44ee23783908317062c0cf50538862414a89cc493004d44de21983ed1b7144d63148596a26702fc09a512d8c420a042f8512b8aa2125419e852ca253110c3138e24a24b010c03c512180c601441e7816b0c761e1288fc5450949446e2a28ff0835313140d4511388920572887c445078d4436216839907691aa688d86a91b51380e0a281391c0543fe85380eca1fb3e2c7bf851f1e6943ee0b783d501d943d61088297057543ce0a2808d00dd43c62ee84daa1d71dd42f550e9838a3f2a871c5c107c716d41f150dd8b9e17a286dce3102763b92712c5590c3d196e0b0817c8c67196c3194187885a38920c2c187030a18ba86cc6f12172408c860800d01d913762418539094d136626e85b109b1433e2228d16a193157c03b83709b47111c89c405582ce368a002c017000a0152863c55509694316017805705da1a8c32350c3844a0b2285ec397076942ee10a82baa16f121c26d42ab8c961bc415545298a5214ac26a46398c7206a2821c16702d2410a85ac88f07d62282859c01f004a3f3c1e246f98dca1be2858c35f215f0b5c1a0459985be170a2cac5950c321662855c167015204e409350a399e217aa33ec67d029942862f085c2a13f0e8c188509d8906129284dc27320a141ce24390729a6312d40248d308a47158c2428522a12f157c03b81f4a1270bd418380268357006c0d550918a8e0a5c10681e8a11f010c0405089882a1432842cf171e46147c795475f8e521d7a841c5d7210318942f8507d888218ac3a9507389f612d2838c0c3076d41b62e0823ca0d70ff46de5069881211f22d6c5ad20cf1c341da506388723f42830c5550c3d41761998fc8a05f11241b6502d8ae2164a71cce3f1c7204ec6f55029880e0f02806c5d11fe1402e30e81f4a00b17741f05001887e0fd468b4fe38ada1b3c8834fd38b8a36b27e8cce70cdd3a362e28e8c9f87120c2534e8da1c2397627a85e69c830ccc2114e2587320eda6d9c3330a4d1d863b0867099eb19c437784a48a4b071467a85249b5b17fc1498dac9b6336c46d94e078ba238926d8cdb11c82050470346bd8d8a1af271dc62b08f936ce6d98eac9c4b09342f48e0b8c861de26e0c70d0eee3f5a3b4c1210ed20a3220ec02b00ae448420e4dbf8c820eda6dec5d90be536ee31f86709a0334043374d2f9a5e0ed26dcc5c50bca1dbc6dbc73b0cf216942534db58ef2179a6d9ce3b028a38026d8c139027637b26d7c1411c1536b629e81c50ce6439c1454da980ca441a6d2c4c50635368e05483929b43019c1be871e9b3b0d341ab8e2483db07b403e4d998a7e35726cac4831fe1364e2778d918956363e7f785e69b0b120c2544d838b8a3f5c14b90e09aff0a5c1088ffe9afb) (q (ReplayFast.packedGroup 6 0x4c9e0168056a64b15240f45323979e13b4491532191da240c14f8916a63f074498ec5731a0d4a3e10681dea3db4a3c8f6531b9996071458a53198bc2461298bc199139d46764d48a23143a27c45018a19132208ac2e2919ca62b03440135313845e08c401353118b8a493c7e843e384664c42065c0cb01ea0ea41f180c0a62308d4013530f8412020a772cf411f3a0a24772530d8a762cba985c29f052245ba984cdd71e9e06d47944d138886344a983cbdb260e2e8a82ac5e120a92c7e5938b1907da2c7a983c3ed177d4c167b58f4b056a3bea817c077205d2ba61da910d072e2ba2981c291051d4be62218d2c816702cc05a85c29b9b111c0ae41b9a5f23c6c0dc8dcc999f11246675301826a055297fd13f123e2f2c2768bd6a5fb02e41f052fb8b9e173463952f9836e06ec6e550638b8a0fa483152f78a823a32671c44319c548068fa9200a5eb189c970501999be4062979d21907914bc65ce83e9174d4bbe1cc842d24cd4bb62ee84d6a5d7035c0ab805f25d3358c08952e78ba22a8a972cd6302ad416e22182fd20b60e8c970861925c70d241b352e1888611f296fc4f309de247a96ec42d08722ff28ebc5390872475a96dc5fb18a54b661738b90a5af104468d52d587f6346a969c399085a0474212844d08ed499e9338672a5a3104419750718e1e41c2967cc91085a314a966cc8b20b3175c311840f20b14b2e311840f08f94b2622383c2a58f0fb462452c5852e284a961c53d14254b061f58c24a2c717148b152bf8c52088c16452bd885e301295dc5dd0b8644e6248913898d30fa463452b9a442009a95bc4f312bd4ad617b83c6a567012418892b1804a067a875d0eb094d27961f583ed13c94abe29c9298a01b14e424184f320194ab62798952a55713cc484472587d61c92954c3f71a2d4a9e27988d28e9300643a452a58aae0dc2951c6ad0dad4a861d38491242143ae37790eaa53f120c8065297a52e17aa94ec4e509e625628ebc5c70bf6475a94dc5470a7227b294cc5e5252f1dbc7e1c73b1f85466614b89849b0b46646c252958e861a847e0501784ea140480b51eda3da30fa949c0e100e6444a948c7291aa5496692c8caaa51f10cc2158c349a6b112469a528d808a0872944c21525114a2e20085f4a51313c42c3522da45a14dc29e8539141d4a1e21989e69a6b155c69a52858bf6407c84e46db8db60ada941c5fd0bf6323250dc21514354a0624285d50ac649fe0d184c6a4fb03fc0ab47a585fa3dfa128c04f04a21e928e9c26d062147468e891d2a36f171c8db527b85ce44348cc84aa8db718fc36d47258b9e1c9293cc20d1f8149de1d38ffc91af13d446b5275842a26aa939c33124e30e9c170526f84fa4412936c20f0b0d49ae1d385c28ec308443b0526984ea4142933d035084949965948297139d2c961c48b24a4c7424c25a526184f617d292fd25316bd49761088586a4b710e460352598ac6329292bc487237d464e08e81569a4b15546924c2d8b9e464a5fccbf91859495692a85490a7627b292acbe70a7a2742398c3990e61494e1cc8fe4803b0074012830e985b30b421a842b17bd30b65f0842f185949462d08d2e9acf121c6b3523f8bf648fa8bfd17f0a7614f44eb517f980a15245034e039c0614dc29e89ee9757083c0f04b99841a0ada5cacb9917562e545d04ba5886645fa5cccb99177a0fa45d2524f8ba2173454e524d8b8a3f42782c46508de3c12524cf0308d23e6a523ca4b1492148c523524b8ba2173c5204c8f8bfa17ec6474b5d8bfa17ec5ae5249886a10ac5325237a46e14ec29e89e2a46f28742a48c1aa15b48dc29e8537144140f608e903c9833306429d853d0a6e277a500c04d215927fe4ff8c8d0a7a28024ffc5370a8627fa923c53d0a6e263a7bfc44701b2102c1e44e219efe3dd41a98e20a48b14dc29e8a08a32b156c8ca5243950e10bc5335241823a109a91fc5fd192148f620a9016a3e317f48f8523b8cf21b5c15d5239a1960caa91bccc90a862872918c433085630c260cd2311832152450d5235886e10d443a523385ae0d1a918c5410a862772916d22d0a8614fc506522f8ba22a82916ccb50a8e286a915c43508562ff2914c4370856226a0a5c4370295489e1ce8422a44b113c5425223886a10ac5fd52218bbe124c2e1521d8b7a16cc90e4c7f980610bc63f521f908a10ac423521d835e137a676c5c519d9486e39185e8a4330b8c6c7521789e61fc27f7cfef0bc948562aa848709ee12d2909c5cd182d48462ee85c2a41f14e429e8804a3d314e48f4520d88160f0a903d207086a10dc438520ba4162cbc21e8846a41710d421b883ea41310f43f45207980610f44505205a40a302421e88a8a40b10d421b887aa40708347ff51db8aaa476a900cc35085e2faa8ffc53b0a722f8a4f3c9e7085627a289ac559226947f68fe842b086221fa8fecc2d086e21f28fbc5610416165a6c7c5391b1e4272833c5470cf11d068338740a36710ec8fb4ff3a366179224fc49f1fe547ee2168433190147e62a282e71a5d47de2168433112d47d62168439180147ce39486d8a3e30e6469751ef85ce34a25fcc42d087210cc5fc51ed885a10cc64145f78c4214242fb51eb87da2a328f4c53d136d11d62208474a3cf14248f2c4150bed478e219881e8dd71bac3b650f98902173487c51e18bbe) (ReplayFast.packedGroup 6 0x25b624791fc92cf3afc4b3896ca767111c1e3515b8742456a9d8c57119b53afe0a2896c9c8701940318ebe800b0e0c0024e3d82c6026c8b24e058baa068c9b64cc3888a0f22658c5c9087619e24b7cdf51c7a04ec721496d9c0a04e46ff496782823aaa271c9611962259c4bb84e312dd2586661896d12ca13a44b0496d89ca13bc4b64cc389da13cc27a8cae9963330c65c84eb1961330e27384f119854ebe11d82c8a75b02a407653ab89e61fba9d4c5e30a254e9e26585c29cb3058c72c4419826210629d2c2d106f60c629d1c02b00ad4e862a1853f13894e7e2e885cf14a541a621f90689bfb08ac14646d180ca018c6fe46598da2196297cc55325f13c16311847c8ee7026c3b94a499e0a29223f4c81f0fd2068c4514c41992e31041f68cb0a73b08749cdc22d04e2011411e537d8a9e4df2127c04d009e093a264c4e509914e6607b81189a57113c69553978c8243721fec62307f94a2e2ec928aa72b4c4c01380cd04794796140862123c94e4e24884da8d9308b43644db989de14fc2e38db90b3e167431e539181be102c1e2538f81ca41429c6c48f09ad4e2e14e81a104cd4e261389050a70f0a5433c4b1f844a18a4163492f80924c7a364c273163d109636484248d571504497439b813a0e6a005c581013a147c1b9806300161b4c2b5400b8d56459400581c8a70b0e043c2538386ea0f4c3c2538186f60b4418b50f388ce059487940f182de03c29bfc2cd07660baa9bec4890a5d4dee83781aca6f310d433c439f81420e7c1eb53778242197a906c44701b248329bac0ab01420eda9b9c22b04954dc68728056a6df0c0c692501fa03e447a90dc43307da486a7d9c3d107a63eca6dfcdbf0bc94db6115829f04954dae2ac8629044a164a99bc55525970c0c8394cdf868a155c66f414b8532052a6aac6251aa90ff62ec83fca3fb153499b4ccf80ee333a86cc441259542768d991fca08714e484e4fe18bb63f8231bc04d0c6d1d1e0af9042854b058c152436b809a43621b4c36b0c3a0da20d4c4c50e8e06a26bdc16125c50aae017805680070aac8118737002a000c6bd405580c60152833c5c720cd4da69898d4ea6cf100c1964db78b8e36da9b2c42f0cdd0ff61fe85eea6c71cec2555361842a3ffa9afc047061d4d76204914499e333c42f3535b82ea10dc23853598a5e07fc26f535787c64c629aac0f304d54d4e14f82b6a6a316cc2da80c0a69f122c17d84b4a3e310b48f844d389a6170a9a6c39907714d2e2ef84da8113066404453498a764d1e21a9162a68b0d1c04151bba3762e02935c5e124d54cb60ce932ca6874c540ae4d6f845a35ba9a0c1c503c12c6e58c83e9163542a602f8112884314848548420a67f17f42ff8af8a6730bec1d183c6959b2b34579842f159d2b562a4853d15a92b36215843515994cde2b8852ea30b152429e8b348bf317748c240898bf2022499ac0d702b9462e479843911e940b60fb81fd0a5d3f466988d068bf3110c22393071fa217e45ed4fd18aaa3f4430d84e10b3517e699b85c50bf248fc2248429165248dc5648291231517e67e8933708861124223861b0aaa1224815931d1a6213849838bdb165217e42f5502b8aaa13dc8164fd181123f4499a91049fa3111c22493390852186c04485550476055409a902b242a07f42c884e122c204d434a80b702260f947e8533d852e4cee14889a8a153080485481d70a391dee019877aa66f022499b533983ee1554244931d0a5e16346985337a4de4cd606b823126014c7e16b80269fa32f6c2e28fd0a5c7028407640898112066402086290aaa4b8c30f93178b7649ba971c44900f946760d189229fa348dc91f924f159246741498fd0a4ef147c0e450a18d22020a065c2dd0681022604480cb1ba7111c07283c707462e661d28ffc8cd3130c85045f9a2c24c5a261d31924ed130614b8b988257374c7a581b51e49032e044915f0aaa15ec0658d13025608ec0a3412b8bf2130401a844308c604dc095815720ca18c4261837501420e4406386690e09348e1d580b504792c7e07b9055040a348a065d31f163e032c044855508924b8a98dd31b14454a3e1ea8054a3772c5414f8aa4963f0104299c19900f903462e2918a81974c7c0cc80890aaa180424484b50082138498e833100fa11247fd858b0a66070c7fe845d01a22c7c8f68b5f16922e045b483990bd61dbc36a84272376047406540d189c2034498391ed232601a4947876f0bd62f6a947c6d5251e2b9c6708af8a51f1b5436286ad05220a3c2d5842714064a3c4aa50a1845a428298fc19900464c7c2249331826a035c0ab532b88920cf41b3531f803e01f298bc7750d3e2f3c4e7892324f22982975ca5114ae0fb452f4d338a9224d2044c555263e13dc997931703a64cac998915f00864c7c6999335061e11240448b950c6a121c27b931325d616cc26d857503f21652975cd6725d5022624384f70aaa17747fe93130752170c30980890b354cd698b81d305f24332998d31703a64cac998533385260a5c55e532d9ffa4c4c9965331a63e121c27b84170bba4cc42ba81f909ad4cc698f84f70aea165298fc55509624c7c997c62720394cb6068823ca63f4c5c0e98195265634cc98f877f260e074c5d1926517aa2f3c4918bbf17b610cc2fd853d0b9a13b4676532b86124332994c29f1621))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c11f824503a90b568b28df0854f0b449f041bb8dbe1ad20bccdf1283e377c6f191510d5203c61ba816107a603c400893fe81e305841e9836a809f0dd43ac4029805207e46f4402980ca35c4049823f009637ac6d28189009e015c0068029005e37bc98f8df306f637c2027c2b5001a191432586cd0d1619b40bc8cfb1bc1003e0b28da0801b37c41ba800f01e237946f8804f1bbe45440dd8dfb098a00346f681fb20de37a20ddc00f01e237940278ddf013e08241018ded1bce05b412290a4801f0f2c00784611bed03c60078df703fe379c03281f91bd202740278ddf040a37b40b6809f08360e4a007cdf1013e013c6ef800f01e2429c0dd8de502de01348a88cd6801f06ec6f2823f009e377c0b78021001e06ca0ddc2d51bd237c41538dfb098a37c40278ddf013e07dc0fd8de71bda09140dd80f0854f013c6ef816f1be20f5404f9151054d0b560278ddf02de37c41ea809f013a0e6c6fd82a78726019412bc2031bcd072e1c0928e83771a5c8a9404f809e37ec0fe8de9040e37940dd80b71bc208246f682031bce0a2404e82d51bd6040c6e1805b1bc6191415a86cd054d06ee0da90ec809f072c0dd8de903f2379402780b71bc20b5403184d3224e507ca108dc2839702dc6f081bb1bd207ec6f681f71bce0a240fc8de50306008c86981cb0a2a147ca1341bb9be20e6c6f2809d283e370c1c18021017202ec0dd8deb016e378416a80630042095c0d984b7217d06ee67f81bb1bf237ac12b81b3099e4e9a1cdc39b1be10b5605b82d4a84f0d246f944d3870637c2268c4d109a548860b28cfca43b08cc90e9220a84b0de486054239bda058c6f151838706131418c51718126015a8b2d16503f237928b2c4c503fa37ea1b5c36b062d454604d8de2a20f015c0038318a1db507c6e15077879e4e1422b86b10de13f8e0b6870a84b7096c2e1826d01763f3c1d5476b85a20c62007c4b703fe379c03281f91bd2081c6fd804d013a0de42c08fe2801b05b40268245001a430487690ef002606b2006c00d001e1daa837c205073637926fac5812305369615a871f0d0a441c10b823f04ae19b46ef8de10c6e05e404f8cfa9ae305840b18ddf04ba37b267ec37722a133ee09b812c8eab058c38f470b80ca43020d3c1a720ee016a37dc26d1ae11bb60b6863a83ab03ec6ef4017873637940c4809d0dbe1c0c3aa90b90d9e0e0c0288391002e12dc0ff8de7040a36a46f6816d1bbe06cc12b8dea802f0e0c39a91710636005c6f9845503aa37da1cdc4c5070602742c080051b8637ac0878df51bc644ec383870b21721b3c18c856905960b4400b85151be60e6c1a146a99bea043c6f54005813a06d4002439b82c2057c6ef8de1222633420eac37503aa1d5436f90b90e060c641cd82cd069642bc6f741d58b0202741ba85690a2a075418c90b90e0e0e44231845c85ab37840af8de283ab0b2c1a441a9835237aa00bc0110b0202741ba805122ca460437086d3072215ac21a82d1059a0b5400b8011013a0dd40288cfb19fa14ec1ad86fb0dee1bb4338852703aa1ae414886a899af430403281ff1bcd06a66f1815f02c637846f681a9040a37920d4cd630402379c6f881031b860f2c0d482091bf506a60d48da5000e335a0d4c383098a060c032804f03520c640da86f3217237a4837873d047e50848608de302c60af46f654218126378aa0fc1031bd5507609c8ecea837151c2a289e2a8332d841f68b40a82f0fb45024e3987da26124b3c9671c7150565bb8b0d053e2a72a09ca9916e20a7c58354119382503e4c8829f135150362328e68a8173f5c54c44c989021322a04cb4916d20fb45c054079446282c1f689f082f3024c0bc540588920d9a71fc9671c7d500e4b38e48a80305841e980eea2770dd489d441d81161072884c0970722453c02b438da2120e329c6c57127194ffe1c9836b2613005418b41b983724c229feca7d15ce0a7c5a453fb95e22a1414f8b54a7f3153480e53f796520a641488826a7eb0a5c14c87f8807b00f402f53f38826101422d4be5887610f45f24e2d866601ac7165211874248429f8c44325ad4fbe2e28ffea0c7173c8315033872e0fa41db4daf9fae40cc7e54d4d8c4e35324b7cdaf12dd346e2038d1aa7db0c0c8ad53eb887e101c68e53e9880e4512867c3f901be433a8efc55723bd4f9e2af8ffaa7cb16d42df84d49aff150c6bf523b886e0a542ff817524754f8e09d817aa7c342e418c53df8dea38f29eec55b09694f6e2fd853b087a19e2415d3db106210cc41553db886e10ec56e53d9967e10dc4204fef9fde410a95ec4370866220290fc89f086e320a5abd21f086e10c45ab4c81a4564af46405229a45222942188c80a7af17ec29b924ca7ab0a6c21b8678a7a70b9c82151918a7e46426c9c53f1b2532266449380a5c705b497153d1890233d2155c09705554a1629c928499e3174467853cf8aea164a9e6d15f02254dfe01a937ea797154c247852ea4ff175493f53c9840e07e42c942df85be0d0a6a2c2751a894f1e14f93c58bfe0a447ff53c38166009a9a0c29326814f06694916aa77f081426f53bd8bfe33b29ddc199044d4ee6222830907814d5e9ab8026a6e7068c9b9504d82ce057c0b58e688df3178482642ed859e0ce437c82eca76f00dc03e53b5a1420b5c04151fd873a390275fc5d11cb9) (ReplayFast.packedGroup 6 0x1b2a37cb09047905568328154a8db41441575125826a055a71bd0252759238647088eb07da236a1b6c44106d915762ae85051c6e064c8494691826a008c348436d86da44941b34a11a8da303c2a48a10a8db151c2a289e0a50b102c36f4ff988ca3fe2680c5c70a7e439235ed4570d7a3812340c5c7250909161cc81210bfe091468084670d0151ae29f86cea0af0a7c82b9456a3bf15c48ef546985fe1e2aa33c3ed030d51962e684ed0bcd518e628853b17d1518645483ed1111485e90b88aea8bf0a7c21251b583f646d2a2ec5410a7e304271bce370969335e2f08cd6a8ab070c4b64ee596fe293475f89169c6f066c67b4425887604841cc84251bf9371e271850b1dc9335e1f08cd7040a41e26e2d45510a503fe6e280ff0212371a6e2ce37020637126a3c3a11a8d472621b91c8a8b710d421e88a6a8b333344bd82151701515e14f8dfca8ab0a7c41154538b0a15f477a53d9a7b210ec219884695972b2c1f68acea8a32f9c29b8be8a4c716fc11a9262a89f24ac29f8930a89b30dc29c8c3aa897332429c8cbaa89314fc29b8cb6a1a32dbc29c8b788a5714ac2e146979bfa0a2c9d6869721a1511e05c80faa88b1744542467b888a19eaa21c5cf18bd510606780dd004d4f8e0af93e2a4bb150c92e51ef8a8a47baa1fc5dd1e6d429601790a481e3026c078543d82c203ba89dc09b22754d0629e9340a3fb10bc8fe44c98b9a132282dc40720b533a621b8ce8a86b102ca1a45f584f617d2a1dc3750f0913562ee84d4a08f07bc82352b5888a4ad2210d08d08414be630092f8a747022c9d153938bba4e4a9c2c3cf270934861fb8d208f17153c3c553b18a9a4ec2368c0610da1130e11684c2985b172461645ad8b9216b2128c04d04a10a9604c82a4a4f7151493d433f88820cfa943c463250d412e022904aa7c702349f153ad82ce4eb212bc44104ae11f215fc2bf0c3d41e62d99078a87311042ad82ff06cd11d63138474a86f0c8c6cc53c1886a0b9c1f693c08e7b037c39e521b88163472391c55914591c5633990e71bf917562ea937287af1c8c86e413d8cbe04f46954335872e173c1f684330bd2486c3b7876d0e1e1c5481990bd07ae0e7c01a8161018e026c33583349e03160478050838a02420aa1ac0dd060a0f127ecc4871fb242daa19c5c91a0150c617983c0a073102481c5267886204849334d7d9afa179a8f7c43923dd49fe240927ea85f0a6c2a1866e8ed308ac3b4536185324d82367c2990cdd15a63678568a85b0b8c90a523d8a0248f25d5c543175550ae6498121117550a66638ccd0ac6332aa13c5390a8e26eaa11c273272a508606d90509fd70a6c035843d1fd607a2a0fc5c70b922e6a9f0c48901124e9e17f8d24a70f14c49b5c2030a59421e0329086a50313ac940531f84d24a66102826aa51f04846fe4dbda5324a3c4f888d305024c7c6de8501139d36f650c857b07ca36f431282270d9226440d191571e354c7e1f389faa6330a746fe52ef81ae046a94cc9f125324a3a95cc5ff04561d9a94cc3e713f64a6495bc21511a54a6639089c0a51f118ca03465980660bac32c806ea34f0fac94c516587d6437220dc3e7083545465ed9131977e0fac5d6477d85661df2879c6291a7543be1cb85cf1b7d000e1ba8002904b05840bd47f7904a1fdc14887f4904b0a5c1498824a1db0a6c14c89b48f03011c3c050e58bfe4e1a043c34906d102161f787190e36422c3448317010e02140bd50bf853e2ca2852d0f321ca45c283ac77320ea1d8a7d2c66f0b4a12926eece311f4a20a46ee40b5816a469a850cd6f2571414e2a2853b196d1a0614a868120a500fe01f807aa0df248c2798bc8a0ab0a5c0f48211041a25e2817c6271a753f9e98990a10b853cde20183e083a300940e88203225537ee1f68cec9bf3008400d819e9bef17fc14a924c9be7155c3138fe68a5315349d8852912d934ee3008d3a9be313d472e8215223117d620a85db0be937be3148559044a166a6f6c4f51cba445c0df4deb85ce447a6f4c30b221d379e2d28ff09bcb08b41398d148cd308b43344de3990637862e68c8b0ba22a2c2e78c5f0b96377e07b83ff1b8606bc6ef83a707c1377e1398de11bbd135624884d49bc3011401d81169bbf009c066909a9b8708b413990549b4b094c0d78205276a4c6437d4da19ede3cdc1448ed08db71b6c2c34d718876216a67fc44f18f5335e2d985c104d120be103852e8eb30e849dc473d87f2345a380c29b0a921c0236fc2fd19851b3618183c50b7a349235ac56126f91aa628984d88cdb13fc9b5456d89e62522269c3e90835115e17184aa88370e5c173843907690e6e14b906687274adc64f42d58c36095e30c8366848b17f42e492ee83ab157c81741a98b7e16c413341a7813620ba0bcc55119b500a61af90cc802f11a422b400d87d60fb459e40059be2003400b8de502f2370c0028dfb04ae005c6f281791b8600340028dfb005208246f64029802e37940c1806506ea05e46e1800d036a0274025913102f2370c00680171bca06d404e81a702da377c006809d047e06a200bc00d02f2370c1038dfb06f216046f88017005212dc2b6402982f2370c0ff8de7040a37b48ab80291bc500366f48df106ea05e46e1915105aa012c00681f91bca07dc6f381fd03f637ec6f694230e1642e4877831b0e7a)) (q (ReplayFast.packedGroup 6 0x1b410291570c9308b483d427b84f608b4134431b80da0aa68ab80fd213505fe0369157213601b48ab823f040e08140ff81f901fa04247428e6302fe085e74182b51ce505fe04d837500a2085c73a8e911cde0c6c03287030e121c7c345816702fe02c467d42178136058c0be868d042e0aa2036c1b100d916ee226892f08ce5032165c5cf234d091614a824481ff0a648db40858e16508a036c06d007613ec10e8189099a140432484b71466002c0fc82051226323407f8109019a035c3a2835d025a0b2c04288d10b750216226847b010a33744bb892f88d2399a07fc03b0312002c27d8c8d00da244c10e84cd03fe4f2c10281f90996140432484cf096e28cc029892f089a35bc6d4823d08f602146d88dc519ba34dc07f8e670b8604e47ee8e5a9b63113423d8a33286e0d1466e8ea31cf616040e34da9946608dc08a4cdd88ca4ff49fd83e9195925de2268cdd06ee25dc73c8e7b20ee39da6b7c20503f20d724bbc09d12ee3a647518e6122423a4a497c03b0312002c4978c8d9f9e4e42497c03b031201b448988d1125d25de04e837906361c1c85c83191d0924be01d818900da244c0fc84cd0a02192451985ba922750fc1d39196909f110c0ab45bb88b23a7c73e8e471d49021673a8e8b1c8e3a42036c03b09f6087426684cb0a0219242678a3309c2002c10280fd0206426c11e81ff03f2170405c931327960d749c880fb24e20f7c226806d010a50dc1a24085859616ec5848cd306c207cc0428913109e32ec49791b7087610c4619492f953e2c3c6468c5128be2de23b5c84f247e42743b58ca7236e326a489c92f1226160476181391c91244e7698e508ed71dac489846f125f3c0477549139f0e16047a5476b909e33342e2876b0ede1dd433c869f21a206fc982887987da250a3b5c5eb0bce0fb42e88a7a810b0f2c3168dc508c6393c7b58ef71eca3d9c1d9808480db055480581f51612186423e876b1b8a393c7988ec91e8a01b470d476ba80625bc6d88e3f056a5022385c2dd1add0d0e01180bf1fcd075e2af9012835703a40b0904d02de3aca005c1890646002c0d591570bea081c0fc859509c6424c1a180cd03ad1bb6276891283af0c840eb463b90d221e4435886d185915a61f483ed12910756248942283570c8c01d8189040e06ac4979139230e07520d5c1ff007615a410e820703f20d0c0d541d586460624103856903fe081401d821d068607e4005803b064616541908fdb200a12dc0d5802705e607521aec27d05810756718835d038d06ae19193e51fb60334060863b0356157c0fa835f0c7606ac0ea81308c774834098456986860c841918fdb200a081c10281f903fe12dc0058dc70ad218ec2be81c68c770a9c7cf8ea31e863ec47dd8f6302da0134032876b013a18ea2b4c32323120c0c2ca8321200a15a4230847728a631e22b4c32323120c0c2ca8321200a25dc1aec8d118f10a9e1ba837906e63eb20e3c1c71e2a3c447818ef11e16399c1bc80670ed6027402886ec838f071c1bc82a71d363a2c74a80670ed601449ef42a786f2026c0268161054e3ea479d8da90a3e15a2153c161009a026c1ae8f991e720a9c385435d809a39341ae8f3e9c9b0584026809b00ca1c2c9108e3d21721b843b58391225e3eda0e3c09b1f3e3a8c7a18fb11f76058c026806506ea071a718d4530b0a15f47b189778b0a15f4740891581e23d721a1c32301fa0d0a468c46108f51ae64bb88d1042224521a1c10320a208f48ab8029840e4f92005c2070016426c0fc8343001600a435c91571c624f9411e4e478b0231e2718d157096e08141ba8051020639ac74e8e8f06bb019c9ef876a868700ec16b82071d4207fc8ab8dc7043a4f2c1a1835f06ba07d26e3c2d705fe4df41a146b99d2e040c7bd431b86f216041c8402980160c840148ea103fe07e410291571e1a12dc02683751b8e3c4c1e9831b217238c47238e4d0d723952718d2e31e0d371e1ba8677214e1bd46e383d30635371e0268f611e823e7435cc09d1fc5075e139811480530c84750809b02c201340ff81f9040a455c10384b71eb63a9c7d78f411f3a3efc1ba8065056a1604a1286b92172074c0eb8dc7005238c2753c09b02c2013423780f11e7a3e547da8065056a0de483f865a9d43426c005c0cd031224bc00582050105002e0c4800b1d8d371e18d876b07a63ee2005cea1007617d40c4892f1dfe3a9c0b0804d047e0c842ef825f03f207fc10385952126009c10e82f103a6035c6698d430da23d6c005920906ea03c46e382a480173ed479e8fab00163b7a7add4731eb53a9e07e823b1d0d3a8677f83210342014c0ff81f9040a455c07e8fdb040e0424160923d287e51d47538e971d1e3a8473f8e7106f2026c2c0805102c6019480354759ef61654904947316a60f4c7c2547381e23d82904c0f11f392d4e15a890916a62d449258dec9dff042477f4ec784721bea756c489270d399621a9208995317fc58a4c7998ce32a463c83e718a907260c181c89cb3154c24b81cf0a5d395e0788ec682cf395c0b3816102da3ab272bce5702be05a47324e579cb2395aa2dc5072515440e92c8ca6980f516c43b8437180d198e2e29102801f0dcc04d800f0cc537166e2883aa8e3113c5d64ea188de3a826fac0392785050601d8a34811f0de46fa406d8062023c0eb80a30282) (q (ReplayFast.packedGroup 6 0x13bc30782e71ca2167c2d0874122a934be69785a12499395e06b8d609ca710e41738a330b3e16843a0911e9ca347bc8b54e4f88263c12726c077199e056c19892409c9701e400f83489c93151c29c89c89c8f123c9ac4d71885a35c271fce0d17622c844e28a59085a0a7c6bf40e981d21372719d2b909424432718c1c50e591a5e148822b053e17449b68c2d0d2e0932715c42d23190a362e8866285170a443b787790d8a1b74146828b056e04840e1820b212e217a074c0e90e85247627984e5123938862a08545178938362fe8bb89c1713b493c4df597424b645e346db842a1b6a35ac1c30d6937b62a685969b8f17f47fb46c185ee1b02070c0e12629370631385909b7309f431582c49b63156c1214da99ef23c942628f869adf15145ba4d378c560b2268dc39725713466061938899fb154c2974cfb8aae33e266ec2951b71335e30d8596991b158c92e4c2386ea0c5a5d2c4e917492f362a9861e974b173429b85631af92dd62fe9364957f0fb46e08ba4946715149e0467787d24e5c21d8676893f127c6974a018a8a120480f49e58522515a4bbc29f057122369b8817a8ed7039483693b28d1b14e47e142ed85da338233bc3e9217918de21f8d1a899f24845e684e7178d086606f827d206e086420582310d2a41441fc80fb0221133610482c0805316fc2da802909b50b7628984da8433037c81b85c104fa086416e83918d2a046a1b5cabf07122b1218dc97d0536204216ed43504f74e541798c8c843308bc81b421785fe4f720e3c447079106ae20586cc82df0a7c9b98e0b28c905b64f289f307d227a201cc03900bd059e66990cb08820862084c43f075503be5ca8f8481d31acc9a0406d80da4b7c89e8bc480db2f5c89e84f11241002e01d800b00bd015607b825a801708140ff896f00aa059c226847b00da03a42708109111a00ec0d08053001648f427d84ff099a08749e580df01ae0c6c0fc82c101de1dac7be85811e9103be1bb816f07aa0b74008400b80da059c0b78055111a002c0fc9157040e08fc68c837702da0f5400880ef013a026c33b8ef112ee3bb20b6c16d013a2dd20b6c37702de013410b8ee10d1a3abc75d858100ca33f20b3c055111a01b40b6834b0356071c0fc915703fe08140b34011a7fe00441b5416781d209ec68c816684f7042413d82dd813a026c775427b821203a466b80d706f208fc10b804d19a6350c368868d0e3e1604381839108c6117c7598ee322763b720e3c16d069600ec005806d00aa062406b8cd301d2071c084891308c2388210bc0631401071e02a818912de08e426584cf038e18041a241c78b860b746fa41ab82da0d2c4b7888d00aa01b400581ab099a035c66981c7042e03c47d383571c65085e7d183571c55071e78483571c1906ae02a8109111a01b40fc81ab22ad05b60b681c700aa042403680e9007606241039157122611847c541c782da07e402a8109111a01b40d5c1ff040a081c0d58f87047e042468c809d01d2059c0e3821706ea3df210bc04d0c6e430405490a71dc2500475a41c780ca018c76041ab842e3d8a0b6c96f111a01b401d816d099e132c0ff81f901d20624102891308c2071c13d81ab14652dd604d8eee82db15844b780550212223403680e9007607e48ab81ff040a335c0b68505043a156406680d70b2e04b4313816708be09ec519c04d011e28ca13dc06500c63af20b6c06d01d2455c102816d0bb609ea0b6c88d00aa04248ab806d01d225bc66b820503fe07e40d0850b02da2d4e23084768d1b3b1472b8ea882db15849be942925f60134029845f0d1a29240b68a33011e019479a4a339eb23d7c0788ef28d1b50a488192590d1a3282007c469001d25de37a938492df002c4468326922b25e4510820d16fd223608580548ddb0fa4638405580aa25da324c20d042a287a2ddc5c70b92311a154c5cf288901560058055064e043c154457f8ab2432226ac407068710fc1e443259f9e0f1a0e5cc7b16aa08544a94055a13601520bfd26b26ad01560c4803b099a132c27f8501099e0c94102806d01d2002c0d0805303f20d744898c8d08c211ec0e3817f0396085c7d9809d00aa3c3c5a98f9680ab03c41ba80551d69085e48a8ef4839731e42c081cb27f629247258c231ea5072e1e983d11eb1071e1a1813482ff13341028189007601b4074891309f6118423d81f906ba08740ff93cb064a12dc0bf8f151dce3d8c7d88fbd0132018c0e5417f864a03a40bf9437068a071c2c08f551eae3d7c1ea93fa82ff03a40b384d502fe085c6e2834b19a625ba26ad3fb1e0629247298ed502722232154c64900da03a45198114842f013415483d51dc63ef410b8f5e85533b6c7d88f57042f018c047417f82fe0f541e88f9082ff3e4c1e98f9a8173173c957406d831200ec036817f01fa040c154823d017208b49ca820709aa03ea0bfc06d0b7605fc0fc915703fe081410385f516ea04248b08d431d120b0410b8e8f1ce2397c376914a842f0b0410b857f1ce5085e10b8e6296eb05fc4bbd09b22ad1bb67358e8f056a39fa2bfc57f16ea1bb45be468d9bda158c4ba417f82fe01b4085810f0c9116ee03685ba8c9300a411e45bb83f2081c2ca431b8bbe19220bfc06d00160c9a036ca3300da455c0bf846306361a342f0845f0b7639a42378e9e925f51041e2468d8636) (ReplayFast.packedGroup 6 0x10b444c4235846a4d5242bc1af269521560698324902b17ec65b47b7997613d44b44767a57a10ec45047458e8a426a3a4cc4509ea24f2363c29919611afe1d392ba8b073a2442a885a89430b9c25543f5821a2f6a0acc3f51a8d0436086825102b10e461cc8e3285cb128495c425184fa4afa0acc159021a3a6c1728a6127ee2b245e48867165209445df81750721094643385d11c1a160c1f281851726151421e82510cc50e461c890568b072ca443385d11fae45bc3b784090d8a06146fe8b93027e15146fb41858c4e0612172ca610ba20b940ac93f70b8a04347068ac917922e8c4338b2907d210ec5d6839128ae1b1c36587710d7e18447108c9d26da14e42708bcf03422f542ee938c872304845dc42e582b24fdc74d810d14c20b944338b2922e62efa172ca610c4e17449fb85c51c1a2b245e48ba310ce10ec6fb849f0a8a2eb45c983ff030b110423e415982b208640c2425189e6248a0a0c0d704fa356c0a0811a830b04340ac818504a22982145c0d704fa356c0a0811084a317447068ac917922e8c9838bbf086617a43b78251139e2c7c1128629124613cc7298b9327ce01dc84642518526419a0c2ce7102b2043453085d115922f245d1822b030a110c31485c51c1a34ec4918bd509e6120c2f2876f0ece0e645dc41599d3629840ac8ac9165239c4128903b22a1094614884471fae1dbc362903d1bf905665308e9b021a17447068ac917922e8c594829104a24c1c5df8fd708661dbc92686c520ce15146fe89cf1726047403b844902b109462218627052217147068d3b17aa14e4128828d23ba184427986430d961a5a128c42d177104365ed806d021a086453082e51592094474d828b07ca160c1c8876f1c41160e74d82af021a217c73a80df0a2636aa145ce9b14c217441728ac904a217943b786c51bfa0a2c1c8c6c51bfa2f644338b291a0204fc67842e580da043410c8a61021a094456480e5088e3a6c17283e50786071c73d8dcd0b720d9475082e98c5a3fea172c5d1088e17943b786c5232637f2142c1ff09b109460868ac905220864594418587ca092a086cbdb00da09440c2810d050a2b243c1941f1c1a2f245308bd917724c1c433853f024219cc87393191b710a1653085d1283e0b945e44251830a2b2414a8866830b01b45ed8185021a0a1413e825085cb38345ec8ba31772179429f842d21c10a1614285d10bca0b945d1941f1c1a2f647158bb885cb1dbc36a870f1c1a2e6c5d8842d0732061c88680d11706030c17187691ccd0a16a0f8e0d14ba29645cb918c84a30f9406b8390830b2f6c0868e210ede2f240c282510daa183c3068ac905260a145d18bb9139e338469491ef06620b8c6678b92830b04340c2825187ca4c1c125c27d01ae389a0c2ce2117921dbc2c18ac917722e8ca0f8e210ede1db42e886bb0456092c703825105261c3c307860d026e383469491ef26ea0e640c382e305d20b940c280c3102a1edc3a448158ede1b544e78769889239322c1c6d50e1e183c3068a51144e29544468d2905260e640c3844905c626040618e4c821b01b4086428ba35a2ec2086c10d1d364fdc2c1878327ee3a6ca0f8e0d1c421dbc5c186c50cf20a2c29f8769158a2ed494788628f0735c475288568ed3297451388151d063402145ce9b283e2e6c5e28b21158229645d88e3f04560a2a2c1d41f1c1a2e845e38bd714be2b1c5db88651ae214fc3b4410d821a0f9406b8ea1260d043674d82af00da144c2c183cb1f3a3dbc083810f021a3c1c7478ddb1caa024c3c14e278886055c83281149c43179c2e88a60972f29442168a5497071dc43b7941f1c1a39a433c8e63172e2dd45c1488d94a229743a08a4e8b073a6c157851300da22342c1885917b63dbc1f293f71d360abc58d82a90bce1de436e82b9047636ae72a81450272389c76c915f19a2044a2c1c51300da22349fb8e9b055e36aca0f88671f3a3a945ed84171d4639dc2318e211cd2399c3bc8441201e1b742398fa11e0e059404d837707161c24345817d056e160c5ec488d9d360abc4468f9d172a035c750488d81ae2232733ce6727422f1242cc85910ad3a9621d8431172d3a8e70686790ede39dc5ed4e9b9d323a6c51d4ea18886336474fc15722be3a768328112911b04dc157841708c6110c66c815722be41945308e9b1bb639547478f07012600b40b0888c9d373a6485f8aa69d332b2414f8a609d2f4a548ac4e95885e2e22749c4370cc50f5e1f583d69d2309cc7424bc189da2f0233ec67d084d3a2e2a3924c9d1310c421e8b8690ab10bc42a4e8581be4142060c0c11bd2009a741c8150862295242ec85d087a10dc5c4485d90ba10d442a4e81878e39fe1d283a3032e400a73ec23d032e06442e092b5272939a67108e691715387673e8351069a387273ecf7306ae387a73dc44707860f241d183110086057273cc0e5038e4514024909e9cef4e7c2f24e75978e2c846788a589ce716f426f4e71888e40e406c913302ad216643283e910b139be2e786629cd705d487a43d7889e0f5a734c5450a7e2e3a673c5cf07d2339a41ed3f5107a0a6c4d54e678a8e14fc4e54e63885a10e45c34e61841a4d0272fc53b20c5396e2a28539171916b60e28baa893f173c1cb822b1cb6127624f849d094616b272dc5cf072e33b42f2876f0e1e4ae425090bc8e83)))) (q (q (ReplayFast.packedGroup 6 0xe2452b4b87970e3a545d74863888e039499c8b9907851f8643184f50fc1218e5c7843d10c5271617c801d0bc6138483785550112485477f934f061a270c0ca8fcf1e2a20f446f8ec7273e178c0448e0d10ba454492649c3938a270c29d89c8938b14f42a48b8c8fc31f8421e8918913b39244e2853d178521de5ff8877085e22725ffc43d08622ffa79ed42b16253bfe2438efe9c2f07140358e1694cb10f42188a649e77226421788709e730a6c4db4f3588622fea78ac21905f13c464ec843514092ae657d843515a10be617c8bd909ea248a4e5c9cb05220a5c4d249cb937a0a4c55c46418ba217a432089ca97a3329c5b38a9114123c2c57f49cb8b4e34ba47cc8f917a214f44e548d7803a235a47cc5370a86272246bc8d714b90d2621d843910ed0be65d1801d20de0be446f921505c6178c044834891bf065490a84870bba3c2415793b50b860ea437d45a78b4e0ed2319c29b0532230a17cc2f917450c3e0cc906e85f30be41f48bad09c241bc2aa8629032a0c3c90a8049272609f49ca42f9a0de485417185e301120be41a4cbad0cee219a17cc4e120de1554314830f0d2a121c2ee82f927263c247fe83490752170c28d8633036e148245bc43b23c50c3e0fc93ce85f313846f784e120de177490a804905c6178c044801d11be23e478482f9116e0c3c9da820527250be62aa82f906920db247cd06f247e485417185e3011242744ba85d111f23c3c926853d11a53c3e14a82930fb523e646087dd11f214f414d91f091bf239c45f88d50a7a0a4c8f888de9e1b2dc465b8a13160e3c2e0e28dae9e13138401449fd8bfe17ec4d149e7a50e279c21689fc9e0f0be49ee493f927e13b46264edb979613b42748eda9e0b51442a094629e070104022815c9dcf0a5c14888c109ea26925e5cee717953c069d382ff0916021a5c3c43508562e1a77fc30927b93bd67e783c09dcf14dc2a18a149dc33b8461e843517d13b86219925a83ab3f3c763401d803a07547738ee09de7008ca114ef188722ffa0eac1d50bbe13847ec493f927e13a44a1494d9dde13a449f83e912993bbe4a183e912a13bb630e861908f93aa6492843d0fc92ec621c87e29213244448289071d52242250bc4ed142d2566776887909d22ec44ac487990f22572776c4f509da328c1f68c4c9dcf13d4771c4ed19893b864bc84e912e13b7e2fd89749dbb3b7427a84ed189a10cc6514edd9dba13a44ac8433127d3b764ae843312853b6e7e688ce979732fc29e8a16923f178c89f891f09da2f2a76cc293118538ae63384f50ad315a47154d339a66234a76ac7f109da22d2769c3fb06593b1ea20935c803b007431384e103aa155480e4ec580360c34590c4e1269e12d42de85b70b622c825f7c0d327650e3e1f683e917dd00760ea838f003920be0ff882e9d8707dc8b44ec18fe20a6448b4ebd89c23af21c7c4e104e606740ca838f218e0bd49ca4ebda12633dc25a4ebb86063dfa75acca509da257a246c30308161232759c5ff15cd1d662e283ed07d21d647f58bee9d5f313c2768946871f0e3c0798cf695b32b641f58adc89af177c2ba81b109ad369600590b69a2b30fc1f58c2a801b00345a583e9167d24be8bf83ed24a91d668dc887e803b007499141f5a39a07d2246c4e1269e12d42de848d125d0e3e2df838e87c3086420b438f8b624c7a137c44f1949096e2708dee84a708141344117891a510202ac3f90eb100762f181d50112155490a826f04b6012424385df09c200749a784db07c606bc0138fcf288204c41c7401d8092121c2ef84e1003a0c3c16c8417172a42dc00586351ace405402a8253022d096e0ea921500920be42ef84e1090e09bc26d81af004e178c1848b95082e002c31a80b304b609cc08b426f8bbe03dc13783a107f20f82137c1d504de138490a8049061e06c49c9426fa42a012417c83e3090e09bc33485550c2646d2137c0f70bbe34546d2826e9d5317ec8314499893202ca753c29705322012752c43910e53a8e4db829315652ad64dc8293156939d62a2937898830fb473a8c409d1f1394279929d17630fb449f4b6b96d613b448647f78fee2ec473dc2950536264a73bc025003e067a5f1c43d17c539d6276893c9ce328641498b0c923b24744ab41d583aa39a664b896909da32ca64bc4e5178313cc4b8491d89da325a48dc91d1782246a733c62909c2088c9e74e4b8aae392c1b64e63886610e44944e5b885e21f272ac54d0ae216420eace9103a9351e2e186170785297e14c882c884318cc21041d5a0de297c230906f14be39546a384e108f617a43b7870f03aa333c71f8393086642f4171896f92de0caa72ac47b0ad939368298c109c7f251c2798c488adb15b471584f31c674b0461b4e2b926e0fac49d456da3b20fa41f6856c9c4f065c89c4e21a54e284a6edc297133936ae946823c9ae3245c2798b709a8f173c667d2ad18dd0756270934b092607525e3c55706d92f1622283a31f9e510418583c897172e2c72d8bc2976b00f40894bb185321fda579c42d08662bca5cdd3db16ea21f25cbc6270aae16425c5ce5b0a762e2a5c1c61d0c36164a590d04b078d2c7e2178bee893b10ec24e43d788560f5a3dbc7b7158b13cc2778978893b0e5c24e4ac18bf630b252fc0f709c250fc2de81b1269529662a48fea911b030c84d485f8876) (ReplayFast.packedGroup 6 0x102c1e1840b2862510212dc3bb05f2096c08b8d9906020bc4212c077089206449a143bb822e0664734825b05f24fc408b8221022e13846f782f903323d0c91f85590b36184c2b68a6b1c7e2fe46b88ea90ba23f5c148822b23561dbc9268e070d8a1c3c2129457077642f488690aa970f121468d4a7f87d229fa52dcd1507da31a22b6c3e509c215b42ee8b868e670664734449d8a8a2f9a212c4a31c99096e08b8199003a2fbc154811705f2171452d825b0e6611ec7a1844d242e29ac71f8ccf1ae23aa414c822b084a0fa424e8c868e672fbc2b6811704b6296c90b8e651c7e333c6b8839319ce19dc14c81750e66458c69584a3190d2fbe08b819905f2045c7348b8f89c23f6ca1f80f50aea389c8df4ab58b72187a4d0cab5052e0a444d04a95832a3af24dcd2c51d45168e54a89b882834764719411789c2168c2aa932f05f2045c2d18bef188248dc5fc923f028200745c793111ce213b4469829312052fbe2aa844726de0c0c76285bd17de33da609c53d18253a3e2df822f046239068498d249883168c08b82f909c20bfc9d38be38b7e2dae8828327151f043c1954a2581ca4aa24e2c3991c81045e27082f9022e189c96b861d203926e65f1888090972f94441411798820be42d1811707ca138417c8c410282212c9028a24921f3a9c79c88489097155c2228f588d9b2dac27284f3121d045e270855526de4d3c08b86cc878f27141e347db989e0fb465246338c661f7c14b87da900f26e44038297109526e614c829b137129e654783ed14f138868748b0090bb23e442e4df79e1a2a62620c141171e050417c85a31882373686b8f009883473c5124b8f9d6a0fb475742519d1e178c6208250944b007492785e90ede48fc2e28ed5246e37dc33c891d853626a22d1c1411cd1094694e891c82830be412893f105f209442d184e102820f945c780e50517071c8668dcc828309442d1844705f24cdc00e8a2501ca4aa415481410bd21dbc36291d1247e0a2c1c98e2114d635c4754924d21d248aa78ac2931561289612885a30f4a0be22d1c25105f24fc451282f9232a2fe42d14ec794de10e453e4e67a7fa10e45378dad9676337e14f8ad6975f304421c8c48944b0be412893f10b460e4c2198e3e8b4709442d193f105f1238699989c091bf2a4c1f68a7c917f0384989823c8b47050445f801d247e168c49788e111be00342b4816d052e08349f78f571e29168e00e8141117e168c46f8a2515a74ccc99d89c0944b007415485e90ede48fc2e292370cf1168e91f91d11e86168c2e8828b249905060a085551ccd239e24984da851738841498ea88283007412882f924de0a2c0a08403288d2386569839291ab235414b829112f92356512829312fd22fe7ae82f9232a22fc46a8ec705262eba46ac2970522337a45fcf5d05f246547a185a31ae23d541c945a38b8a239c45f88d51b5a0a4c2d188e09eab38fc1f68f549ebb155c1288629262e3fea7adcf5b111210e443d4f5b88762d4e21e8bea916f472c21d8439107d0db645b8a75086e2062128c25108520be41b693371eb618dc5a94f5b89c2155c7acc2fd24720dc2732d217087638fa5a9d20709e624a67328929086e1f8a1b6c25108520be41b692d7239d2a5621d843910e10db61b6909c84a33d6c3fb82508eb30a647ac425185f209448ca9237003a3d6c46f82a9266e48fc3ac8b5324991d6615485e3152a4934a038d150ad208343ac4b5387ca2d4a7adc25105f2485418382f504fa06549ca4f59852e203a7abc29f27fa0fb45804f558ba248fc9268fd70ede3c341cd8f538a72287278ad3fd07da2a4a54ac5e3149a1744a04924c931b2a544c5853913192a5629e85471529094690b82f909c2094478a90c90c3a4b5a79fd42723d22db2128c20b14b6094417c85c50fee3d0c79f8411030a35c48e88ffe9e870074a0984f31ae23aa414f88ec9e8301140134f1584a21fdc52d801d0b8a35c41c98e211d523c540ba82db24760a7c10688ec9e7f094410585c51ae20e4c7108ea924763c562a38eff8a7a32da763c8ef09e62aca754c90309e62c1a725c57509b1238652d801d0bc6239c45f853d1532493427988e099bf2304279899e86db155c1b68e4b19bd235600e88d509e628c274ac5a9095129ae00e8a6a9c9348d44524d4785ce2cea5ffc5fb154127ae94d89eb0a7a310a531cbff14c610f440c4bff887610e440b4bb19d5210ec5d84bc38bba42da3b3d2bd0ece30da5d7c9b709e6230a45fc01d131613cc45f4b8f85fa0c9a5c3d1bd00520c9c136831496e713841d09435287e2c8601480f525752b4e1f68e3e94d723b42798a9894b717ec8d2881491cf007454a84f311cd0be617c9322942b05d488a498194b614f44c049c581aa2c8247cc5490a76285242ecc1310ba29aa46bc29b0fd514962b0852490bb276c5998f0b15a51f86219924c861f2dcc29e89b885f30c3c70682f9003a178c27089c507ea23e477f8f150fc2218c1f288d70ba210245c3926524991f8627082f9003a178c4e283f51dfe1f8417c89c51e2a217400e85e307ea295c70688f9107a4e7c9268b8d87ca297606f843f228a4ce45cc4a57887e1cf242ecf15107a27142f184e105f200741fa8eff11f2383442e8a570ba2493489883e5003a178c1fa848705f217741d08f0901be351a52bca5d149e)) (q (ReplayFast.packedGroup 6 0x740948bff05f21234270805d09d213d42928455232a21e446d88d920c62372246c525091a0be234bc447144914ce419843715f504a6094852582060172094c05d09ea3b7c29982f90a4a4b2c30e93ed09c20c0c8ca805d09d213d422a8129033a374c0ca8fcf12860f9449484f5003a1fb2299c53300ba13d476f464388720e3a299c2f90a4a465402e84f5025214cc731893b086a2492299c2f90a4a138402e84e909ea115409485d10b8a19e43b785e910f215a2292c2f90a4a1236246840b01be187468e452580ba13d408b82f909d21154094896b0bf617443e544558a6e25ac8ca86aa88a7314c5738b4921d227c2094c2f902520f1e18193eb20520e4e06a83a31ff904a602e84f509d20be409489710886035c66c8f030a6504a602e84f509d2190c4b8405d822e04a454b801d022e017409482f911d20e4c75d8b531522465453684350a490e4e02e83c70db104a63f5812900ba045c17c84530bf6512c1c985d108aa036481d92850d2e4d1c3e64455872611543f08910918f1384014926e8fd704a42e8805d022e0be427088c71d761fac8ca8ee10a4a21e463347eb80ba045c48485fb0f973b744ac924c8c1309f4937822f0462067475e86190c1104a62e8805d022e0be42e287cb0fd604a406f9285250621dc75886790ede17a44a6873d0c2e2dca3f5c9610f9701741e386d90b8a231c48485fb022e1fac02e87cb086e19e43b785d112b217a2376c42d1de101763768a570dda045c27085e312ba110c49f84e30bba0174781819f043a239a49fc1170dda255c49f495d8c86045c49fcee312f11bb6376811717de25e2376c01d022e4b9c17c8411118e1bb406b844310c63364781893f0a674654299493f85f2045c2708a7f127e24242fd906312b60bfc5f193dc8ddb045c2e288c7078e190c37687eb127e24242f4843b0bf64382292c117118e0664941924d022e4a0c00e84e10b8a167c2e88a6b153e263c51b852524ad07c60f8807c92b724c42768c1492a3285c46747cb92ba13b465143c7822e0be41818195033a3f3c81483c7003a13844a183f714d60f9446387cb249a17ec48443c78852301c2ad83c692870c0c1e28d0509165102484c11712e613b465f47cb85f20c0c0ce81951f9e40a4463811709c2121c8ca8d05180e0f943e548c7822e0be446381991db5231e8ca884b833230623e6c93109e6303234bc95109e631aa321c4b7022e0be400e85c50db21f340cc91951832212c4ab894309ea3b7c5d886110d96242432188db1282231c87488f48c87171430886cb0c8630b446e869711ed250e00e82f9022e1b643e68957109606648ca92e72506096c60c85c50c224934365894292af138443c494392860fa46288a7b0e922d1a4a1ca8318ea2d44453c9f921d22bba3e6c7cd020713d4277896880bb040c02e47cd822e1f34453843b12233114279894290971044270827d10963b4c31c484b9b721384005820909b11f3608b86d905f24a0c270884b0f99017627082f900521044488823d00ba064407e891282070be4208891100ba040c0c889129223138419682f8909700a47698fdb287e03f4081823c8f9b007408b92e70f9a2e3c92647cd822e512a3a4c9ef21d22b9236cc4e10e9221e417c87491e121f3427a9195022e066460c884b0b8a1b6413e823d01863b7c3378711122240cc4a34911924e0e244a447ed8b8a19bc3b890dd249a174446e46d9822e0be43a48e2b0f9a13d48ca81991832212c2e289570db219bc2fd895b0fda244473588cc92af00743b890dd1fae23723e6c74909c21f3443cd257040e2f0a3e6c01d022e29ac63382f90e9246540cc8c1910961f2e941924c8e93212c08b801d025213d4277895712c61d2447183ed149104a64258117152e174422985fb08aa493422981170252459a22ac39310f20fb42798c4487270e4c64d4453822e32d427989728253045c54b82f909c231043a48c9b08a60fb47eb84030eee3f6c014871d233e50fc226935b21a24d9c13e812888a7045c54b8c4112ca326c3a48eb1069613846338c6b1fae1dbc3bb87790e1e1c7436e8d4b0186114c868827d005208f2229c7cb0f9a326c0ba935b0576115422982132301310608b84f30a7225ca3f7d2fd0b851fae3f784e909ea1faa61ec4111c7530e679d8be5887a3cd253fcc7109da254253ac62b067d29c65388a7f14e929c61f683eb14e12d4e54883ed14f5229e9d588ac869321b45a98348914710c45ef484b822e0be48e7884b114e465427787669097229c274884b086610ec451484b987210dc441463b90962f9475246058c0a221421c88748c0b10ec21e8be686931814307886d1cb618ea12dc34904b529262e893d691672a3421b88208d5714dc35547ef8fde13b445948e9803a29244744a97803a2a5c27988e8971f3bbc2798b8e97df13cc65d494d929a13cc4ae83eb12a119de173867692c3045c4b0494d99360fac63548a7914e221c21b8c3c914f10cc21d88a68ddb253427686ed18992e3e62283e918d52a6e2e785d1150129ae2e785d1150529262768a9a8e672fd429d8c74872713cc4ae427b823602bc08c425b97d210f4443411784b61ccc08b425b85f2045c12d8191032e09ec00e811709c237bc17c825b055e15649658f43032e06447e7823b27d2102c5c7845b14920e4a2b6cfcf0777) (q (ReplayFast.packedGroup 6 0x26b25b0c99316b7037c2058303078a42cc5cc4b4d8ba22ad602e917c955b14e45b843678bce1dbc36a873b01be4a1426e8b4c861f0c3c2fd85d100ba178c1b38993155a035c4688089156a35846208663085a2d7a58eca971ff92ad602e85d1061e264c46885e301120d9c55685fb17fa2cec21c8662955f155c68982af0d22020a26ac409176a071a246c4d5032212321b3c30f0ba201742f3876f0daa1d2c4c9830d155a2abc58d80d716aa1dbc36a870f0c1e42f41718ab50ab6110c0ab811d06ce0cc46708b5e956b1dbc2218157023a1b5458e925316752abe22192d70822035c0ae81571ac6044c0cc93b7287246541988b7f25a6148c5ad4aad96920c3622180d90812486c0ab81c71ac60c3485449938ba201742f3876f0d1a2dc219ac5d122f90c3e5b4830f16c201742e88ab5001a17ec2f18335163210cc53593d713262ab40448b50955b14d42f183971506022462049938ba217ec53585e301122ff2187cb6100ba174455a800d0bca1dbc2e2830f167e2d2c1cb8993165e46545b1848525722ac24c9c9930bf6397a4c9c19911c33c544da430f96c201742e88ab5001a17943b785fb0b8a2ab48ca88e1169229ac8d4853d061e26c45c3899291c32d8455691a911c12ab65b0805d0ba22ad42fd8335155a29ac0cc89ac955b17ec59e934916550cd65b08ab519ce06645568199026e0cd42278aaf052626ca673c19914492a0e03b8a82955b2ab414989b096c3017455a800d16e22c5e2e892ae956b174402e8ab51f8e2c5c8c74b59a2d62c5e7bf82e30e761b548218b58956b2c5c43185d100ba17943b786d501b22c5c0e382e31fde2d6455a8b6096b31e9475d8b4d96622d845a6905d16b12c5e2058b69156b111c2f18ccf011218b458b83090ab62ad46d14ccf997e2dc2592c3091ba52c5e5928b16997f174465ac05d255d326e3408a9898eb17442fd866287274ee4184839319852c3e29d828c95e72bcc4f64a1b919a4ca44b9c4c114360ada41bc9a3106e2c3a466c8cd12e623f4108935295e7130414f8ae2893b12746214907841a27e243cc4fb10f123be10789b09187242c48388c311de1dae1498a6a85f71dac17d932c8fbf17ec2e287df12162bcc4614c718a7a1b1a460c505152e4cb242ac291052e2302071c5050111034e07180d319ed157622380890aba0c0c0c9819b10a931ae2ac861f055e504c6cd4c698bf647fc56f829105192bbe57789e498cf10dc0684c418a7a14dc4de4c2d886210bc43d49ad8a7a14ec4d64c079c42282a5ffc66327ae14f44de4bfd8a6e14ec59b4aab955607144d74849921e3cfc658884897df01744dc866297c70a4414b8996955326b41498aa897a32f9c5ba8c30978714ec5364b8f8bf6298c33c8b738a7a14ec4c14b53886a0a32532c299052e1ff240eca65102e2dd440e481185320a444084b0585320a5c3f94af38a7a4f5256acad513452bbe09c930a898716e4261489b8b82226a086c5e302191af614886bc92370fb472944cf9236133a0b7c5cd02dd297e2ce8a5e802f0ddc00b478781361e1a001c09300052b6e27d9256956f13ec5e14ab38c0241f254fc4431c9d2a5e2458f068b7717142dd425984b2511a548c3a325692a0e2198cf2950317fc9334a7f8bba377a539c5c71f491c0621e870094d710cc6fd44c38b7a130a52fc6031bcd1d5604c8754834f05940d3401782ca005a3c3c3750f0d28de51b829b052620d2524c2950fe528de4d182951011285e8a68a5f142d28963e589af05262aaa409c813053625fa423d0ed108d210e4d8829b1085285e8a68aac931f25ac4dd8293156d25ae14b8291134521064d7829b108120fe4b5883f053626b24b5c29705321fea426c96b13760a6c426496b852e0a64404496195c60a445a2495d8b6639ca4abc299052220d24a8c5591a9925362ee85bf09bd250e6409043127f488c63f493b808e0c52494c19723a52446676828d1f892426246902891d329bc21e88228c5f319c47443af8b8a120c6c783af0c5d23fe548843314f523a65e88433168e29ec62889ef1e162b92473c23b064902e602e8bd5179202e45d648e5975a0fa45d148dd915e10c464348db987610dc442485f90be312246cc83b08622be2463d21f085610c44544819903210ec216881c903329cc2188818915b20842188a88914329dc2198a8c8fdb47ec3f6489b845e51046f49312906f084499482b69067279c41991fb038a2bca419c7ed038a2b6c2158adc8fdb48c461d47eb8d8a114c658883a8f9b1f3444d842f10e91f36218843d17f9182691a8e49087a3012246c30505e651047e793e887830aa433142f98b8a19bc33187290b3e173c2e884a51501040e21483c107920e8ca20405d8206066402e4117836e3d2a02ec7cd0206017408b82f90fd6182424647eb85f2040c3e6805d09ea18243eecf0f0fba0a6c46047cd820606643e647e192a213a427a88ca8f9b017408b89cb09ea3b9c76c88ee8f970a5c4f846ab91fe13cc5824103822e178c27181030f961aaa3b4c2e30ed11f2e279811712f11b6606c844702ad1aae081811700ba2c14148829516de231c45645258a4a20cc14d899e8a4b0a4c14a8804825304a441982991565123624688370526202a246c2950536269222ac8a105322d82094c291052a212202ec01d00ba13a427a812911ca) (ReplayFast.packedGroup 6 0x174402e8d9503c107a606085d1001a01742f3876f03d245f4187c5c5216a0a649ed89aa83d303042e8805d22fa07862e88bc9061e05020a4c88913e2315c305860f21ea08440a481e88183250c305860f03c20ef406085d1001a01742f3876f0bf6114c21d880f1e161faa229c5d100ba179c3b786c508a5250e0f083bd01821744006805d0bce1dbc38786c50bf61fdc146853d08a6264c4d487cb13f520ce02e925514ca198a3e5caef206507860cc83bd0182174402e81e10f9610ec95788ae8f9717449578c4883c30ef40f0805d0f96250c41985390a6e32ea419c5d10bce1dbc2fd8832928711043138df3066a504c1578c6b1b4e043c1e647cb877a1f2c00648338cc61a3409447cb8ba201742f3876f0d8a17ec19a8129051a14ec8e2883317f604844f246ed8a7230421dec1e101821744006805d0bce1dbc38786c50bf6110c06b8157023a27941de8d61155e1bb42ad89e70f96250c198940505c62ba24f3c1e101ae0ef4221815719b22abc6b080690ba2003402e85e70ede1ab430589e7085a415450149e78c160ef40f080d70886055c5578d6119b201a406085d1001a01742f3876f0d5a41544f849438ba201742f3876f0daa17ec3e58ce113fe360c50147cb8ba2017470187cb0cc51bb606b83bd1ac2017458b8f0c877b00342e8805d0bce1dbc36281e101ae110c0ab811d13ca03043bc86dd0bf6178c1de88d10112066460c89430c1e462c37682151cce0ada4a1c5d124ca198a419c5390a762b421dec1e101ae110c0ab811d0182174402e85e70ede1b549578c11190e494c62441e181821744006805d0bce1dbc36281e1106606643fb894310563c2c4f2930b077a04fc2198802928717442f3876f0bf6198c29e83bd1326279c29e89f3128626724f3c175261626a24c9c53d0fea1ffc4a1c3970a310ef64cc87fd077a27a2453c13f0ff920ce02e88a70ba220ca453c5d100ba179c3b785fb066a04a433188a712862bb444783bd18c1250e1cb8b070a3317442e28518914f2b7ca2683bd110120ce95787668c5f0a6444444d583de0da20f0c4d501821744006805d0bce1dbc35685e31cae264c45388c10c5e182c30789e7106608440f048c181120bfc747850516d5229e4c9805d001a030426a8e570ba2179c3b786c50bf6178c2e2933d0cc64f5c29e88c11c0626944a188a691830224157941105fe14144608a8f1f3926568ca89949327135472b8cbf1bed24a691b866289ab0304006805d0bf613544948993133f2fe414649938ba201742f3876f0b8a14f429d925513a6265c4a1c3970a3336bc28c92b89253135499e800c89ab066426a4805a3a217ec2e8805d162e264c5f744d597fa03042e8800d00ba179c3b786c50bf6171406b84d5197e20144f28daf023a055c214828d18d214ec28c8d1b17e120162fd8ab9161e2b4226ac00d0522174465a8b0681830034060880503aa037c4029285087e10241e4830900ba17441718d8f26ba16e42fd8df3245a0c2c75388dd0cc50c2e21f80df25ca13520eac0df087e10241e4830b26ba0e8c0c881d4900b01742e880df087e10241e482e31b1e4d741d283a30bf63ff43efc0df26ba17042dc85b3087e10241e486fd18721f7c24689288fbf01748e88ea70cc51bf621f840901be39e40ae8157091a0dae9db92e88183037c0608b8706d514ce14f911086d700342e8805d01820dac5b081990bf614cc331853d0a7645fc3fd83bd132d14ce00680c1240a0dae06f81990ba201742f3876f0dfa1b142fd85e305f6374c43184471d7633bc1718309011204740ae8c1913ca01a4566836b06b6360c199899a820f041c29e920f140a267c1dec1752615030602e800d19ce2c5c06092c300ba00344a18ce70fbe2c5c06081078bf60a3429985fb0b8a3c2c14f8a0523922012060c0df088a2a440608cc307860c2c1d2900281832c5c2e885e701be2a44222876f0d8a3a0444d8e7d077a041c0c880c119e704744f28b0699cf250c5fec00d00ba1f7c2e8805d0bf62c5c90386630a7630423efc2990fbe22ba4a1c5d100ba4abc4a18df717c3037c6b04bdd832e3f3a4a1c5d1021a0c3e02e85e70ede1cec2fd8f7f241a0b8c1798049074a363c4a1802703220c3a42cc5e310b12f1602e85fb1eb60a325c4cbe107d62f7244bc5d10bce1dc43b785fb0b8a14ec9ed8b75051a10d444b4b85970a0fac5c449118ab6104417f89108ddb1bb45f4842f18652b3ea1690bc86d70dac5674a5d98724a1408649ab98060fac5f8499395723c2c788430fa3a22fba006c5d1061e00344c989ab14ba17ec02e85e70ede06646208853169239ec6584845885a211252ec40914b92c660c98bc5277126ae5fe800d13262ffc1878b1b10a606642e8805d0bf62c6421d89ab107a33b25ffc5550c4e141480e4bfd9326155400684091733037c8a285b91a99244680990cb06510036006830f0bf6174402e899312224f645ab87f70cc626ae29e89aa96af06644c9491181be2d5c5cc85fb00ba2d844884b99833226b45c3c30915222e648874b6183321fda556c05d16ae3f1c5b0805d0bf62ab44884b6182521f7e3069296801b264c187805d16c200345c393d90ba2179c3ba86ff0ede17ec0cc8bff03321cbc42387df2502201c8ca8389107d2e1e9ec85d100ba17ec0cc8b87176b1fdc3314b879b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189c1ff92e082070664081416b8a762e6a081c5d1020601742f3876f0e76003406085fb14ae0784758845508d60a3414c816d02d511ae52b8f5a88ab03040068a570ba2040c02e85e70ede1b5439d80d7109e04741d284550ba2179c3b786c5023a279456b4455a7a6494c64343a589ba31220f0c10300ba003406083ff0bf64bd40f0886d08aa0a341d286ec88ab17442f3876f0e760a640b6c16d10f5078600680c107fe4bd452b810300ba17ec8ff816b24020a320b5c299066a2202092d3f10111040e0cc816b020601740f08125116d07868e38c7482d7066409281030ba201748c7873b02d605b426e8b3082db4f4c094416b89ba2d02092c0c1020601748d080d7109e04743b786d51676497c5a441038182295c00640c1801a17ec02e812502d60304081816d125e473c146416d80ba037c39e8429051a474469089c2820717440818299052e179c401876f07da1cec9fa8a6501be348426e8ea68207211c1f6883d10820e8406f93911a420b8c6c7890e818305ac092800d0ba2017481d816d0182179c3b786c5020611541d281e113ad11564f490e915b9040e2e885e70ede1b141f6810313a207868748aca818305ac02e8125001a40ec0b685d1018105b651283ed11c20a446ed416b824a00342fd805d02d605b40f091cf051a14e429d84550332300a22ac3ed033247fa0f0c05d07ca037c0cc873d1a3e10a444b82e30d0230420b6c16b024a00342e8805d02da0a642f3876f0e760784235887f10de4f4c0cc845488d70a641f68335033222020f0c05d07ca037c0cc8d1f05c6363c094416d8ba205b419a8199283105b61f280df1a3e0b8c0cc8d8f16e105ae006812500ba40ec0b581990ba2179c3b7873b02da07841d883a51805078626e8c3682db0fb4235416b833205ac14885d100ba179c3b7873b001a05b40f0855909ba300a2acd3d315f5078681d8ab5186d05b609283ed0ba2003481d8ab5189105ae092800d207606645a69418820717ec29d8b52818317ec2f380c10ede0fb49868102824b00342fd85d100ba05b4092816b0fee07848e7923719d907862fd85d100ba0fe406f873d1a3e187430d8429112e1564676853d22fe30643fd8175224612c48ea416b824a05b400685fb00ba40ec40281e1133e01740b68125001a40ec40281e10ad23f5c3b686bb079614f48bf92551832265c462822b1c0a05ac42e942d157d15a62fd853b074a0a3421a89e91e162b720f0c5e305220a5c5f18855133a0e240f089ca82d73f5c3b786c50a7a49544cb829f13ca4c2c28c8e07073242aa092c199024a01740b58559962e225c608416b824a05b402e8299162e22ba092c19900ba003481d812502d6174465a8c1088d717ec8ff899e82d717ec2e8853b074a0a3421a92af186d0496006816d0ba232d4148860f08d6304409b8fd70ede1b543878c870732061c88692530666108c01a80a302d60492235d03b18910e962fd853b08720a320b6c5fb0ba201740b689ad074a482c3fb8cec874b05b44d6800d0bf6174402e903b0bca1dbc1d28ced02062cac21a8b3e874b01742e8816d0bf6003481d89ad199e230c2f287750dfe178c0f089cb2502268443c926483c3022420188790a0a26840d191571e5905b60cc8cce8207171433c8a6b08722cba060c5fb167e2cac29d84350cc5003600680c107ca040c0b6844103c20e4c0cc830f12222392187c0d719b2055c6b188d12799078600680c10206174402e85e70ede17ec0f0830f074a06ac23583e90762223c63889f4876317ec29c8d8f0762198a235c00d0182040c0f08c490ba2003402e80c10206078418789eb1b290e9602e800d0182040c0b681e1061e0f942e885e70ede1ab406b8cd9030a01a4916905506d727c41f489fa861f0c3c29c83bc861f395c2e885e70ede17ec187866306d60fa436383b11b1e223a1b5d29f18910c3e14c888907d222520f0c16d07ca17ec2e8805d01be451436f8cc30b720b8c6c781e106163a9c52e828d1be648b20f0c3e5228a0e942e085b90b66330c0c886fa82db0f942e8805d0bce1de436e876f0d8a17ec0f08199072605b414b853d21d215a4146911508d62b741f48aea83c317440f0917d028107a629c8ff083c30f942e880df0dbe330c90c8bc8820703040f481e102062e34187853d0a7649541f489d2861f003406081e907ca040c1a481e1171a2f140d5c299052e29941f487fe820707a406085d1001a01742f3876f0d8a17ec081816d125e0a5c874828d0c862b62081c1e103d203041f285d100ba17ec06f886316c2225c5c28195060606ac0818c190cc507860f480c107ca1744006805d0bce1dbc2fd91d103c20c3c1a4836b1066168c8068bb086d71cec2fd86c70fd50d2622180d719b20dac0ab430f8bf6017406f87df087e4bca0f0d1d10ba201742f3876f03c2365418741e9833203042e8800d00ba179c3b7873b06923ac40f48559105a2f1414c862f0fd70fa43f5886a905b17ec02e8d950fbd15660f486fd0182174402e85e70ede1cec26e83bd98920fa4637434981820f94006805d0bc615640f492f517320ef43058348877b17442f3876f0d8a17ec1de829113ca0a3429c853b238a04845fd43bd8ba2179c3b785fb0b8a0ef41f4882d05324f6c363853917e11fae9e9888e877b17442fd91ff0cc60a646ca888083c3) (ReplayFast.packedGroup 6 0x1744ab923f051a512466480ad01520034060805503aa48fc4ab85c5020631dc6298b1107d2127a08fc00d117102a605680c103a6003402a895702b602a40a485d100ba179c3bc86dd0eda1aec3b7870f0d8a0c4461d8afd04560a7c4f28fcb26da093415c8747023e072409c86a7206643fa188c05d02ea4ca467840a992ae174402e85e70eda1aec3b786c50b8a22ac44288a5106a0fb421985ff04560a7c4f28fcb26da127c12687470152072488580ec82b7178c06f928507e9052621d8437187503163878390815b0664056800d183502b6829800d183602b402e800d018217442f3876f018a052414c8605051a169439d8cb71bd6314a0a4c73b10ea22ac44281278a8a1282062c199018a041c0cc812720a6306a093c2990ba201742f3876f024e301460584371b6d049e14c85d100ba179c3b787710b8a10f45ba8db7190903162e8805d0bce1dbc39d8875033222ac2a28197032212ac7e782e327222182056c199001a2cd45b68545018a02b452b8b4505ce174402e8d90815b03140068b3516da174402e8b4f015a041e21f80df1d024d7424683a3032e0c42062c00d166a2db42a285d100ba2d945198b45018a2d3c1fc80df1a3e0b8c6c840c5801a01742e88b6514662d142a283eb0bca1dbc39d8197032212ac7e782e327222c8a060c00d0ba2017402a85e70ede1b1406b80c1089201dc0ad811d13ca2c42060c00d1836030400685e3018a150408381251991041e75893f1171503160cc80c1020e017400685d100aa179c3b7873b01ae1b14427811d13ca031481d8ae2820f174402e85e70182003437e8c530ede1cec02e80c5894232da060c199001a306c060903b001a174402e85e70ede1cec0838c991876151417380c4820f00340838545196d041e21a80c1207600342e8805d020e0fb496d89610cc5041e21a80c1001a174402e81072076174402e8ae312c24ef2060c199001a306c2e8805d0bce1dbc38780c1001a049c63284d31931049e2e8805d020f28cc65b40c18332174402e85e70ede1b5439d800d018230ec5f38c27093a310c02e8c311f920d3425540c589563262060c44701b2003460d90531d020b8c2e8805d0bce1dbc39d84ab196d02b65a283e91ca101565bd800d8ba201742fd800d018216b42f3876f020e049c0628055015a05241d285370d8e1d6414683b1885a227a1d2c00d0b5a041c09380c50182015405681490ba201742f3876f0bf622ec85686c68293174402e85e70ef21b743b786ad0bf629947018149051902b600680c1018a015409381070ba216b402e85e70eea18fc3b786d50d8a112405683ff01ae055c08e89e51d422b9c8ca92d315ea2bdc646899a815b030400680c500aa049c08385d10b5a01742f3876f0d8a0f2c2fd8453015a14dc34085d10bce1dd437f8291052e21549408995134102b609b85d100ba179c3b686bb0ede156429e9245134a0fb405640c58b5a049c083922d00ba190c2e885e70eb20e943b780c5076232d2321c1270c851a065358c068ab3174402e85e70ede1b142fd89cb0e9229ac57f90e91411049e0cc81268a33061c88680c30ed10ebe14c8291107504fe4f2813f0ab1049e09381070ba216b402e85e70ede0e9455a80c50a6e512a062c5fb0d8e22ba038c0c500e10e96060800d0ba201742f3876f0e76433c1d24127818217442d6805d0d01041e2e885ad00ba179c3bc86dd018200341e5810700aa0ebc09387f70206146439e940f19e2282c2e885e70eda1aec3b785fb07da29ac0ba80ad0fe91cf63fe89e913321bb60ba89768a3317442f3876f0d8a17ec29e90e910560a32093c0c1020e178c46040ad8d8a0a7c4f2930b02be1b142e8822b13ca146412680ad0732049a2acd3fd05710ebe0cc8106866b457c6e541078b5a030400685fb0ba201742ac833502061fdc86783af0cc614e429e89eb282e041a1d7c5d10bce1dbc362876d0bf61d9c415822b053e279487483af114e33c219ac5590dda003406081030b5a15642e8805d0bce1dbc36285fb0e7a0cd44dc8a6b15f643a4502473d801a40ec2ac84528ddb14e4961455981820034081805d001a03042d686ed0ba2179c3b7873b219e1f7c39e85590c1a14e4a098cf1115e05d464f45598ba2179c3b7873b219e1f7c2ac473d80ba17ec6af873d0cc51f7e26e87668ab317442f3876f0bf61b1c146829102521564418473d8a723122376c5d10d03179c3b786c5089201dc23580d719e6056a2d6c0c1001a433c5ab85ad0d0231043fb85fb0ba2017433185698ad22d22340c05d0ba2003406090cf16ae16b408193d90fee17ec331853d138116b634080c1001a112406b85ad07fe055c7508247287116b65ab85e301821a044608c41001a433c2fd85d100ba230c2f3876f0d5a1bb439e8a6b136a2ac42d68b668e7b003406090cf16ae178c34088c100ba17ec2e88c411186179c3ba86ff13964a04932919516ed1bb64d78b47144a2aac5d54681801a03043408b57219e17ec2e8805d0bce1dbc5a6884916811a065ab864381821124317c0d702ae16e66fc81348ad310ec422455987da4aba235d1a31b1d05b61cc8a8282070ffc0c240c1801a0304081845502da11ac60c85fb0ba201745da445587fe110c06b8cd903c3055c9db8e9c82db03040068a57020605b43fb920100ba17ec91b828c82db)) (q (ReplayFast.packedGroup 6 0xbe2038c409087e037c1e482e314ae17ec05482f914ae1bf4083815a80ab02b40388055001a01742f181d906da066446088ff023e1abc3b885eb049e179a08fc11f0866290c4c48e31145d047e4c28a3f1c6228aa056c055001a047c02e800d0bd61dbc02a8071015a1ab439d84dd148a238c4c58e61146102b6056811f91be433c06f92851f8902b621485eb015a1dbc06f8be10e7622cc82182e31d0102b63059297114101c602a800d0bf601742f180ad03b2066446a807125d6465453c85cd0cc614f40e34071801a017402a80ad033223540ec834b0bf6178c2f580d10ede1ddc3bc853d248e19fc38e86dd130a25fc3cd879d131223043f9817526b60aec15c837702e2027438f865100e225f40908986815b0c4408f800d0bf601740a5813f0a7202b20a5c11f001a17ec02e816c80e305d40a5807102990c4608f8055001a17ec02e90cf01be4a147e2816d81a214e454c411f80aa003402e88d5023e05b418883ed14860a445174311947e0a44515416d8bd61dbc39d816d09ba2a320b6c5eb0ede1cec188816d149a0a64346882082db157c541816d0b4211ac544431189ba29da08fc055219e18345f0811e849f4bac2e6919514f10936923866280ab0034126831100aa003446f405580ba003402a824f0bf603440cc8b728623093c02a800d0bf6017418880df03322dcc33180d10b420f941e08d211a3e0b8c52785fb0b8a0d9c40f8989150e0ccc38043678b8a3fe452a43118bf6178c75d903b1f8a034429e85370a76260c2ae8a6c849f093c02a42cb8332056a127c00d0332235202ac00d00aa09369249242838f38e44c440558bf60034054805d00aa034446f805d001a01542fd80a901a20f9406f83c11a3e0b8c64d415b960a204a02ac055001a05264088a4c823f003402e811f0532206c40f82cb1041047e02e924b06ce2ab202ac05500ba003406b80a90bf6034446f80d107ca40ec0e382e305f1015600688d500ba003402a8291023e28ac5178a31123628a209fd1eb14ed047e06b84471d020b8c81d800d00ba0aa46c78a9880ab28f402a8a44815b237c06840a98a7214ec53440559486246c51f903b1482492c1f58b591475003602a80ad0152076400692ce8153015408f80ad001a174402e85c50bce1dc43e680d70292182c30792dd17a10156054800d0ba2017402a85e70ef21b740ad813f109a286a09fc15b027e047c22085d100aa01742f387790dba1dbc36280a9001a035c0ab811d13ca287414b883682b702b409f81d90ba2015402e85e70ef21b7408f80a9001a178c460810312224bc40ad88b90722093499484c0849b174402e85e70ede1c3c36288fd0f96253a0adc5d100ba179c3b7870f0d8a20244f689a30f9627da09fc0a9246e02a4006815b109a04fa0adc055023e02b4054800d0bc611541a483e50822022460c89c91c1a360a0a4d0010619047e056800d023e052430481d911b610cc21d88a4829302a4006811f109a02b42e8805d02b601542f3876f0ef21b1436e81d9049a0a341278afd140e0a7c0a48fca849f174402e85e70ef21b74188824f07da22e40ba9115261623f2188c9a30dda2022127c88513da28544a041d981be2e1a0adc0a9001a047c42685d100ba056c2f3876f0ef21b1436e824d051a2b548bf829f1f960ae415b817503b22022126c5d100ba179c3bc86dd0bfe27f441a8afd02ea445447e415b823e003405489bb230a21342e8805d16ba198a08fc00d0bc602b405485d100ba263c08f815b0bce1de436e8c81118223344b9829f13462bf4236911482b72d942198435168a2c9459a411f815200344c780ad0bc6174402e811f0bce1de436e815b1182286a0adc5d100ba179c3bc86dd0eda1aec3b786c5247e0a3456a917f04560a7c4f28fcb26da093c15c82b70e8e060c0bb81d9210e0e1c4ee411f815200344c780ad0bc6174402e89bb16ba198c8c2854311822de2056c0a9001a174402e85c500aa179c3b787790d8a1b740ad884d015a22ac506811f16060a7c7e590e50293076415b411f88623212056c0a9001a056c0a485d100aa01742f3876f0e760c440568429049a0e9421d811e815b0034054815b0159093606f840908ae0f220adc1490ba2015402e85e70ede1b14006844301ae055c08e89e5160601542e8805d0bce1dbc36280d70292110c0ab811d13ca336403486ad0152003412641498ba2015402e85e70ef21b74054800d0292056c4558a0d193205d488a8962815b21342e880ac82b721342e8805d0bce1dbc188922902b50c462a38a1c82b701746db41498ba2015402e85e70ef21b743b786c50152003406b896b02922c0c40a8a0d053e27947e582b7023a0764331842902ad0526054800d00aa035c2e8805d0bce1dbc362814908920c440ad83a508662bf48c989e4874b174402e85e70ef21b741c8caf31281056e00680a900aa25ac2e880ad0c06056a056c05d01590c4606b81490892174402e85e70ede1b14356873b1522226c8828a5f02b6182c25582e302ba0f240348cef023a2794126c9a3212223f20adc5d100ba179c3b7839b143905268e8896b190204fe02e923f051903062f3876f0ee21cec53940ad94be198a054c199015a030400685d100ba02a402a85e70ede1de436286dd03aa255c08f8149087604fc5714149801a32dc00680c100aa) (q (ReplayFast.packedGroup 6 0x4440f88154845f09f405c822f047a07e428881fd129908be06b80b482db02d40b6926e84531764840416d847208bc0cf804104624c0405ac0b504fa34dc0fd8db9016b09f40a380b90e4202e4364827d016a18a41648223016b02d4288827d02da0b2c11e8231163a0fd20b6c0b50a220b2c1fa80cd163902d605c85dd04fa08a4314816d047a01140ea80b50042063c16c84db0b1a0b220b6c0b90bba00a42df8629059216340b642298172177413e8229047a011405a8195031e0b72114c27d0596086405c85bf046200a411c851303323ff458482290172177426693bf058108a62df80290a2612c4938833d213a156c114910106e2186c162829d12ce1fe441388611fa6219205ac239016a033495d42cb85960c9216ec18905b90be67fe934f0c3a4ce2165c0b90e4202e436482ca85b3177489c84de85970864314844b20c20fd2142c29b00d64c9208ac601091e17e435f802681731a5405c40fb81f6045205cc0b90596189414242cb859602e41f0862b05090b2e05c827d25dd0afe5eb8b9107122ef2142c0d7059502e610c80b884f715c4142896c83b348cc04191cd2119052e98981d88213116c084411b823612ec25e8f7c82373c8425c8f2a81731a5405c40ef92da4df428740b981de046c18680cd01b609f405c854d1ab615cc1ae818b05662c747e8411b817203bc13e86290a9a0b2c1648045019a16340fb835c8233062c1ae410986163e0a077c27d05f2052c6ac80b90c02046c13d811904720afc16480ef058234dc30c8261172a04240cc8b1d05b20c4a084c06d02110afe17c811919a209ec0a58d59017244040fb82bf0912153c58e8366857f046c022806d043e0afc0cf8497205a3bb45ca8ddd21b63c4a17cc14b1ab202e420b8ab31a6e07dc17c84890a9e0d9e698877e85f3356420b80b9156601b41f282f886bb0acc297414b84fa052c164835d0c4a0ab4077414b84fa02e430081f702960d9c28985110efe06540428638829709f40a5836783f63552186c629059709f416582c4817309f405c8629061a0b22189c045031a170c825848b033d0c3611180b885ab09f46ad42c3a45e33b215fd2b1062507560fc8205058502e634a80b881df09f469b84170c7102e60ea830d017209f40b5827d01dd02e6186827d0c7205ac05c819503aa178c288827d061a2e5431a84b1010a0afc16482d5064b2efc5c9838917b10afe288827d172a18d425784b103f20afa186c27d03aa178c0a5c16b082d042613e8f848173075402e93a9069e09f405c8119023609ec02283251b72052c130830d033e00940c681091c750c36315805d27520d3c7f488e506190c9613e80b903aa4ea4077c05d0bc603ba05cc1d507ca02e2188cf771c460d5c20e430d80ba0be215fd101032a08b42ef808504ce0da422582be848b1724122430b977251c45df42f997462f245c9927b17710b2e11e825902210016016802b0009093e8a08bd8838f071c655424d8b7e0b820ecd441047907566ac8bda838f33fc649416d83f2137a0b5cd3703f636e20adcba7173a0f9c5dd414b84fa18e209fcbed086221aa08fc309088a156c1b88041064a064c03c41078c1e05ac4518868820722242188c34815b1ff421e89d0815302a421e842f100102a63fd843113a901c63f3842d0fc901562e78b1f1bc5003602a800d1541015600680a9015a2064038811f015a10a402a810707fe035c74f911280e302b400680a9103201c408f855b00aa0bfc8098069232a02b4081924f28720cc4305800d00ba46a42f3876f0d5a1d2c52390551321047e056800d00aa041c054807114c6066422a40ad801a29840568071023e003408185fb00ba4654927819902b60932056c0ad001a2982056c00d020602b408f810700e217ec02e85c50296056c33192e7249e29344c88adb0ac21d8208fc055020e0ffc06b8ea1020e0154038819908aa035c2218157001a040c92383ff015217ec02e91952872493c19886630bce047c3b786d50e964b4c09f8a468207178c02a8071020e0494054800d00ba17140a5810302b62e3c3b785fb0b8a179c9278de1132229bc4119215066605361718700829706640384107820e02a400688190295041e0a5800d020e10b4545410780ba052c214807100aa0c3c1f285eb0ef21b743ba863f0ede1ab40cc8137029a02a4231800d147e29ec0838984829b052c054807100aa00342f18bff011220620a5c14b00e217ec006805d0332056c0a6924707810536006805500e202a40a5819917fe29444c08a5302b62b020a5c07100aa17ec006805d0bc6110c18783e5082202240cc924711aa034209fc297130d047e8cc8a3e820f183c693821124ba43d415b85650136058c3d58764815301c402a85fb001a017405482cb03b2066452b8b7311d20f02056c537178502a681d830c80e3003402a80710152206421480d702ae16e472b8ec6815310a4305860f00ba171420480df07920b8c05488ad20861ca440e92851d0502a652b86fd20b60c2a038c00d00e22a6402e91b680e30174006805500e202a40838148815302a40568a7c81532a640a4844301ae02a40ab85a114fa047453793d30e7240d47f28de0820f395c46a40a9890602a47f840ad99362a641738a6e80e30154204843f01be0f241718a570bf6003402e807103aa4a144c6830b02b6) (ReplayFast.packedGroup 6 0x48141d8457f829215fc10c854510de167c2f3876f0e7612ac1738c57071230fa2bfc57f10d6215442e80b490ab151487c924f10aa3302437c545223643ac2e888de90d702d487984290cda151487c83b1116a0a5458646a9994a246c627466d8ae219b22bfc545029248143e583b0829305242bf805d09de1394279893112321dfc496457f8f3a21ac2bf8149032e064452f85e3167629bc43d8935183e20b42e88299042a3a346f890f91afa3d6c0d08c170ac20db4354457f90d61e740a4800d0aa6189c53789350ba2179c3ba869f0dfe2e4c3b48c170afe47dc7e0486b8f3a052441f8a5f283629bc43d828d08623002422c29515ad20de537887b126a307c7ad89e30ba20a6c746481193b60a6c43947f590f60a6c4f1457f94de305c3608934829315fc0a484ef09e60d5641b800c829315fc1aa8197029206443fa836d02191fd62a28f5b0762357c17384ab0dde1dd42f38ee50ba220421aac57f029215143fb83b110ee23a42e88354829315fc00686010c4e15343fa8e251a9a10a42a283b1029221142f341498ba20522422c76f0e7612ac1738d5e8feb15fc006854d0c0235342bf8f5b0fee21122bfc57f09e61fd43db4805841620823fac80500b915fe10c854510d615fc2e885e70ede1cec25582e70fe921b6441829515c115fe43585d1016a151487c911b0bce120c3b7873b09560b9c43687cd076228dc0c8857f032e0db427f8c4a90db43e405a86010a9a1dfc6a68c4e90d7151447483b110460a5451c486385ce4d8a42ec4ff1bdd2156241911a90a313fc13d46b783061ada424c4f511f5211e17383b886ab0d546c948458a8a0ec2421c43d076121062a282e7018120e606f8752906f13844bc827b1cd12016734877f124503062e280c10b3e167467a41a5834a1ada3fdc2e7100902b6056843908761fea360c4e724fd15962a78eac892b13fc2b242cb892a0b2a1d1c3a30d8119f6218867c906b0a54540483386463692119c23324c520c61078a58905b151429f8c1e905722a48728b008feb1fd4413c5d114f9208613e8d368aff08942bf481f8c02154c6a443b194be0ec240ec3fb2009206e46484e51195204e8668cd89007200c4f140f981f24c7a399c73307d23c12406c4890a9e42bc29848098bf631da402c5c50b4e1dbc2f2859d24a1169e38785a68e671ccc29b854117e5034e2de80d327651cce78283e90e65115e0858456900715242a08a209003068c62747ff8bfe240a2d3c5a70cf11ff65738b49189e251c0b78a7c8ff308545d247f59eb62b9c5f58889128e315c2ff829525ed1fce1498a208fd70fec12547e78dd626423efc2732731168e10c85a28f971f2c48e883a87630ec433147cb85260a54407479d84fa05aa3cdc0b5085230f48e74677928e25a43f889350cee254a3c6c4e104f601b23bfc54d0ae213fc6e0476989fe39523b3c7f1086225523b0c5ff15ad1ae68578d06893f0574020849e8c93192435c4759887a0c92349c5550a0a43220e4c69303911d4e1fc8d1e8e7b0a648e446498c922df4324873c8ea303347a041e3841e078a328c5430ca11d260728e81060a0bcc80142c9a4de035c13e823105924c040f8c04103e11ce614890568b7316e406846af8d5e1ce44b245b98b72198a3a3cc150a8a32ba18dc31b0526292239ec20f137d1ce62a0944e8e5308348e046eb9d7e1bac940470198da311a37ec54517d11bb614f93608d7f0b9c50046af8a8a513a353c1950d1918f631e88cf0a9224c2038c071086210ec49c468d99ee3902340c303272104666fc81188ca3083c6be464389c21e2c02e46058c0a27842a08a1e8c7b150c2a088c48c4b18944288295157518ee948866e8c6b171c3a8462585320a4441c46058a92150c60e4107820e173431d41078b8a33b42f2860510da1dbc3b88106897315cc2974433a83610ca073c5470ff5035606a80e7004e09b425c461d98ee0fa46294609973e0fa45d441ab8bc60f040d583e91085180e5aa83e916910ec62cf83248207040c21d83b08bf3108c9138399184916e62e685d114f116b62d685430a8e2dba2d6c9bd0a7e26da2d2cabd052a214a2b2c5710abf123c8df44339822152450943a5874a10cc4df455d8b8e4f42219c3a508651566173919b1bd5133621c91f888db37142188b5f11b20a7c545440d88da103225dc0e706d912e60738ef4894314fc2a3880a893f01f40ae449d85e21544995446d85260a5c55d440d934e0a444df424d8b8209321c3c387081a32e20e8c49503a20b2a235cb0116d20a7c5494457a76e057222acbe31551114e62b917b18a506ae0d5829708670a64406441d8bfa2a2a206c53f0a8a30721ffc28d15310f86277891a879315449b5878c878710341e1861b0be50f065328840874b0a6c14b8850872317fc58943878a8214fc607436d9f9e24221b3c6010ea50c962e3863c8627315c1f68caa861b447464342dd85262c42165c33d0f1908e62e385c9188908be2ff8b06845308a42a185410a7e2762114c229141e152460642298a8a151c4ef4155995a32542278c7c8173493c2f340b58d2a02e48b080b4817305540cc80b90e420fd20b6c191032e22fa0aac0b504fa02e40b681550112140c114415581721c8405a827d02da4cb401181550592186c9984155816a09f40b6932d003e008c1178b1d01ae)))) (q (q (ReplayFast.packedGroup 6 0xec2039c59310aa155c039883f03152156143854d10aa062c02281f7093e080c66b430d861a31ba42ac593107f14147614593907e0a1c42a80890b26143c73b834127612156143854d10aa01cc0c54855907e0222422c6270ae5164e2b9861b107e0224781818a8ae707dc14385730a9a164a41fc62103ee0a1c2b98dec90770fac7f9463b8a7e18ea296c2b30a591b7e244855b270d0f7620386de87b70f6c1ee818c906f0d5c804804e906b23945ed482b879e3bf240dc373069a1cfa1c0d09921160f541c0930921f5206640c8215041e26ba40cc9ef041a2d1a409c2910b791fee3fd88ef16a120463118fe8900f16641a047fd8b8e172449e436788820d9a3fdc215120d1fd602580511b9d050e0a18dc28fdb06c46e140f9a0a201140ca80f90cd113e627c85f08f631ec410690488f63232410889648f57112467d478d964e1d9e5c8848b90ca27341068a58833719dc82841938326066c81440d38606034c25a40f9891617841f180f9004d066e0cd8fce8eb718042a78ce28e8f070c7f647418a0e17d237fc5431b7649b21b4c2f106d1131e3d284c68d83171c73a46b78bbe14a2354c3311b8d19fe2ff89a88cf7113441a46778bb618842f981010cbd09e613c84150169197e116931e8c5f188428485f08c1b361442345bd8b8e10e435f45a598420b9c62c44d582422b1a1c7c38f171112e609c865e835f03dca1f8913035e41e217bc54d0971052e0c882f702950b2e17882cb067a13522cac00b069d094629f843904a1050e005939881b3111c06c920d0b7a050a2bfc601179915ae30085530e16336a180c20703f2165a0ebc6010e164ec203ac0750602075a1b7c20103fe099a17bc44505960bdc19e81ef06dd132629f8746898f3dfc06c881280e71124039917688db11240399174883b023c72b808f0892126c31743b5867a009a1d7c2a305910c6e31582c884630c6c04780d7059249bc30d823122490e0e06b827d059228d430d8f028637023c24d82a381ae09f49498d61146909463a087fa84370ca428941498aae18a481841438aa605740f780cb819614c2091c6a9182d03162a38324811f126c04787b7018a0ebc04785c7267e048c0a485d10bce1dbc3bc86c50dba086c29f81430cf1086e5898f3d13c9052606283af011e2a8c4118a8b0a7e10c41d84123811e031452685d10245050e3b3846d2221048e5bf891710a62d7c29f84311d19023e04785e3018a003424d8c9710a21e32047c0c5001a126c047857112da086c086408f818a493c2f3876f0e76023c3068d5d10dd023e92785e70ede031400686010292050c6f981d30af604f41c181230ef21b743b686bb249e0314128808f282a40fc45a408f8ef21b743b686bb0ede1b14062800d0a2a0c6c3bc86dd0eea1bfc3b7867f018a05241a58dc505460a7c675817512061ec415d808f0d8109461288ca482471de436e876f0daa1c3c33f81d315262a2c3d5882302ea0ae415d83d7150a1e2451c93fd11be0484150873119c24434674845102450e0e0a480c50b8e2ddc4298b5f16d2120452686d5249e2af49bb92b916aa0e643c487fc86370adc15c809902ea0c6c41d425188d6257c2ea8b0082870314006813d10a2050a10dc4ff03ee16520a1c0c5249e179c3b7873b028618346ae88068287094492785e70ef21b743ba86ff0ede1cec2bd80c5001a1454463814306aa086c5058a1911a6203c3d087a303461b040ba84c919e20aec1c182a304261d6a1aacb77122e45644e0431b9f964db42ea86b684a303140a483550019086e2a38db6828710748338990827b126c08640c5893603143db80c500ba052455980b50c0213cc27284e1093618a46f791df0cf642743ff924f04a2206c33b8e8a818b052405a831b018a174492782a910461e2440c8a7511be217451c8cdd25cd03168be82190bce1dd437f876f04360c6c05a80c512ea22e455087ed027a33246808b10827b44d46f7856109fe1b0466040c58636086c062860d0c1e179c3b787770e3a1b5438785c7105609f426390e515f22b9ca33839907da030c0a183b5027a08f467082e3228e065c2df92732625131e13e870f02922224a30889f1a52519c17180c3047a065c989833d049903162f3876f0436131c2b585c70a7e315c1898aa31926031458944c785aa0c6e10d84c70b3e16742e889911526208c18d8547086e0c92263c2190f96131a2b5ca5f0cc646cc4448e93187d131e10d909d0bce1dbc2f185c7267e198c83389f1280e26444d480c514050d56220902e843705240ddca750169052624d83550b4a126c1aa814903763024537887b167605d414c8cdf19e106ee0dd849b06aa211443d41bb8936052442a849b06aa14e460d853f0a72126c05a82b10afe074c1aa893514de20b42e8866d0bce305c3ba81a309021a7c37f84c7037a06fc2648095070615ac0dd821a8aff126c1aa857f0b4b13cc49a457f89360d540a485a50afe20fca0d88548b4b126c8e892050fea0ec22bfc219093615fc3b4835514be169441b476990a202d22d2c0b5045218a43b4457f86aa169410c857e8b4b183487c88108aff493c1aa81491812506c89b8bea86ab15fc27784f30b4a0d5233bc8d71035169605a82190afe13cc02e8e690f6e125433b457f829215fc43583af875e1692437cb77053222d2435c54510ab) (ReplayFast.packedGroup 6 0x1c1c86f871b02364e8c1f98e0f0bc600fc25882fd1be6144a0a8c09701163c941ba800308c602341c58e0f0696231209dc3ad1e42022c792800308c622e45d683ef05fa1c648459381116504be1d68f2101163c941ba800308c60f2c1f787190e36422c38393811e460d04858834b1c1e02441c540eda746192c345802b0006118c0978eb727c63ba2046c02b007e000c23180970065022e001810b1b96118c6b68f2101160dd404b806f1e3e0efc046834b0bde0e2c25b870721be046c9d18e0f06ca11042588d2d0a1d02360378f1f012e00ac001846319aa4d7c70782d7049d022e208800280df00ac001846301560aac8a7873e805700ac7078ee902a23adc0af8063026e000c231809b1e4201441ba876480670d2c1af88bf071500ae09b80331e3e01bc6e5802b1dd101be774800300de042c792813708c63c841ba88b702c220941e980390d0900ce019806f811a3ba2019c06f1cda04dc1ab8033002e2322037c13700de195c3bd406f826e000c231868b104a3ba200bd3a301161efa001c0031e4a005c2378ee880b70d44707401780063c94774801701fa3c840788e6c8073422c84c8317002a03b200bcee9002e3c7c0018f251b96035c0038e0f027600aa003c09b20be00fc1a5835f1e46019c1b9838b0e0e1c1486f833b22e2016c0038339220207bc8428f1b041205f478e402b813600ac9d186470ca601bc6bc834b1165000604d8000802f000c79280391e4e11941bb8ee9002e39b407e8dcb0556429432781370dc202ac39f401786ee11941e8801701361ac437487090d1e0e2c15f882480733ba41718003007206dc73680fd065106de0db8615076e000c792846f27c6383c04d865b036e02ac1c0870707160de479582090a2d0e0600183811e49145e78e82b522023c6a1dbc0031e4a1a241c0d0b905df4e0c79041b782c2000c79281370ee61a1c329877b1c1e05440db8eb68007000c79042bf826e02aa08dcf291b9642e486f805700b6001c0dc873503fa046a001c1011cda3ba40858dcb00060f5479385170071069e71b943a807300e477440ab869600fc1ab8e0e807300e40808e6d1e4200e40858dcb034e3c7c017809300ae19140558381118502ae01c81a71e3e037c20b810b1dd2372c055857b005e024c02b864f0dc21d5433a8f268157069c78f803901be042c6e5802f1dd2024c0808e6d082e0f2c1f291ed0186015c322864721321a8ca1e8737002a02ac371849b218a0bbc1a583b70e1a1ddc7eb82be8dc7144c0368f288073037c01c93071e4900e6371845b034e3c7c1e5803911591b8e2f18f2706161b8c01c8dca8dc73c9479383cb034e3c7c0178ee908ce1b8c8b841a7834e3c94774846f177d069e06f81a71dd20404736810b1b96105c790800307aa230e9f98f268d87155428186212039069e79083cb034e042c6e581010d863ba20d3c3cb1e423c944658dcb11860d2c77483750f0e1c1c85c90df034e0c5a461cf2101be4d7c16b8f2311864e0470786f119aa05443458ee9026e3adc0af87729197011c02f48c981fa372a462d3a30c9e1b84774878706a20d0479148c399124e8a1c6c091071a01ba32cc3570cb123060288f2084b3058c0b08f1d04b239b2456cdcb05561914845943b1e411d564568f2082fb012c0b1875502f922fe1b98f2291730f4c45bc0fd1cd922ce8578f22915b0f2c1ec86c3800639b2352c3cb2701093e79183510716093c38341a7800e45c2000c04b0e0e1c0c86f81a70002015a318c1051cd904ee09b813b0c2b350c75b45f18b8e14fc339417d8e061a1404a846f02fa08548ae45ef86ea025c1c587072172437c88345b78d260222290c6011a6a4f8228ed1f322b1146e11d8f4489fb083c74b44d583320a8a25ec27f210602d2252d1a3094910862ed82750be24224827416982c605a475544198842020a1f8c50527c220343c5431b9b1a4f12069c50501a506ee0dd831a879b09c416fc1f704020b02163c07312d90af68ca82de851313842e2850509ee21ac4e190e0849f437c9d141c5879e4e1437886a507e106de34490a7275a0f2c22d41b39dfe284a087c01f00be043c5ec81b3040e07e432685810a4106ce30981b304120f3474d81fd058d06ce2db85af0c02193426f824e821f007c02f8147021e138400f805f09aa146c0db81b3083106de00f805f021e138426a851b0b6e16bc0db82bd03ee0f3428e86311d360a2426d84bd044a1b0c0e289c6836f043c00f805f0a4206dc49144d58c2618549e441b389c216dc2d781a109b5043e456801f00be043c1fa834f09fa298400f805f004a06cc28d919d179d106651388f103462b0a087c10f176e022443284d50831043e2d786130a0617bc1a7810f0be122b630088a7816a003220cc131083221746a843c381be21cc1e148a58c463f7a451c54324d901263c58049032a00a408a48a1a2561d1244dc1010255225e1408e8489f3175c27c41e9975a450c2678bcf17922f545ed848103d122060cd850c90ff13f4896465189ea194243bc275091e18042ef90511cb215ac02293c290eb110c81748738b8241023d8c7b116de243410789b690d7179c2e68bce800b001402b485d8a0a1a5242ac83320e5162e14b92028b13162c2c448458462003201dc8450a0a062c024803b08220ca241fcdd11baa107c6e44593803a)) (q (ReplayFast.packedGroup 6 0x248c037862700b61554281902b0d2618046898199016a20f404084e100f6273c433886b0ee217147068b93087a1524337407b9c1a2e444e68865164e01ac1068d0d091501e634980b480df016c2aa90c880b7016c2c681f726f9016e02d84890aaa42bc25a405b891215540fb853080af140c1fe40518962435c952404d970232b40ba88bc8097035c2218f031469011e53783891545010e2468191097500f60bb809d057500e61718642806f01746c74033823e0c242ad84450812037458c807906e100c60d18000805f176c930402d87321462010d183098a4dec379401f9bb206d47a84019842a13c429f8db70d3a1b5c0de938b2221005e8ab8000802b0174737401386ea20da008d245140e150c653400f84fa008c010939480131d4411e4003928e200453e40019dd200240b28017013611a470780151e3e00041a58cd5026e05ec00186888003005c70780130002012c19a4001801200040078f2280073c840008f2305a2437c85c809b000639146118011264e372a00ac013002e383c004846900023c8c017833480273c8400b8e0f001211a404d816500023c8c16880191e3e005479283cf18461bc485c868b0e0e004c3b9401980023c8c168800908d2026c1be834d005e0e2c6e58707002242e46114015802e383c004846901360594190831f02361a24383801302f5004601c800980023c8c1b9809b1182002479580151e3a058c0088f2500023c8c033871f0d0a07f478d82b504a9002600480171c1d00260048f1f002a3c740088f251e4201440b180011e46019c04d846f1c7a1d943708013826e00cc66a400980223c940008f23000639141d98013009a0024736834d00023c8c16780031c8a00d417586e705a6032409b813919a23ada009c0111e4a005478e809b00023c8c0338163000e372c16780031c8a0ecc01a90c1224e0dfc33586e521a61a14175834b06a6383c01b8cd3276e04dc0e9803f0ec63c6c00981ed24ee3c5a003c04b01264254003401580223c940008f230006391400b809b08de383c1048f2b002a372c016802f22e2442478f864f0b021b8478d803303e100560088f2500023c8c0018e451e42005478f834d00de007a00ac0111e4a08247958f2100023c8c16880191e520c8c00a401f869a4dfa00cc57d0032359200ac0170029006685c8707227500568af8e0e8023000c7228f270062372c016809300ae19140008f231e420dec0288067002239b40b0871e80233c9c00f80171c1e010c00a8011175a3c840008f2306f60b440018e450062372c016809300ae191484583190ba601441f280671ad235ac6b6803d02be09640b18eb71e3a02dc6b1820904c23cac13684bf004e060400c80a5014e1c4c1cf403d80023c8c1bd805100ce1c7a018c01f002a00f200fc01108b63c7c0008f231e420dec0018e4508c6026c1a6802f0716372c38287090ca61a2c8088e0f02ce04dc08288251cd9004679080011e46000c0088e44802b3c840008f2300063914208845b00230f2c1ec9381011639b2000c0031c8a3ba400080151c1d00067908001003e0dd4774809b06c60d840188d6d0c3e11cc22c83cb07b239b40b080108003007c0238f1f06ea3ba404d834b1e4e11a41c58707000242e402d8dca803f3ba40238f1f0062000c722801f00f60f2c1ec8f211cda0dd43c2808ba04a35ea03dc461003f3ba404d8f2702ca11a4045817b026e007c03d408b9e42011c78f868921be0aac6e590b91e4e016e01c943a8063022c02d8e0f06be3c7c1a58f2500063914790937f0dca1c1c018401f803e0d02045c05b1c1e01040238f1f00b6383c03d81371dd2000c7228f2501163adc051815f20e9011e02d80471c1d022e001808b026e51ba045cf2500b6383c8588f1f000639148328e6d01421d8c333908b05dd01be37287070f0d016e0018e45002a3ba200bc0031c8a00560a28017002a1974794805b0afa161479581fd1e35016e02d801480631e1c77440159e3e1dec32a866b1052372c0018e450062005479280c7000639140508630802b1dec32a866b01220ecc3b180150cb1016e0018e4500623c841ba838d06a23c8c16b837500063914018838d06a23c8c1a58340802f000c72280311b9620a478f801706960d44459404786be335416b816d219900fe04c866480730f3c1ea86311e4900be155914f1035000e0018f20805716d44524007805e45c2001c007011600ac0018d6d007e00e4707905f008e39b407e81850332204419486e2808f022c79283d30072383c0038f1f21ee069c75b403f805600fc707803981163c940038f1f0056000c231837501560244037838b1b961c1c07e90b9270639b2003cf2101163c940158375008e1c1c38190df000e3c8c02d8e0f2746372c07e8e6d1dd20f4c0b0803880b70d7c01f40479e4203b402d808b06ea011c0018463011a372c04b838b06964d7c18a84b106590236790808b1e4a03f473680f11dd1016e0458f2506ea00ac16b8f23000e1c1c0468dcb007a0bc47748cd500b61e1a046c00308c6025c046805b0715001e0458f250056000c23190b921be4e0445c8dcb27463ba40038e0e81db3c8404583750056000c231812f00460b5c1d18f2319aa383c048835101da0e2c6e58707027642e4352412f875a3c840458f250056000c2318d6d025e04ec6e5809702a2) (q (ReplayFast.packedGroup 6 0xb9c7594245883a0a4415485e70ede09540d2c17d15cd048e42281a5048a09641308123092a09b45498a7d07c22a8a136c545093617443db85e70ede09b4148886315cd09b624d87b70ba247b42a2826d1d66198a136d1ed0a8a0b9c06084ef06261902130c54521f1048e12c841d093639a409142598d2e023a122c08f20760694422823116d22d2448d84e509de2ddc24a8b7e834b08c420e8b3b011e1a5c12288450a2a107411191ed04b2493c5378c17193a1dbc3b687790d761b7456b86c50bfe0a4414f936d1c0a3f2c0da803d034a0ada12cc845092a10744168259108a12548f6841d158a4cfc1468a6e84b3107412ac29115ad091620e8c088447088c05582448447091420e82230a8e074c10c87f7118e164a122c223048a088c072844703a6127a127c0e508160a2a122ce91011d088e111823103a609148b087ca8447088c9998245803a093a111c1d3011e211411182c70489088e1188223083a095414b8b6904622cec277891b16910956277824fa3da151c1d84245846247b42a3841d048a43e45e083b0848b151c14b90f909362d8c5a18b330d9a246a111c23123da151c0e9897909e610741d882971faa2d9c48d8b36844308840478545003a088c122829b1085091611088a90a8a023c21a87f70b25088e110880f011e00742a2843d0b2643b448d8e91078108865098969193e2dc44578175041a4454951828483b3155c2cb41cf819e3a441fa418d89c61572067c3a1019e4e42012c0250aa6125c0e781ca819f076417983a1286a033c0c6802701ea3cda067d03b044203d4067813126a1088617983a1286a400a0ecc7890c2e456c81d86012466020c0fd81d880bf017c0a341cb868214c209fc48109ce0312078cdeb0b520582077c3a90fdd01c6289850f0ae203ba019c1650c3a03c409f8c7701e201c400691610066017430180ff112903c600a83bc80e300541de81f5016a29d401988452712030c63b8c2b17ee18341cc8c5e802b0054038822103ea0144399803300ba17140cc88090f3a06ac078889517ee072c52c401583ea0144110873300e200cc1f492db002a0fa4444829b03320daa110c61d048a01c40fa8223044214dc2fd85cf00e2093c42c424580e20912127c0b50066017458d82990cc509160fa82231759088603881f500a21824110822383322442110c1f500a24a0c03880330e6608841f48887033227bc14d8014844301444498bf500a217140cc897913f2296410588210ff501c603881f594b6059606f821921360032078c6630b9e27ea02ad161001900ce019805500e30f940784033820600cc02a83e500e2173c0fa8165006e0b8c06f834282cb1f340b2886083eb10c409f87cd1766059606f83dc827f01742e7917c80e300cc02a860b00ba07d42418895086237847f8403387ca00cc0f880711116223c2178393027d01c60f8843d08622fb41c98c5a806700cc02a83e507d2088421e843102ca1e0c42f8bdf14ea4654028856900e230bc3fc8c3282cb059474483c717c90886110885b11320f1c43e4221885e08843c1885f10d229d48ca80510ad201c444187f9110d08860b28583078e30e20b2c39311b900ce02a87cd03ea0fa40b28431115600cc4424165976632146188165122107d6448843118b907c644a843b18550156463913123da07c48f687a51d763dfc640805505c600dc63f41f1886a10ac1f58bad0f4a2fb20f6c92317b2083c93a41e5897a4eea0dbd259194106d62e38756834f10a423e4193897234aa0bec54510c505ee00e85e682ef147426040f1a2c203c20b6c42f138900fe0b1803e82cf173c41d41658606064a0b0c439108d057e223874881bb0a5c06e4151847e10720a2c42d116104ee2498856825f10b49a6412580ba0b0a08fc60102fd046e2e386be821f17fc37641078b92169a082c3e921dd03c6221830e81db45841a440e3885a091206ec54303c9034e0ce86a6819310e42ac40c78c02043c9a240b785020bea055d1610839029e13a819a814b0484580402d8e1e1b5401640a3a06630fa050c53b1b65026e2f3876f0eea1ab431f872d0d6a497204bc2f520e5024e044807307e100c68ab8030811b1414a34408b85020f0a03fc55501a501ee244936e80f30c0c32140578606015a02dc2030d71015e27d878a80a3014402d8bff012e138403d807f0116015c3e6808d247e066403c92f1246e034203cc05b00fe01e4364800c811b02d40cc884c80af015c2fd808b012e014403f807b09ee13845ff805b016a06643fb808d0c16041a046c05100b601fc5ff80b5033217ec04b808b0fee0a2202bc05707ca11da045c0970a06038a03fc0970a062ffc5ed407b80ae10fc23c405788c2015c03cc22300f1015e03d805b00a2024c04d81fd0aaa189c80e805701c601fc045885d0c9a0d1425884ad011a07ec8dd8c211b3a3e3a04dc05100b6024c31385550b2e015c80e80e300fe14142568345261e0234006806e812f1554997409380ae08842db80510aaa189c0fa82030b2d01ee2b0807b0116476c0498bda8117024c028805b068a022c0f886950831024e2aa85051b81022e02d80b5001a022c256808d8cd21182045c6270aaa164203dc6270ac215542cb40518d860494220805b0aaa189c80c8199220201442cd405b8c4e0d9c02d406f80f6248202dc05b0d26) (ReplayFast.packedGroup 6 0x43c6488153236d043e08d810f113e053c5dc415385222be20a7c551093a11b49b4410f9926255410a853f0b8e10ec57c810f15163f8491d8c828237324c60091f5029e227c14c8bb912aa13c499f838902364b34641414f97720ac40a780831405053e649895509e2085460082e70ebe0e2464192f920b20e12041cb5f12aa08340e982271926020c64182811b12361c031889f01ae4584a368af915160a7c7a240638a8605d49ea8062810725541408fe1114a2a2c2eb80778062322a033c955047e01dc64a84bd00ce068c6454077847e020c03b80dd84fa005a058c20f22323afa03bc23f0462321c2e880b5232a21e403b4083847e08c464385d1016a25540d081a31916465455b807798be2be40cc8a03180215240ca819d12aa17fc149934719060db402892011d1a324a033c27f097a005a032c0cf00ca010c0aa40658242033c10c80df1d2246ec157848d08b63b5a031c6d721e9018614986fe80930a6c09f402b805601243b7806102f617343e985cf003a17ac3e08e910f7a0fb453f87c880c31e64024876f00c200aca3287d300c61eb42e88fd70bce13cc3eb87d10f721254028805714b5018e01580490ede3afc3d6404980ca1ecc362804900c627940a940658f7a1b54031806719c21f1a030c7d500c200ac02e807680c31f5401580490562003403180610e9a1d3c3b8871702f61f442d085cd0fa601943dd8fe50f8d01968ca87b880c300ac02482b1001a019c0308065016214dc3e885270b3e05ec3b786ad01ba020a058c0b10fa61f5c3e8802b00920ac4006848709ee135a058c06700ca121429387d10a7a020e0cc87a2809302c4015804900ba01dc3ea40498f6a01243148083005618042a680b104624e6c13893890c3e053c36481ae81631f44041c083009301243eb40838f32014404180b1035f00ac03187c70f921c943e040b1805651943e9848709ee15d48df40498f6a00ac04180b102f639742f485e709d21f4c015805d09c208c405a8797009201e43ca83e90f2502c6015857b0106173c2e687d301621ed405a939b04e206bc3e040b180561eb43cc8ebf0fad020e3da8083016200ac0ef806300c201941389389079a078a0efc2310fa1053e03180650886350c6ad818b1d7102c63b7814f03be1ebc015801d016a4e6c0cc9389032a02c20efc02b0ede053c00e86d50d8a1ab4031806700c2019405a939b03324e240ca80b10f3e0a4c14781e70b56182c21387c2816318a43468505016215cc721414f83321b1435687b3016a1e8c031806100ca0a4c14781e703be08ac2a4820b0f521e9c31485052185020e3da8083005608c40a740838f6a1dbc39d814f0a7e07cc041802b003a018c0338061273609c49c481911aba129c3e9847f04063b3487b8e1e8107180404182b48407177c059870b004d07ce24d806300c201949cd82712712062c0f1ce1521ee3ae20a7c76f0d5a1f440cc87a300c201942a1814f03ce0a4c3c8414f80c201940f1407789ba34e4672402b8fb201dc155806300ce01840f987c70f1e1ed43e484310532080c3de8ce10e561a0c0a780c3050200ac82042038fb207cc3e4862320d107ce03b878f055607cc14c87b483e71f64155806300ce01843e387b502ea19f41cc839d0f7a1f042ec808a82a73a443d640bd8b8e45b203bc7d905562a7c03b91610f661e8c3da8ad300c61eb414f8dfd0d8a1b5c260879880ef01dc05e845d00ce01847178e0908d21f2205ec0bd00c201dc032845d1c321b446848d0b02a61f243da87b30f8e07cc148842b059e066469a87d10be21f5a05ec45d00ee018410180bd0bb2175c3e981ff02a60afa05ec201058602f489982470c0214aa161c07700c6018470087b50f660a7c3d682751bfd054e3e087c9089e1f1a03bc1531a7e01dc16186210e4647b4031806700c21f1c3dd87bd19c21c9c37b82d306b60b9c16842d38a8a0b460cc87d0859f439c81a806300ce019421387b30f6a16ac981415382a61884161c7c900ee1eec1c487d683e741942ec90e3100d054e0a9857f010607ca15fce111c6a1314714408380ce018469f8083048e3442041c077057e08041a28082857f34fc03380650d22360215ac1311a7d0aae6ac87d88553197c146c10120a10a268da830104cd09b62cf921310de22d42a2875884c3156c30093e105d1091605a813d85961d12091c13d01b3091406c8123083a08c459d823104aa2d2206cc231048a1074422808f0446098406c89b484c3023c2238123048a08c4111826104da26ca091c2310246091420e8845011e088c4d88b2d01b22d2c59e92ab123509b681e8724848b088c122826d141509160478845048a107406c8289011e091411186d9023a1c945014289824609b411189fa84db0914130c845083a0364047425985223f2c9b6853321a90916091841d048a13cc12c838f124e43743b7870f083a13cc8f685c50ec209841488679094642f44924261883a13cc479425989de13cc27291ed0b8a151412c8255187e45943b782611d6619e2130c29111e9096649b854523da21142f185c505ce096447b82910c2234bc3658a7107da31e47e5945518c509662ff8af084ab173c26983e91a050916091824523da10742e282a90bce1dbc3878255071e09642ff80d114de2fac5fb90bd072e0b9212cc41d15ad09562a280c10cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x6442ef91e1015e017c01390a12272075c9508bdd09be03f408091610b1a11843c1812b08ee07d40364009845a176c010823d00de099c0c88199002a19dc2868009041246c2037c0210016051c00a8207032208b411e80450332176c037861b204e18842f680d50a1a132c43b817f04060dbc084845b061643f40ad406f8bb608b412985db051a17ca010c5db016a00841138621002a02d4113858f045a0a22010c0b501f202142ed822d253201bc6fc80850d2a051c2ed822d04ba000410082091e5e060c07f8f51047e3d2490e80210df60b347a340ff9102005207cc19b03d9021603785db045a36ac133406f816a35140f682271b1603e405a8d45044e07b47f0845b06163d32036cb2710ca03fc5e9402f9792171c44e80b5107a248c70685830b261e3200ac015021600bc8b08273045a02d411e80cd010a00740368199163a089c040806e810b09cc116823d019a011474881110bbe00545ec810b005e458449180b51b3e1a547c28dd7010a074c0c881990f02046c7a78215164e44e40bf8b1a823744041884111802a042c0178273124608b405a86c925fe1a540428197033208f40f480cd0566154c417902d0371021611381ed1e9d005600a86c9021600bc1398e91010a3e145ca80510c4e4fe40f4408584e608b411e80cd1d22042c01791611246383405a801d099e2c9c5d08199163a17243b34015821600bc8b082731246383411680b50bbe08f47488045019a005400e9139164e2e842e4808509162e4458e8110810b458400e88651d222e8421d80b5164e0a64139822d047a030c70681990e8a2f240eb8bb717a60e6429c91d728662e440c287ed172900567488273045a08f42ef810b005e367c34a8f85002a06440cc80850f024ec47bb87df172a00cc6f98df4802b042c1398f850d2a367c116823d019a0114748802f0029044610e84da802b177c491822d02361adc10e8bdb002a4a847fe410b821609cc154410b822209cc116823d04e6248c0858101037207ec13241118bc2177c2ed85b122c209cc11680b5001607e40ff826304be044420b823d1a86052c17b805103d1052e4918bd925fe3d3c6d08215154d044606f8110823706e40fd8266820f143c028851081b306c472540098b7e124400440c198b232b445e80e31629022e0cb81912729020e5b88d47169101fe2c6832680f74acc3a94077867a1b7a00dc08b01be34f2007c01b001d01ce31091e680cf05d419b403d806e325401e827916be00dc64a803d0bb62ee413a862f0562020c50181990182321a01ec955151600dc64a8bb9050248f403b4037806e2ee403385d10b9a510c5458c8b003a08b401e8a030446321c56d8ab7098613ec2ca84d0807b019c2e88a8b003a510c2d0803719062ee40cc80cf190e30d48f6803d07da2d7c2f5938920e21dba033c037190625545dc8067190e088c27980d91406179c116876f0e761374648860100e6324c29f8d531fe2322c23f85a90bbe170c0c88bdd186a47b401e83ed16be34646df4073806e321c1118a0312aa13cc39d84dd19222ee4039819700f62ee460088510a8a43e4645407b8322154c0a5844505fa239a039c037190e088c5018bb901b225542798c35007a05f45af82451801019e01b8c830b8a2ee40cc8a0300ce324c039923f1922017429e85e70ede4f5444f807f186a1dac57c4073977214140cc8a03006e320c03d84890f1630d48f693a705c620341f68c0100e617a42a4889f0ede0a6c08340678332280c01b8c8312aa2ee427a8e5d041e19443ba85610d3e0e240de8c01232a322c0d18ba5098a2a2c648809b26fa2d7c13881f71e9100de4aa8de10236324c0338b5f042a39743b786ad006e06640a78a0319224d0457c403780ce255408d8c9309ea2d7c10a8de11cba1dd434f81c100a6178c5dc8c87006e364c61a82e3080e086c197414f80ce2d7c4aa811b192613d46f081990136280a033c14f00ce2a2a0a7c14f190e06745dc819506da30d44aa811b19260664501820f09ea37849c4817b04e2030c3ba869f038201646d880f92402041462f414f92aa046c64984f51bc214fc118938902f63fc4061876f09061cec3878c911566300410c80f11869046e0288c870bc62ee408d8b5f006e18dc61a411b92aa014464384f31bc208c40bd876f0e76137408d8c910a8a2acc600411b9772357426e8c8b0efe3242060c03d112e30d201bc037018100f6060811b006f325401e8c010a8a0b9c12a90f918be2ee464584951922017401b891b1bc5046e5dc80c10a124792087c281002d00f61a5810f018215ec3e2841d003a02ac44f8299007a320c6f186270882179c99f876f19620e6c29c8a030afe324201ec02b05320fb40ba85eb21461ddc3bc871d0dba4d6c01e837702e24602087c3ad2402043c08d8c95003a1072087c10f192a046e1d68103153e47b2087c0c1075a47b42148de10bce1dbc39d86271a76137464840c1875a043c64a80c1020602ac90040c19926043c64a84ef0a7e0304600811b113e0a641d840c19926043c64a84ef0a7e0b9c0a980c08237043c0558c94821f4cfc64989550a7e043c648811b113e0a64658875d17724a242b18281247a322a08dcc9312aa13c40878c910906085408d853f075a053c8f6862315f203a45018fe9094a01643a186a10381053e649895509e2) (ReplayFast.packedGroup 6 0x8fc091808f0886211481785e70ede1cec41684ab01ae126c27985d102a208fc00a82310246023c2218845205e179c3b7873b0aa606843ba863f0d3e1b54208884f02ba0474823803d20ca044c02981bf0346072429785310ac20cc4670882d01064a2462b41c9893611fc24784c9094d069675f876f047e023c091801502a22b5c0e481a50343101c0d041c98d5613bc42441b185ea016a0d7c3bd25aa32ea0d5c3ed08e1043e047810e806308fc0188cc6834303949648e7f0515066e01e830d23f906162e3946a83072e0445e829912f6171c01e8ca90862060c220902f199a14fc0da93610eba4a242b088a12375060e45e803d1702013458a81210e722a9409e800882ff3dd47b9841f1d9505ee194801482c731cc4a589270b7a24da0b0cebb0029056e116939b04e208748f041558ee200aa0a9c277055a0b0202dc54f0912016a0a7c8270bcd052e3fb80d4828f260c40b8a1514cd050e106821513bd04ee4bc809b11a504ae6048935142a278a08dc53f0df904462e88a4c821f00dc54c405b80b6072a086c629075d042e1738e9502c1042606f9284810f14149d382ff152e122486b808680db0ddc0364107855a09c410f82c081cf039c4384037847e023c5b8823f011e00dc4b4816f160d00de11f808f001a041c2708109115e042c3db848f12da15c45cb8c9f006e05d41eb8c6f03fe4bb2085c23f011e22bc094800d020e0424270810b0f6e08fc4b68571038607aca098b0717063f2c81786c522f2327a085c23f011e22bc608843d0252003408485c5142610cc08586b3045e1842085c06b050a079c10881c312da32ea084c23f011e32ca083c5d1047e023c2f387790dba041c0949413056d041e2e8823f011e179c3b786c5001a25a46598215197625b40e18fcb160d03fe25b8a9912d203760d180dc81f3405c00440d982821c0205bccb70ac632ea031c4330cf1005607f801500c6188c14084130be6175c5e74063801202d45948107002a175c43f80d900c62f242e3892314c22f6410a853f278e2b22031c063002a383436180b703322f648f68ba3139e172474c8d7e80c72efc1588107002a383443380f917921b0c0cc81e517b2273c0f680630502361a07cc17501f210dc49180150bae383408480bda1761b7405e40d981b247b2084c87f17b1041e07f8bce8203171c2a3858a81f30a6407c40ff896e00244918a6103460024087801481f302d459440d98036005600a80b516520a44564401580122f6c453801517b60024086409d813a01b206ac8a30d6a2eaa033c4f50135005605a8b2917b6248c0cc800901aa2f640288089002a13dc0334015833202d413d801481ab248c27a81990012273c53085d1013503160a292271851004600883ed1c0502fe2fe84310cf102ee2708217123d005659489230d8602243fb80bb002a0144033c9cf041a2f3ca3280bf0ef2208c0338a92817f382c88b946481771b0c5ed40b9805602e2059c0b50a0a37ba02fc1c922a500fe0b1803f0d16017a03fc8030a9201fa057c00904e600ba02bc02b0ede171499f867880570074364802b02f6173c63d8057015e45840cc81f118de14fc8a383b0815f1b2400e817b0b9e27ec2f5805711ca296c2e68c730b3a167c3ce916104e606ac0f8802f018a31ba02bc01d0bd61b24019817b0b9a173c639848f005631ec30085cb001208b402b85c3007a31bc10c853f238639fc4fd8223052e0ec421884c7112901fe2a18c1e80e34b1c04f402b805602bc00e80710bd500ae057807f02f617342e7801d0bd6178c0198c7300561dfc40f8834815f01fc00e85eb02f617342e780af006631cc3bf8008815f01fc0bd801d0bd602bc05980090b9a014465983e50b3a4fc40c2826c816701fc00e85eb07ca4ec40598185068102ce1d386f8815f002405784ff01b102be03f805102f617346598cc1161a14e40bd85cd003a01fc0288cb3001217ac1f285a10b3a171401e93f104da22d433d847480ff00742f5807f006605ec2e685cf0b9644c463984ff0a5101fe748807e813f327c042c223141501fe00e85eb07ca05ec2e685e3260e1f6c07b84ff027646f4489407187ca09dc0a1402b806615341f28051030a4e249cd80b50432208473b8119127601fa003c02b000d01be01582a480db00ac8c0405f80560c72017c02f00be13ec4b7405f89f6177c85b402f89f60bd402f830707c6177c243813b1066051c259802f1d79017e24384fb02764d2c7bd805f12de13ec259806d057a3e02036c4fb096e4e943789023046613ec6cf8d67212608fc04f80bb017e3a1c3308ed080bf13ec243813b1b3e177c2a7878b0466424c017c0b30479008648a9149256e2702004c2732842008400a81a10012138449180b5005e143c0cc8bdb10d61dd434f81bd139e0834594402f802a00840c4800b028e00bc11685df0996170c7e78d230bbe08b4010800b028e005427081890996170c7e7802f175a06840048923016a017c10e84f703da06f45ed86a10b9e36d202fc0150042081c017800909c206642b58bc9175a2f6c47285cf255e2f52017c021040a3792010cdc322c208b400a800900be041c2ef8267004207ec10086950412051c4ae8d670a26409c03881d9005d017e828800901be105c5ca81088043002400a84e1124608b405a823d033201145e4850f0a26)) (q (ReplayFast.packedGroup 6 0x31bc006840304fa003c77d81332839023e02a8041011e02140818cb7197645840208a991d7e1dbc36a81bb193e005401e81051892042481d8c11033631ba082c04115323afc3b7802d07123042081c2a30705023e8b0810d00190216047808501d72d6c00a40e79f9e1a02042c04112d2240c07387f10332021414988d2810b06643ff808508c647b44a388d307da00e429e85430a9225d44bc85211269039e020813701ce1f7414a819911f5039e0208969010a1ffc0738979128e0fb409b846323da00e400a8199010e34ca073c947008225a404283ed01ce15ec23191ed007215040759195002900e606880391a5d039e4b880850b9a13a40738e9281d7010449581990c79039e02089690a86066446940ab810e0052051c00d0bc6024a042c04112d20214051800d002a0664244895f00a2245c47685d10276138432182170361028e3ce895e811f01044b44085810a4e24061821900561dbc38786c90f3a25248f680a2810b245c020896912be01444bc8199010a02bc4b840858b9a00ac3ba863f003a234c09d8c8d12e9014e214856d23d90106020808500a6023c075810301cd023e02980ab002a483404741038432014a075c02517b9039e00680ab9d22014e02080ab108a048c047860122522b1407380ab011e010442281230c0244a40428c1f01ce0214055823101d628f4029890481d714fc07380ab0082211428a808503a629bc2e885e70ede1db43bc873b0d8a1aec36e8ad71aba0962073c0ab0462040c075843901ce21041488111020a179a075c1030156023c0208845024618048948ac5015608c45a482910b8a053c3b880ea820702ac0478041108a048c30091290936040c5158ae5034a23d2081c0ab020604142f385d1147104160be876e820702ac073c08f00822114091860122522b12055c0ab01ce00ac3b7801d010a05f456b40ab8156041c02040ab8bfe02ac015876f010a17144168103052219e48b08f5a820702ac073801d010a2dfc59d82510d92180a073c08517d6458401587710b8a039c075cd6f0079039e04280410322065c055811b003a00ac3b7873b09560b8c253847f1aba13743078d5f10da039c9c482710c02154c101853103de3872055c0ab22c203ac081854500561dc42e2803d1abe2dd2081c0eb010a2faa075d161003a00ac3b7873b010a049c015876f0e1e3d6c84d86c9018640cc5fb409d85321de436e87770e3a0fb40ba935b05720aec1bb8171013902ae3148041044a4ebc9c44085883a0074015876f0e76137484d80c3010a005408486c900661dbc38780ab0079039e57188851a023142055c18718a5021600a8041027a1072041c74500bf110419e80ea809f08b42ef848f0c02170c08493890596406a016c42b07da00b2020c04f00be01040418a1d0a9a1804118802b0ede1cec00e849b002a4e249cd8cf90232030c214857114321b246ae89fb0866041408489f08107017c0278041046200ac3b7873b003a126c2a38223002a4e249cd8e77033e062c6ae84ab031e0b8c0418cc102b613fc07e92d08107153455981ca80bf0104118802b0ede1cec00e84dc809f0104118802b0ede1cec00e84dd010a14fc0418041046200ac3b7873b003a08fc24d939b04e24e740cf818b1aa612ac000818100be02ac34d86f5009e3cca055c02b0ede1cec6a9823f03590216041804104624e24061801d22c2202c10c89ef08761b2408289f8810702140418041046200ac3b7873b003a08fc24d939b04e24e740cf8d5309ba00040c081ad0d361b4c1bc856e810b020c0208231003a00ac3b7873b047e126c9cd897904e24e740cf84dd22b200040c081ad0d361b4c2b34083808208c400e802b0ede088c2a3870f0e76020c9c480c309ba33245598c1f0432042c62b40838082088c118802b0eea18fc402919080830104111808522c2020a042c0410446118c20e80e680db17444c840418206010424d85e30b8a005433f89a9010a118c091802b0ede1ddc3bc86c10e3a1b744e089e3021247b40da867900da14d4250922d0c020ba2042c085141602ac07341038206021423182231352040c04284630446203c081808508c6126c1108015011e00ac3bc86dd0eee1c74111857b00822704036c43708c605d43d0812b11a60aec15c810904260a844f8806d0355039622380e5093d040e8b0884510ea048a073c085002a110c20880d703c20572042c0850107023c020801501060424073941b00561dbc2e280bf817e00f2073c0150106042424d81030a8a039a081c5c50082023c015877101060054084814310f5020e047802b0ede1cec00e803d267e040c041818509ba2dea0c2c43100561dbc02085c507363d4c05f4103a67e023c015876f0082040c833880e810700f400a808f00561dbc39d804109360614041877f06a9061601e8431267e023c015876f0daa1dc4020849b0736061402b89a9086628844f8812119c20cc45e340838b5a020c5a441518452015a0a1cb750079020e2168056808301048b087f68083023c09188450c02126c20e801501ae10440768cd9276e044c020819f07b611da029c4f3093608fc2e88151002a08c44228123011e110c81785e70ede1de439d86dd00a6093c11484ab0342072417384550106050c15b41c9944a206415b8b48834308fc9fe82e71b59014e27985d102a2) (q (ReplayFast.packedGroup 6 0x32ec54c8c1128ba17440cb8d7d022a082c11b83891a6e327a02cc03d002201040068033002a011c336822f010a2a6c65d8b07182231bc3db8e5d28ba10bc1ce83ff052a22bc0dd8058808f016c0068011008200cc00a885100be0174a09804700822a6c0e984b70a2a136427085e70ef21b743b686bb0ede1b140208cbb160e2dc412c8a9880bf123c0ff857719f9017600880410066504c006848f235e011e2b0804680b700cc008800d002a18042f1810f27ce016c428862c80b7154c03a805f0849011e042804119762c1c5b887b728ba0a4436d4033845a00cc00886c900b6011c114805d00d6089c02087b100d901560208054810701041108c1080db01048b082730442243c9038d8917e2458c601406b80ba0044019805b008e08a4364801d008208bc8b082190f3614940a080d080bb1e7400880470066016c8b08041121e30e40a8404780b61b24008800d008e1dfc00a40478bbe123c30085c327620cc41ca802b0ede1b54020803d127e011a02dc015021200342a880330d92123c2ef86010b86004402d805f1bf20eaa02dc015021247b400686c9091e177c30085c3072a00ac3b786d50022010401e830d08460cc41e4404f9426228c65d4033801a00cc027855301060052027c00d0aa6123c2ef86010b8607340654033801a1b2424785df0c02170c1ca802b002200cc02791ed00b31dbc36a8041007a0c3421183312762327c02acc11071232ea027c48f0bbe180473f85c2808f0c342114033801a1b240088553091e177c30085c3072a00ac3bb871d0ede1b5402085e3002a39fc02791ed028200f4186842306624ec41748c9f16e24d6c4574011801a153c00a9195012e016c839400d801a08640358199002201ac006804700aa00540ca9195146e00cc8398619059100ce0079092802301ac008804700b2015400a8879006646548f6923f246e049202ac5fb00d6011c02a8537002a017443c803280bb01ac023805d00b200548ca806d23da0344149808f93c60e24505406d96020e2400a919515ad01562fd8055002201648f6805d00da4b9c055406d80d6011c2438059002a4e9c27b923700da46fc1038ab680db47b402e803301a10156023805923da01ac02e801510f200cc2f5876f0e1e01541498a2113e22b3c4fd405596262b9c5678af0808f004402c91ed001a01ac02e923f008e0154047806d179602ba02ac04700220164006806b010a0664927806d0142287402a8a20814348fc92791ed00ba02845888293015742b433140a1a49e47b429e80550b720a4c589406d802a02ac0a493a6808f48fc008805923da0034035805d010a455c023801501661414143806d014203ec29e85b9052628e40ce81a300fa3c640ed8e1281f747b491f924f162201741498928814348fc02e8a1d23da26a44f1853b0b72121405c876d0d761dbc3a5803d01420a0c2ea899080db286491f91ed00ba01b4057ce710b7101b647c8c12808f48fc8f6805d0b8a02e43b7884b0cf206640238b010526282a023d24f1ce2011c02a82dd1439011e66487f316261bac0234069943250bc45a405581f61f9a008d161001a01ac91f93890186066402c805500561dbc38791ed0b8a1f2c33c80111c06061c01e4055801a01ac00a800f01a500360358199002a0034015876f00b2171402a80690212021c8f6923f0fee42b433c406980aa01ac0cc805900d200540ca800d1de6034a034c00d1832015e3fb920500ad0166035805100b2156c04790ad002a465417f901300d229d40068021005601b43b786ad20aa03fc5bf40a984e63622036ca1d14422e9450c405980d6066401e806b00a201b401580590ede28744f18a210e960ccc29180af143101b6036844300d600343158f03068a040c05484af0c3e01f420c41038886115c12540a980da01ac006805d069e338c259832b00290166035805101520a4c58980a9052e0a4c042806b00da00ac3ba863f0d3e017410788a30382158402c80ff19c60a1c5888345095e09c47c640ff80d62dec5d280af16ed02a6035806d246e015c0b0920080db48dc01e87cb185a015c01e8c2d0f9601ac91b923f00a20174042806d0b8a198c2e892e7104620c4537406d80da02a433140fb8ac61942047c19900d7010404788af01f601045098cb701fe040c1d0808f102a171401e81110102304473b806b066600541a38e1f07ee08ec0a683c4822303fc086c1090029042e218803c82070054019810301fe03ec0478e770082205402e810923a2319c040803d068e32dc5098c9f1822101c716410381fe03ec04780410432243a07fc0fb011e010429280ff01f6023c020881500ba171408588af1426040ca17815507fd040e02e8041011e03fc07d810b115e00545098cb70206205465d803d021a110460880811cee00ec19983471c2e2c1a086c041035e0342085c08f0082217a081c041115e47b402088150b8a040c015876f0a4a19e2081d1ed0082205402e83ff0536284a07fc0fb008206ca07dc08f00ba010445781030216312421d801501fe00cc63785cf0bca1dbc38790330186104484d800d04fa003c07d40ff8d92023c081800d0c56010413e800f1b72065c0ea820901fe0b64659410b811e040c082c0430029040e0b2805d0082327c62483ed0bd61ddc38e876f0daa1c3c00a88af007a519c06181932136) (ReplayFast.packedGroup 6 0x8bc00e8005002200343008085196632ec54c8b070a9a05bc1498b7128ca18a43d5876f145a008a013c0270057000c0208a12804f02141078003003a00440428041196600b454c4003803a0014008800d010a178c24480930aca0cc40138449021a074405d80b9007a1dbc36a819501c2055c08e8ce1000627c462b80b114f9009e00281610056001400680270eb600d41498b01006e0e2456b4037800a003414985e301262c4a01ac5e3000a00340498a21000a0034013875b011d00ae002800d004e1d6c8f685e30126004401580b90eea18fc3b786ad003a021401a80d50cfe01fc2dc40358056178c002800d0126004400e924f00fe0e44331402b8bc60014006802701261d6c008808509da13d448f87e112b601e44ac8b0b189a328c2a484350bfe0a4c01c4027805600140138443033a01f499a402b801a0074002802702c2028c00885650662122404280bb017200f43b787790daa1b740158145089a013a015d3fd0391009e00680050bc6098400e800501460044006924f002a05840d891ed0c864cfc03f8ad30cc5008e02085c5175e018a00ed1610009003e04c803e800b0034013819d001e065400a803706da066400e80ad008e00d40118011000a122430086690076089c97d808100561dbc38780850fee00844f189fb06d627c474690bd06ae343a00ec047000a00340138199006e00ec01587750c7e1dbc356801d02960212023c0350046009c0cc8005001e065401b803b044e067400a836d00561dc42e2872f04b619bc01080a8807709c431582ad058900de0068005004e153c2448037205a054a01bc0270332003c0028057006b008c013800f033201fa013c023006a003c0028027001a020c2a986010bc618b430f8e91089500d601a8027004600442f1850b0082003c002802b0ede007400a85c5025208bc33c8229020a1b241398411077a3e1201ac00f008230e2013c041001e00140158771001a171411780270a6a154c2928c390cdd009e002800d2736003c0138df91cee062c15981ca804f041c0024023800a09cc0118035002a00342a6862706020644002822d032e009c08f88d0806b003c0118005032e0664006854d00561dbc36a801d0c020104903803d04e63a44364909b019a112c186845b0bf23e2419885890a5900ce07e889a804700cc0078035010600140118014806b00342a68005002a180467c8429006a008e0ca8023284500d6007800500561dbc02085c50a4a08bc03140238046034c73b4033801a15340078005002a014473b803b0396125ca114027a36a06a2007c00d0c02009c6f98015004e0014006800f2136065c0668191076a1df43a881ef06d1003e013857b002a04241a5800500561dbc36a800d0082021c62487cf115e027c04e8b710d924e6c007805903161df2013c015000a003409e8015021200342a8800500561dc400e80110c0201042f180330486089c010803510be142c6cb8026806b00cc48880148067003400a8109000a00ac3b786d50ee2007430085c523da00f42fe802709121b7c3348331006600d4a1781c7018900d6505816713f500ce45481671129009e02085c51976284ca1788ae804b08345254005804a0664008924f002a00340428027000a2a744118a4d132213b4a32820d01361dbc3bc8aa30d5a1b740288087050a051a002c027004a0664008924f001a02140028051004200b45bb8a1900ce3312016c4ed03464464a324005804a066401387f7002200348ab8195033a122492780150a2a0214020805301ce00b427681a328ca00043ba823b0d3e06f40df8021012a15ec69280870a0a423c6bb8e13000a198c32381dd06b2152a016c7f7002202145bb88b5143232943ed8728804f0034012819d0a9e0054013800f1529009e3ce8025032a06740cc800d002a004404285c500a6003c13e802701a6005c03b807f007a02e42fe876f0ee200b40d1882315264f544c8402d80d23312012c011010a010454c8cb301ba00da008c011006600d40168025021e08dc0b540258022009400a8035005a1704221805b103a419493e804a805b004400680410066005401a877f004a00b4114848f0c02011c02a9211005208bc5d784e107fe1fac4dc4055802a00d4012802d00aa011a02dc025005a005401a8055882203b2023c011008200cc016810f0b4600b4008800d0066005401a877f004a08a43db8041045e14941ff4029891e18042af90f100523f6c2684035805a00940198011001a00d402a809e806b01043b482c7006e0884534402d804a00440208033002a003404285e3021200d402380d928161dbc3ba86d50c7e01640bc8561276200b202cd1ed066200f418685f8808f011c027c47b0029011e2308035802201040198015001a123c01286010bba125401a844107f603bc71d9413055e043c11387b11e8a04d411d884e806b00940088015021200d40208070806b00342a880250bba00440208033002a391c2b08495010a502c3ba863f005b1edc0274025802201040198015001a18040428047004a04241208059160e2a6464f8c491d7e1dbc36a8035007a00b43988121115d00d636a870f07da0d2c28a8041007a1144016910d28ce22bc01a812105d901660088041002a011c006866d197500960068011008200cc00a80470cda123c012805f00b246bc2b090f109c2)))) (q (q (ReplayFast.packedGroup 6 0x9c01b804f00060042006c027006e013c00e800500320214006809100fd003600e8085006a17240278019000a083c026807b00d200fc14980e9001a123c3a380850ac2013403d8d7300f24082013c04f006a172400c801d000a083c008807b27124e6c06180230ac200a4042818b033e063c034803f052603a40068d73004e0102014c561002209c405a80190af600bc02e82df26f9008e00e8019006a17240278005009a01a4030803e803b007402080190af6008c02a4027887219c433786ef0e2203c200ec071004e01ec01f802b006a01a414a8029003a00f2014c011004e00ac05a833114ea00e401e8035002200fc05a807b01c6030c13e808b047a0bc4126402789aa004200cc04700324afc00840238f3a004200cc27d002300a40238035002200ac00c804a803b04840544019803a0a642e48011011e01ec03486c70d9e1a7436b875d0e22009c011804f217605cc14e8de504e642ec10a8011011e01ec01d83970772006403f84eb0b0e0de400381c0803300241168011011e177c01780190109008e14c8022804f016c011d111009d0076008808f00f6172414c80690d8e1b5c446805b22220ae4016802302720252008d161007e012c01b805700a247b4148805b0052035c427811d13ca1b1436b82b7004e10e4008809b00390146157805b005202ac03d805101ae01ec02c81990b75016614891930129015e157805b005201ec0268e5700a3019c113831a809b028401a4029807e00a48b08029007a01340cc85bb010a01dc034807b011e1a64386803500560e64090888d015a0204097943306620b8c03c83e504ad00a601e804d033216ec03d805b0052023c03b8037013e00aa014c04d033216ec028804b23da01ec0148069052219cc87380d702ae04744f2803680a30abc8948e5727e2031a026c04b011201ac026844100a2189c2dd8005009e083401a806900f634ec0508058809b00140438057009601ac8f6807b006a013c2e486790b161b5c88a809d0099021e8f6804b00d601ec0028035009e1724106808712da00f40e185fd1fd9021e027800523da012c044806b00fe021c0428069027d021e01a85c9000a01ec9f08087005602fc36b4087a7c20234027808722290286216803c8113022402780050056010401a85c9009608340348a588113013c03d80410096001401a8439041a17240448085009601a404e810081130014034806b0112016602c8fec80f7028403d8549000901ee03d804081131224044931d215e3492050c07b0082020e2a28199010901ee03d80af05aa02840428539001a395c04140af814202142a3800481430284006853d016101ee03d8046814301ec023808d002901ee29f8085033215ec050407584de31ca001c27d000501c62e4803480bf006c02f8071039d017e038805f219e037c03d407180e212c441c407187f2037c02f86950226037c07a82f880bf2d6c06f805f00e213fc059405f80360fdc82280cf00be086403a405f80360fdc822808f010a01fc2408109019e017c0578159007a0b8c2fe8634815f0fdc822801b010a01fc2408109019e017c1d08219015e0b8c9c840af89521d0c36e804f000a012c026911480e3037c05783f7007a17f400d83a12592023c68f82e31a42033c0848071043201d40598085031a01fa059c3f71a2e185c68f830507422c8480240af87ee006c1d08d212002142c22e919e815b172405440ab805202ac2a280b3010902ae2248040805310a401e8447009600a42fe8035009e00142e4809d0b1500a6014809da2c2016a014c0ad007a17f42238429005200d40318d74805311240208429015a110c01e85fd088e06642dd866f0e2219cc81a80850156027401c8035002a106c0b684ff007600a4006409d807a111c01a83990b92110c2248041013a02b42fe8429015e021405980b90d92016a05cc04f0096162c05840b38a9202c60cc8004815f00d42e4804b00721514266846722c2016c16d40ad807e0a4402540ab80fe02b4055804e815b01fc05680af08820102057c03f007a013c03b807f00d210a409f802b0082012c0028121088a1af401b888d010214e4041800c815b013c273854500ee12040348429064902ae2738449088e00fc0208069006a204c02540a9885a3fd2051c0390712010202ac04700a70e2401c402780a6015410a8026814300142a18046813f048404a409d8072113c01d409b852214ca04cc5c70c75025e0538420812313ac27e40138122004a04ac5ff0e29024e004805a811f042c0154087816a0132018c03900961cf40154003800600c2042c0031979020e00181828103000c060406580060192026c003009901fe0018cc680fb000c0e240798006169203bc0030c4901d600183a480e3000c302406d80060e1a035c003081901a60018ca880cf000c32440638006516202fc00314210176001942880b7000c8dd405980064c6a02bc003191d01560018b3880a7000c60e404f800625ea025c0031701011e0018ccc8083000c610403f80062c5201dc00318f900e60018cac806f000c552403580063162016c003120100ae00188bc804f000c4994023800623aa00ec003128900460018c54801b000c66540059446000e0018199010a01040088cb328ca1db435d8b07000a458454c81a30baa005c13e94128007009c01580410006) (ReplayFast.packedGroup 5 0x4894549400b84f2000a003c0030022002491e8003002208b414e85db04d2008400980a704ce002411f81ff01ee458400d841501e604b48f680970c32184c00581f90312081c934845f01b61d4480a816906ba16643fa923f007a20fc0bf8023004a0a9c01480071e963bec767800f024201ba003c007105500a60038ef8804b31ec6378a170131008e0098c7300ea43f47c18c4b07ce3282010c0030e820022008d3210022008400a80030d860664283923d044e455c0dc40218006006c9fe80110d864c84009846b002a0664a2d85070042105411393fb22ae0f9c00081171f09008600185d709f2186442a40119d36000ca099321002611ac00885010a12505401193fb00be47b400b81a3004228e45268aa30bfe0a4423780bc8043000c280941522ae100401080030a02505499080170346100428480248047000c0088501282a1424990801308d6006c20a93fd07ce455c00081a3004600967a58a4d042a2a8a011c003282a455c20a802183fa36a2008c00325164fec009846b0022006c20a93fd07ce3e12008c003002248f4a0a4013800600846a0802320b2455c283840f0bee004c3ce9321282a504c00081a30052089ca0888d5004a362455180030c46069c04c40298006008c3ce801300424164a0a932122ae00040d18d410a0e504c240906b27f6188c20785f30b6a16bc2708fe9047a030c02193fd072e03245374025841e0092010c01300461e7474d4013802a00f4001879d1aae00ac191850700e622942da8d4f09c2175c2d885b30826006c83585fd00261ff401680290d5e008423b844d0c0e022c0b182e1073a1aa2010c6af005a1ff42fe86330ce2234c12487f1126a00841424029a1b2000a009c0031aae00ac1918029004622942eb91570b6a353c311846300023d9c7b2833f19a6386c1ab8013034629ba016c42d08621f92015c0030046104c83586388053008c3ce82ae804f01f47b640239fc2000a00ec953089e257a00cc87307bd0046a0984e72641003600d8002800b02943f44003800603ac006800500060044223819117ba0eec00a400d8022074c00a8df90019004601f801d008200ac0088023000600f40988064802300740118027002201a404285c70106000c00c8009055e031c4a88030804f0074013801100ee01b4047800300523a4402d4029802201a404285c700c63ffa013c0110095008e00e802b000a0104008804b010a171c99f8a59041a013a00ec10d0005006604980118432000a006c0030212057c072400380221e740278019000613ac03f8011016a13c404291950145000e0118019002202d40068003232a01043ce80528007)) (q (ReplayFast.packedGroup 4 0x12dc0028009045a176c00c84150e82413c30992690932006c0c8808b0df6166400e802384d603f40bd401d800612dc00280a70af20044005800703fe08140fc851b1e623da47b882150a3e2dea00dc003000a002425b8011003249a402287410bea45840538579002600348f6800b045a176c0038227043a09ac000803301fa36f400f820f016e3624080804910a500660018005001a002400387410006029c941800b047245845bf88bb28961cf200bc6c9000900460018005045a353c0018017000a00340cc87fd0036006405389790016001c00889690a7e1ffc48b8ec105b5005e00180050016029c113801912f2003400480130bea105436480111df63bac00b82111b79006e00c80050012004c8f68437086a4e3c08487e28033004c4af401796922d541f3890a8023245c0ba87f0801f004c0db845307ce3d2c5bb82151989001601e8003000e004c22e800f002a00447b68017003617642028019002e0044003801308ba3db400a800f02623bdc0028ec8802f005400b40058006001c009801b080a3dac2338004802b000c91e8014803700740d18074801f000c00787210026117400382af00363db200cc0d70031006e0018405000e3dac0098ef708ce2a4a007c01308ba001c0078f6d00230abc6ac8002800f000c6ac8006801f) (q (ReplayFast.packedGroup 3 0x4c00d80970c26105493480cd0002064437d800b040a3dac7b38f6508be009a005c003000a176c11680010322006c04b861324d2033437d8009082a008a000c003000a006c9348045001a004c008800b000e08740008c9f16d205dc505400d8006006400b800d000a00240038001002a31cc10284151ed60f9c62740018006001411685db04d6000414680f88003000c002822d0bb6099c13580210002005c008800d001600240538c73012e08240fd8415046a1864934804501fa0074007801e8033000c002822d0bb612dc00d80970c3200649348045019a0acc417826704120076100835c8037008400240198006) (ReplayFast.packedGroup 0 0x30502000c0028009247a000c0068017000a002411685db000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33581 : (runProg 6 (evenMask 217) (s33581,get4 s33581 0) p33581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h40 h63 h64 h69 h76 h80 h82 h84 h87 h90 h93 h94 h99 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s33581 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4929 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5289 u109 109),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2276,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2276,Z2276⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6923,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),Z5015,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5475,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u57 Z2509 57),(R Z5819 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3456,Z7247,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5113 u84 84) u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1751,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1751,Z1751⟩,⟨Z2700,Z6036,Z2700,Z2700⟩,⟨Z3677,(R (R Z7452 u28 28) u80 80),Z3677,Z3677⟩⟩,⟨⟨Z811,(R Z5210 u36 36),Z811,Z811⟩,⟨(R u7 Z1995 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u40 Z2888 40),Z6472,(R u40 Z2888 40),(R u40 Z2888 40)⟩,⟨Z3874,(R Z7757 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4960,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1212 87),(R (R Z5311 u63 63) u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2313,(R (R Z5752 u63 63) u127 127),Z2313,Z2313⟩,⟨(R u126 Z3301 126),(R Z6998 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z389 1),Z5036,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1556,(R (R Z5505 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2566,Z5843,Z2566,Z2566⟩,⟨Z3515,Z7288,Z3515,Z3515⟩⟩,⟨⟨Z609,(R (R Z5136 u36 36) u84 84),Z609,Z609⟩,⟨Z1859,(R Z5592 u36 36),Z1859,Z1859⟩,⟨Z2738,Z6136,Z2738,Z2738⟩,⟨Z3733,(R (R Z7590 u28 28) u99 99),Z3733,Z3733⟩⟩,⟨⟨Z917,(R Z5230 u93 93),Z917,Z917⟩,⟨(R u121 Z2112 121),(R Z5670 u36 36),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),(R Z6568 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4249 u63 63) u127 127),Z7794,(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4981,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1352,Z5434,Z1352,Z1352⟩,⟨(R u126 Z2388 126),Z5774,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3337,(R Z7073 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z436,(R (R Z5059 u84 84) u93 93),Z436,Z436⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5526 u36 36) u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2626,(R (R Z5865 u63 63) u127 127),Z2626,Z2626⟩,⟨Z3579,Z7342,Z3579,Z3579⟩⟩,⟨⟨Z657,(R Z5153 u84 84),Z657,Z657⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5611,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u62 Z2786 62),Z6248,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3782,Z7683,Z3782,Z3782⟩⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R (R Z5246 u63 63) u127 127),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R Z2183 u122 122),(R Z5693 u36 36),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2963 121),Z6708,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4998 u36 36),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1386,(R (R (R Z5453 u36 36) u63 63) u127 127),Z1386,Z1386⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z5796,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3386,Z7187,Z3386,Z3386⟩⟩,⟨⟨(R u90 Z483 90),(R Z5095 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1706 u99 99),(R Z5546 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2666,(R Z5972 u80 80),Z2666,Z2666⟩,⟨Z3632,(R Z7382 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z710 7),(R Z5178 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1959,Z5632,Z1959,Z1959⟩,⟨Z2825,(R Z6340 u80 80),Z2825,Z2825⟩,⟨Z3829,Z7728,Z3829,Z3829⟩⟩,⟨⟨(R Z1098 u18 18),Z5266,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2239 u99 99),Z5710,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z3060 121),Z6885,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4909 u36 36) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4933,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5295,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u76 Z2281 76),(R (R Z5737 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3190 62),(R Z6940 u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5020 u63 63) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1461,(R Z5482 u109 109),Z1461,Z1461⟩,⟨(R u121 Z2538 121),(R Z5828 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3471,(R Z7256 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z586 76),(R Z5118 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1755,(R Z5577 u93 93),Z1755,Z1755⟩,⟨Z2709,Z6055,Z2709,Z2709⟩,⟨Z3692,(R Z7467 u80 80),Z3692,Z3692⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5215,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u40 Z2044 40),(R Z5656 u36 36),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2905,(R Z6495 u28 28),Z2905,Z2905⟩,⟨Z3878,(R Z7766 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z35,(R Z4968 u93 93),Z35,Z35⟩,⟨Z1235,(R Z5420 u93 93),Z1235,Z1235⟩,⟨Z2348,Z5758,Z2348,Z2348⟩,⟨(R u126 Z3305 126),(R Z7019 u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5041 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1578 u23 23) u63 63),(R Z5510 u93 93),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R Z2585 u18 18),Z5850,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3524,(R Z7296 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z623,(R Z5141 u84 84),Z623,Z623⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R (R Z5597 u36 36) u63 63) u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2761,Z6184,Z2761,Z2761⟩,⟨Z3739,(R Z7595 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2125 121),(R Z5677 u36 36),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),Z6592,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4359,(R Z7819 u99 99),Z4359,Z4359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4985,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1361,Z5439,Z1361,Z1361⟩,⟨(R u126 Z2394 126),(R (R Z5778 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3353,(R Z7118 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z462 u12 12),(R Z5067 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R (R Z5531 u36 36) u63 63) u93 93) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2637,(R (R Z5870 u63 63) u127 127),Z2637,Z2637⟩,⟨Z3595,(R Z7353 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z667,(R Z5158 u84 84),Z667,Z667⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R Z5616 u63 63) u127 127),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u62 Z2792 62),Z6264,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3801,(R (R Z7690 u28 28) u99 99),Z3801,Z3801⟩⟩,⟨⟨(R Z1046 u23 23),(R Z5254 u36 36),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2188 u122 122),(R (R (R Z5697 u36 36) u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5002,Z247,Z247⟩,⟨Z1390,Z5458,Z1390,Z1390⟩,⟨(R u40 Z2463 40),(R (R Z5801 u63 63) u127 127),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3413,(R Z7199 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z493,(R Z5099 u84 84),Z493,Z493⟩,⟨Z1732,(R (R Z5551 u93 93) u109 109),Z1732,Z1732⟩,⟨Z2671,(R Z5992 u28 28),Z2671,Z2671⟩,⟨Z3641,(R (R Z7413 u28 28) u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1972 u104 104),(R (R Z5637 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2848 u23 23),(R Z6409 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3840,(R Z7735 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R Z1102 u18 18),Z5270,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2245,Z5714,Z2245,Z2245⟩,⟨(R (R Z3094 u28 28) u64 64),Z6890,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4952 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1197,Z5301,Z1197,Z1197⟩,⟨(R u76 Z2286 76),(R (R Z5742 u63 63) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6968,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5025,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u62 Z1504 62),Z5491,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2547 121),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3498,Z7264,Z3498,Z3498⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5123 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1761,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1761,Z1761⟩,⟨(R Z2717 u84 84),Z6080,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3710,(R Z7475 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z5221 u63 63) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5661 u36 36),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R Z2925 u104 104),(R Z6508 u99 99),(R Z2925 u104 104),(R Z2925 u104 104)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7778 u99 99),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4972 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5425 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2358 62),(R Z5764 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3318,Z7032,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),Z5047,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R Z5514 u93 93),Z1606,Z1606⟩,⟨(R u82 Z2602 82),Z5855,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3531,(R Z7303 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R Z5145 u84 84),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1871,Z5602,Z1871,Z1871⟩,⟨Z2770,Z6200,Z2770,Z2770⟩,⟨Z3757,(R Z7643 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u87 Z961 87),Z5238,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2147,(R (R Z5681 u36 36) u109 109),Z2147,Z2147⟩,⟨(R u121 Z2955 121),Z6620,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4417 u63 63) u93 93) u127 127),(R Z7829 u99 99),(R (R (R Z4417 u63 63) u93 93) u127 127),(R (R (R Z4417 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4989,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1367,(R Z5444 u36 36),Z1367,Z1367⟩,⟨Z2403,Z5783,Z2403,Z2403⟩,⟨Z3372,(R Z7136 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z472 90),(R Z5071 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1672 1),(R Z5536 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z5918,Z2652,Z2652⟩,⟨Z3611,(R Z7360 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z683,(R Z5162 u84 84),Z683,Z683⟩,⟨(R u40 Z1928 40),Z5622,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z2806 126),Z6288,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3811,(R Z7696 u28 28),Z3811,Z3811⟩⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z5258,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2196,(R Z5702 u36 36),Z2196,Z2196⟩,⟨(R u57 Z3022 57),(R Z6842 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z5006,Z270,Z270⟩,⟨(R u90 Z1421 90),Z5464,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2477 u64 64),Z5808,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3425,Z7236,Z3425,Z3425⟩⟩,⟨⟨Z519,(R (R (R Z5103 u36 36) u84 84) u93 93),Z519,Z519⟩,⟨Z1739,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1739,Z1739⟩,⟨Z2679,Z6008,Z2679,Z2679⟩,⟨Z3647,(R Z7440 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1976 u104 104),(R (R Z5642 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2852,(R Z6424 u99 99),Z2852,Z2852⟩,⟨Z3860,(R Z7740 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u82 Z1114 82),(R (R Z5276 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5719,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3119 u122 122),(R Z6894 u99 99),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4956,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1205 u23 23),(R (R Z5306 u63 63) u127 127),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2299,Z5747,Z2299,Z2299⟩,⟨(R u126 Z3201 126),Z6979,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5030 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1516 62),(R (R Z5498 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2556,Z5839,Z2556,Z2556⟩,⟨Z3505,(R Z7277 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5127 u36 36) u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1788 u36 36),(R Z5588 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2726,(R Z6112 u80 80),Z2726,Z2726⟩,⟨Z3725,Z7576,Z3725,Z3725⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5225 u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u57 Z2089 57),(R Z5665 u36 36),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2929 u104 104),Z6532,(R Z2929 u104 104),(R Z2929 u104 104)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),Z7783,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4977 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u62 Z2365 62),Z5769,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3326,(R Z7058 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5053 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5518 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2619,Z5860,Z2619,Z2619⟩,⟨Z3550,(R Z7333 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z653,(R (R Z5149 u84 84) u109 109),Z653,Z653⟩,⟨Z1894,Z5606,Z1894,Z1894⟩,⟨(R u62 Z2777 62),Z6224,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3775,Z7656,Z3775,Z3775⟩⟩,⟨⟨Z980,Z5242,Z980,Z980⟩,⟨Z2161,(R (R (R (R Z5686 u36 36) u63 63) u109 109) u127 127),Z2161,Z2161⟩,⟨(R u121 Z2959 121),(R Z6652 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4511 u36 36) u63 63) u127 127),Z7838,(R (R (R Z4511 u36 36) u63 63) u127 127),(R (R (R Z4511 u36 36) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4993 u36 36),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1379,(R Z5448 u36 36),Z1379,Z1379⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R Z5788 u63 63) u127 127),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3380,Z7179,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z479 76),(R Z5091 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1694 65),(R Z5542 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u99 99),Z5956,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3616,Z7368,Z3616,Z3616⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5173 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u40 Z1940 40),(R Z5626 u109 109),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u126 Z2813 126),(R Z6308 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3824,(R Z7715 u99 99),Z3824,Z3824⟩⟩,⟨⟨Z1080,Z5262,Z1080,Z1080⟩,⟨Z2222,(R (R (R Z5706 u36 36) u63 63) u127 127),Z2222,Z2222⟩,⟨(R u121 Z3047 121),(R Z6847 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5010,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1427,Z5468,Z1427,Z1427⟩,⟨(R (R Z2504 u80 80) u104 104),Z5814,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3443,(R Z7241 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z535,(R (R (R Z5107 u84 84) u93 93) u109 109),Z535,Z535⟩,⟨Z1744,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1744,Z1744⟩,⟨Z2694,Z6028,Z2694,Z2694⟩,⟨Z3665,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3665,Z3665⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5647,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6448,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z3864,(R (R Z7750 u28 28) u99 99),Z3864,Z3864⟩⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5282,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u76 Z2272 76),(R Z5725 u109 109),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3124,Z6899,Z3124,Z3124⟩,(R Z4925 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4930,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u76 Z2277 76),Z5732,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 Z3181 62),Z6928,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z304 7),Z5016,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1449,Z5478,Z1449,Z1449⟩,⟨(R u57 Z2512 57),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3458,(R Z7248 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1752,(R Z5573 u93 93),Z1752,Z1752⟩,⟨Z2703,Z6040,Z2703,Z2703⟩,⟨Z3689,(R Z7457 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),Z5211,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R Z5653 u36 36),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u40 Z2894 40),Z6484,(R u40 Z2894 40),(R u40 Z2894 40)⟩,⟨Z3875,(R Z7763 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4965 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1217 87),(R (R Z5312 u63 63) u127 127),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2316,Z5754,Z2316,Z2316⟩,⟨(R u126 Z3302 126),(R Z6999 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),Z5037,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1559,(R (R Z5507 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2572,Z5844,Z2572,Z2572⟩,⟨Z3517,Z7289,Z3517,Z3517⟩⟩,⟨⟨Z615,(R (R (R (R Z5137 u36 36) u63 63) u84 84) u127 127),Z615,Z615⟩,⟨Z1860,(R Z5594 u36 36),Z1860,Z1860⟩,⟨Z2740,Z6148,Z2740,Z2740⟩,⟨Z3735,(R Z7591 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z926,(R Z5231 u93 93),Z926,Z926⟩,⟨(R u121 Z2117 121),(R (R (R Z5671 u36 36) u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),(R Z6576 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7802 u99 99),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4982,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨(R u126 Z2390 126),Z5775,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3339,(R Z7078 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z440,(R Z5060 u84 84),Z440,Z440⟩,⟨(R Z1654 u94 94),(R (R Z5527 u36 36) u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2631,Z5866,Z2631,Z2631⟩,⟨Z3589,(R Z7343 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z658,(R Z5154 u84 84),Z658,Z658⟩,⟨(R (R Z1920 u69 69) u103 103),Z5612,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u62 Z2787 62),Z6252,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3783,Z7684,Z3783,Z3783⟩⟩,⟨⟨Z1023,(R Z5247 u36 36),Z1023,Z1023⟩,⟨(R Z2185 u122 122),(R Z5694 u36 36),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6713,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4639 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4999 u36 36),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1387,Z5454,Z1387,Z1387⟩,⟨Z2454,Z5797,Z2454,Z2454⟩,⟨Z3388,(R (R Z7192 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z484,(R Z5096 u84 84),Z484,Z484⟩,⟨Z1712,(R Z5547 u93 93),Z1712,Z1712⟩,⟨Z2667,Z5980,Z2667,Z2667⟩,⟨Z3633,Z7392,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z713 7),(R Z5179 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1960,Z5633,Z1960,Z1960⟩,⟨Z2826,(R Z6348 u80 80),Z2826,Z2826⟩,⟨Z3830,Z7729,Z3830,Z3830⟩⟩,⟨⟨(R Z1099 u18 18),(R (R Z5267 u63 63) u127 127),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R Z2241 u99 99),Z5711,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3071,(R Z6886 u80 80),Z3071,Z3071⟩,(R Z4910 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4934,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1182,(R (R Z5297 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u76 Z2283 76),Z5739,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3191 62),(R Z6942 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5021 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1469,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1469,Z1469⟩,⟨(R u121 Z2541 121),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3472,Z7261,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z587 76),(R Z5120 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1756,(R Z5578 u93 93),Z1756,Z1756⟩,⟨(R Z2714 u84 84),Z6056,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3694,(R (R Z7470 u80 80) u99 99),Z3694,Z3694⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5216,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z5657 u36 36),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z2909,(R Z6496 u28 28),Z2909,Z2909⟩,⟨Z3879,(R Z7767 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4969 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),(R Z5421 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2351 62),(R (R Z5760 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3306 126),(R Z7021 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z402 1),Z5043,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z5511 u93 93),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R Z2586 u18 18),(R (R Z5851 u63 63) u127 127),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3525,(R (R Z7297 u28 28) u80 80),Z3525,Z3525⟩⟩,⟨⟨Z625,(R Z5142 u84 84),Z625,Z625⟩,⟨(R (R Z1867 u99 99) u104 104),Z5598,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2764,Z6188,Z2764,Z2764⟩,⟨Z3741,(R Z7596 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R Z942 u23 23),(R Z5235 u36 36),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z2131 u109 109),(R Z5678 u36 36),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2947 57),Z6596,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4365 u63 63) u127 127),(R Z7821 u99 99),(R (R Z4365 u63 63) u127 127),(R (R Z4365 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1363 u28 28),Z5440,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2396 u109 109),Z5779,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3355,Z7119,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z467 76),(R Z5068 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1659,(R Z5532 u93 93),Z1659,Z1659⟩,⟨Z2643,(R (R Z5871 u63 63) u127 127),Z2643,Z2643⟩,⟨Z3596,(R Z7354 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z675,(R Z5159 u84 84),Z675,Z675⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨Z2795,(R Z6268 u99 99),Z2795,Z2795⟩,⟨Z3803,(R Z7693 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R Z1049 u23 23),(R Z5255 u36 36),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2189,(R Z5699 u36 36),Z2189,Z2189⟩,⟨Z3018,(R Z6808 u28 28),Z3018,Z3018⟩,Z4681⟩⟩,⟨⟨⟨Z267,Z5003,Z267,Z267⟩,⟨Z1391,Z5459,Z1391,Z1391⟩,⟨Z2467,Z5804,Z2467,Z2467⟩,⟨Z3415,(R Z7200 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R Z514 u12 12),(R Z5100 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1734 u36 36),(R Z5552 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2673,Z5996,Z2673,Z2673⟩,⟨Z3642,(R (R Z7434 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R Z5183 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1973 u104 104),Z5638,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2849 u23 23) u63 63),(R Z6411 u28 28),(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩,⟨Z3854,(R Z7737 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u82 Z1103 82),Z5271,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2248,(R (R Z5716 u63 63) u127 127),Z2248,Z2248⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6891 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4916 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4953,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1199,(R (R Z5302 u63 63) u127 127),Z1199,Z1199⟩,⟨(R u76 Z2287 76),Z5743,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3195 126),Z6969,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),Z5026,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1509 62),(R (R Z5493 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2548 121),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3500,Z7271,Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5124 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1762,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1762,Z1762⟩,⟨(R Z2718 u84 84),Z6092,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3713,(R Z7484 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u82 Z897 82),(R Z5222 u93 93),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u40 (R Z2056 u36 36) 40),(R (R (R Z5662 u36 36) u63 63) u127 127),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨Z2926,Z6512,Z2926,Z2926⟩,⟨(R Z4151 u84 84),(R Z7779 u99 99),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4973 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1276 121),(R Z5426 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2360 62),(R Z5765 u109 109),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3319,Z7033,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),Z5048,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1609,(R Z5515 u93 93),Z1609,Z1609⟩,⟨(R u82 Z2605 82),(R (R Z5856 u63 63) u127 127),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3534,(R Z7304 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5146 u84 84),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1879,Z5603,Z1879,Z1879⟩,⟨Z2771,(R Z6208 u99 99),Z2771,Z2771⟩,⟨Z3760,(R (R Z7645 u28 28) u99 99),Z3760,Z3760⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5239 u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2151,(R (R Z5683 u36 36) u109 109),Z2151,Z2151⟩,⟨(R u121 Z2956 121),Z6628,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7831 u99 99),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4990 u63 63) u127 127),Z141,Z141⟩,⟨Z1369,(R Z5445 u36 36),Z1369,Z1369⟩,⟨Z2406,(R (R Z5785 u63 63) u127 127),Z2406,Z2406⟩,⟨Z3373,Z7141,Z3373,Z3373⟩⟩,⟨⟨Z473,(R (R (R Z5072 u63 63) u84 84) u127 127),Z473,Z473⟩,⟨(R u1 Z1674 1),(R Z5537 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2657,(R Z5926 u99 99),Z2657,Z2657⟩,⟨Z3613,(R Z7361 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z687,(R (R (R Z5164 u63 63) u84 84) u127 127),Z687,Z687⟩,⟨Z1931,Z5623,Z1931,Z1931⟩,⟨(R u126 Z2807 126),Z6292,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3818,Z7697,Z3818,Z3818⟩⟩,⟨⟨Z1076,Z5259,Z1076,Z1076⟩,⟨Z2198,(R Z5703 u36 36),Z2198,Z2198⟩,⟨(R u57 Z3032 57),(R Z6844 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,Z5007,Z291,Z291⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5465 u109 109),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2486,(R (R Z5810 u63 63) u127 127),Z2486,Z2486⟩,⟨Z3427,(R Z7238 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5104 u84 84) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1740,(R (R Z5559 u93 93) u109 109),Z1740,Z1740⟩,⟨Z2681,Z6016,Z2681,Z2681⟩,⟨Z3649,(R Z7441 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z761,(R Z5187 u84 84),Z761,Z761⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5643,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u87 Z2855 87),Z6428,(R u87 Z2855 87),(R u87 Z2855 87)⟩,⟨Z3861,(R Z7742 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u82 Z1121 82),Z5278,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z2268 u12 12) u36 36),Z5721,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z3120 u122 122),Z6895,(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4957,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1206 u23 23),Z5307,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2304,(R (R Z5749 u63 63) u127 127),Z2304,Z2304⟩,⟨(R u126 Z3202 126),(R Z6992 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5032 u109 109),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u62 Z1520 62),Z5500,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2560,Z5840,Z2560,Z2560⟩,⟨Z3506,Z7279,Z3506,Z3506⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5132 u36 36) u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1790 u36 36),(R Z5589 u36 36),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2729,Z6120,Z2729,Z2729⟩,⟨Z3727,(R Z7578 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R u82 Z909 82),(R (R Z5227 u93 93) u109 109),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u57 Z2093 57),(R Z5666 u36 36),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2930 u104 104),(R Z6536 u28 28),(R Z2930 u104 104),(R Z2930 u104 104)⟩,⟨Z4193,Z7791,Z4193,Z4193⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5431 u36 36),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u62 Z2367 62),Z5770,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3328,Z7059,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5055 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5519 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2620,(R (R Z5861 u63 63) u127 127),Z2620,Z2620⟩,⟨Z3572,(R Z7336 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z654,(R Z5150 u84 84),Z654,Z654⟩,⟨Z1897,(R (R Z5607 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u62 Z2780 62),Z6232,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,(R Z7669 u99 99),Z3776,Z3776⟩⟩,⟨⟨Z989,Z5243,Z989,Z989⟩,⟨Z2162,(R Z5689 u36 36),Z2162,Z2162⟩,⟨(R u121 Z2960 121),Z6660,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4551 u63 63) u127 127),Z7839,(R (R Z4551 u63 63) u127 127),(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4994 u36 36) u109 109),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1381,(R Z5450 u36 36),Z1381,Z1381⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5790 u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3382,Z7184,Z3382,Z3382⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5092 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u65 Z1695 65),(R (R Z5543 u93 93) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u99 99),Z5960,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3617,(R Z7379 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R Z703 u94 94),(R Z5174 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1949,(R Z5627 u109 109),Z1949,Z1949⟩,⟨(R u126 Z2815 126),(R Z6316 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3825,(R Z7716 u99 99),Z3825,Z3825⟩⟩,⟨⟨Z1084,Z5263,Z1084,Z1084⟩,⟨Z2228,(R (R (R Z5707 u36 36) u63 63) u127 127),Z2228,Z2228⟩,⟨(R u121 Z3048 121),Z6854,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5011 u63 63) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u76 Z1430 76),Z5470,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z5815 u63 63) u127 127),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3445,Z7244,Z3445,Z3445⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5109 u84 84) u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1746,(R Z5566 u93 93),Z1746,Z1746⟩,⟨Z2695,Z6029,Z2695,Z2695⟩,⟨Z3671,(R (R Z7449 u28 28) u80 80),Z3671,Z3671⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1990 7),(R (R Z5649 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z6452,Z2878,Z2878⟩,⟨Z3866,(R (R Z7752 u28 28) u99 99),Z3866,Z3866⟩⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5284 u63 63) u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2273,(R Z5726 u109 109),Z2273,Z2273⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6900,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5292,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u76 Z2278 76),Z5734,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3182 62),(R (R Z6936 u28 28) u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z306 7),Z5017,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1450,(R (R Z5480 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u57 Z2518 57),(R Z5824 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,(R (R Z7250 u28 28) u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z581 76),(R Z5116 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1753,(R Z5574 u93 93),Z1753,Z1753⟩,⟨Z2704,(R Z6044 u80 80),Z2704,Z2704⟩,⟨Z3690,(R Z7458 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z825 1),Z5212,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1997 7),(R Z5654 u36 36),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u40 Z2897 40),Z6492,(R u40 Z2897 40),(R u40 Z2897 40)⟩,⟨Z3876,(R Z7764 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4966 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1223,(R Z5418 u93 93),Z1223,Z1223⟩,⟨Z2318,Z5755,Z2318,Z2318⟩,⟨(R u126 Z3303 126),Z7003,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z395 1),Z5038,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1574 u23 23),(R (R Z5508 u63 63) u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2581,(R (R Z5846 u63 63) u127 127),Z2581,Z2581⟩,⟨Z3519,Z7291,Z3519,Z3519⟩⟩,⟨⟨Z620,(R Z5138 u84 84),Z620,Z620⟩,⟨Z1864,(R Z5595 u36 36),Z1864,Z1864⟩,⟨Z2741,Z6172,Z2741,Z2741⟩,⟨Z3737,(R Z7593 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z932,(R Z5232 u93 93),Z932,Z932⟩,⟨(R u121 Z2119 121),(R Z5673 u36 36),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2942 57),Z6580,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4321 u36 36),Z7813,(R Z4321 u36 36),(R Z4321 u36 36)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4983 u109 109),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1358,Z5437,Z1358,Z1358⟩,⟨(R u126 Z2391 126),Z5776,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z458,(R Z5062 u84 84),Z458,Z458⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5529 u36 36) u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2632,(R (R Z5867 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3591,(R Z7346 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z663,(R Z5155 u84 84),Z663,Z663⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z5613,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u62 Z2789 62),(R Z6256 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3784,(R Z7688 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z1032,(R Z5252 u36 36),Z1032,Z1032⟩,⟨(R Z2186 u122 122),(R Z5695 u36 36),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6744,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4645 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5000 u36 36),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1388,(R Z5456 u109 109),Z1388,Z1388⟩,⟨(R u40 Z2459 40),Z5798,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3390,(R Z7193 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u90 Z485 90),(R Z5097 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1720,(R Z5548 u93 93),Z1720,Z1720⟩,⟨Z2668,Z5984,Z2668,Z2668⟩,⟨Z3635,Z7393,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z714 7),(R Z5180 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1969,Z5634,Z1969,Z1969⟩,⟨Z2828,Z6404,Z2828,Z2828⟩,⟨Z3833,(R Z7733 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z1100,Z5268,Z1100,Z1100⟩,⟨Z2242,Z5712,Z2242,Z2242⟩,⟨(R Z3092 u64 64),Z6888,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4935,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1193,Z5299,Z1193,Z1193⟩,⟨(R u76 Z2284 76),Z5740,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3192 62),(R Z6945 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z336 7),Z5022,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1470,Z5488,Z1470,Z1470⟩,⟨(R u121 Z2542 121),(R Z5832 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3473,Z7262,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z588 76),(R Z5121 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1758,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1758,Z1758⟩,⟨(R Z2715 u84 84),Z6057,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3696,(R (R Z7472 u80 80) u99 99),Z3696,Z3696⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5218,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5659 u36 36),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z2911,Z6497,Z2911,Z2911⟩,⟨Z3881,(R Z7768 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4970 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5423 u93 93) u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2354 62),(R Z5761 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3315 u127 127),Z7023,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z5044,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u87 Z1584 87),(R Z5512 u93 93),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u82 Z2590 82),(R (R Z5852 u63 63) u127 127),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3528,(R Z7298 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5143 u84 84),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5599,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2766,Z6192,Z2766,Z2766⟩,⟨Z3754,Z7628,Z3754,Z3754⟩⟩,⟨⟨(R Z943 u23 23),Z5236,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2136,(R (R (R Z5679 u36 36) u63 63) u127 127),Z2136,Z2136⟩,⟨(R u57 Z2948 57),Z6600,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4367 u63 63) u127 127),(R Z7822 u99 99),(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4987,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5442 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z5780,Z2401,Z2401⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5069 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u1 Z1663 1),(R (R Z5534 u93 93) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R (R Z5872 u63 63) u127 127),Z2646,Z2646⟩,⟨Z3606,(R Z7356 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z676,(R Z5160 u84 84),Z676,Z676⟩,⟨(R u40 Z1925 40),Z5619,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z2800 126),Z6272,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3805,(R Z7694 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u87 Z1053 87),(R Z5256 u36 36),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2193,(R Z5700 u36 36),Z2193,Z2193⟩,⟨(R u57 Z3020 57),(R Z6829 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4683⟩⟩,⟨⟨⟨Z268,(R Z5004 u109 109),Z268,Z268⟩,⟨Z1392,Z5461,Z1392,Z1392⟩,⟨(R u40 Z2469 40),Z5805,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3417,(R Z7217 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1735 u36 36),(R Z5553 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2675,Z6000,Z2675,Z2675⟩,⟨Z3644,(R Z7436 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),(R Z5184 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1974 u104 104),Z5639,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2850 u23 23) u63 63),(R Z6412 u28 28),(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,⟨Z3858,(R Z7738 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z1105,Z5273,Z1105,Z1105⟩,⟨Z2254,(R Z5717 u109 109),Z2254,Z2254⟩,⟨Z3114,Z6892,Z3114,Z3114⟩,(R Z4917 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4954 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1200,Z5303,Z1200,Z1200⟩,⟨(R u76 Z2288 76),Z5744,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3197 126),(R Z6972 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5028 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1510 62),Z5495,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2550 121),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3501,(R Z7274 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5125 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1763,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1763,Z1763⟩,⟨Z2719,Z6104,Z2719,Z2719⟩,⟨Z3716,(R Z7485 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z5223 u36 36) u93 93),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z2083,(R Z5663 u36 36),Z2083,Z2083⟩,⟨(R Z2927 u104 104),Z6524,(R Z2927 u104 104),(R Z2927 u104 104)⟩,⟨(R Z4155 u84 84),(R Z7780 u99 99),(R Z4155 u84 84),(R Z4155 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4975 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),(R Z5427 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2362 62),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3322,Z7035,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5050 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1614,(R Z5516 u93 93),Z1614,Z1614⟩,⟨(R Z2607 u122 122),Z5857,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3545,(R Z7306 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1885,Z5604,Z1885,Z1885⟩,⟨Z2772,Z6212,Z2772,Z2772⟩,⟨Z3762,(R Z7649 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z976,Z5240,Z976,Z976⟩,⟨Z2157,(R (R Z5684 u36 36) u109 109),Z2157,Z2157⟩,⟨(R u121 Z2957 121),(R Z6632 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4467 u63 63) u127 127),(R Z7832 u99 99),(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4991 u36 36),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1373,(R (R Z5446 u36 36) u109 109),Z1373,Z1373⟩,⟨Z2408,Z5786,Z2408,Z2408⟩,⟨Z3375,Z7143,Z3375,Z3375⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z5088 u84 84) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1675 1),(R Z5538 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2660 u99 99),Z5930,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3614,Z7366,Z3614,Z3614⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u40 Z1935 40),(R (R Z5624 u63 63) u127 127),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u126 Z2809 126),(R Z6300 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3821,Z7701,Z3821,Z3821⟩⟩,⟨⟨Z1078,(R Z5260 u109 109),Z1078,Z1078⟩,⟨Z2207,(R (R (R Z5704 u36 36) u63 63) u127 127),Z2207,Z2207⟩,⟨(R u57 Z3033 57),(R Z6845 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,Z5008,Z292,Z292⟩,⟨(R u90 Z1424 90),Z5466,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2501 u104 104),Z5811,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3428,Z7239,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5105 u84 84) u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1741,(R (R Z5561 u93 93) u109 109),Z1741,Z1741⟩,⟨Z2684,Z6020,Z2684,Z2684⟩,⟨Z3651,(R Z7443 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z774,(R (R (R Z5189 u63 63) u84 84) u127 127),Z774,Z774⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5644,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u87 Z2858 87),Z6440,(R u87 Z2858 87),(R u87 Z2858 87)⟩,⟨Z3862,(R Z7745 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z1126 u94 94),Z5279,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2269,Z5722,Z2269,Z2269⟩,⟨(R Z3121 u122 122),Z6897,(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4958 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1207 u23 23),(R (R Z5309 u63 63) u127 127),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2308,Z5750,Z2308,Z2308⟩,⟨(R u126 Z3207 126),(R Z6993 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5033 u109 109),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1553,(R (R Z5502 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2561,Z5841,Z2561,Z2561⟩,⟨Z3509,Z7281,Z3509,Z3509⟩⟩,⟨⟨Z599,(R (R Z5133 u36 36) u84 84),Z599,Z599⟩,⟨Z1791,(R (R Z5590 u36 36) u109 109),Z1791,Z1791⟩,⟨Z2732,Z6124,Z2732,Z2732⟩,⟨Z3729,(R Z7588 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5228 u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u57 Z2095 57),(R Z5668 u36 36),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2938 57),(R Z6548 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4195,Z7792,Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4979 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5432,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2368 62),Z5771,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3333,Z7064,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5056 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1637,Z1637⟩,⟨Z2623,(R (R Z5862 u63 63) u127 127),Z2623,Z2623⟩,⟨Z3574,Z7340,Z3574,Z3574⟩⟩,⟨⟨Z655,(R Z5151 u84 84),Z655,Z655⟩,⟨Z1903,Z5608,Z1903,Z1903⟩,⟨(R u62 Z2781 62),(R Z6236 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3778,(R Z7671 u99 99),Z3778,Z3778⟩⟩,⟨⟨(R (R Z992 u18 18) u28 28),Z5244,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z2164,(R Z5691 u36 36),Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z6664,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4587 u63 63) u127 127),Z7850,(R (R Z4587 u63 63) u127 127),(R (R Z4587 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4995 u36 36),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1384,(R Z5451 u36 36),Z1384,Z1384⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z5792 u109 109),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3384,Z7185,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z481 76),(R Z5093 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1703 65),(R Z5544 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u99 99),Z5964,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3619,(R Z7380 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5175 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1956,(R Z5628 u109 109),Z1956,Z1956⟩,⟨(R u126 Z2816 126),(R Z6328 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3827,(R Z7717 u99 99),Z3827,Z3827⟩⟩,⟨⟨Z1092,Z5264,Z1092,Z1092⟩,⟨Z2234,Z5708,Z2234,Z2234⟩,⟨(R u121 Z3058 121),Z6879,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5013 u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5472 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R Z2506 u80 80) u104 104),(R (R Z5816 u63 63) u127 127),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3451,Z7245,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5111 u84 84) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1749,(R Z5568 u93 93),Z1749,Z1749⟩,⟨Z2697,Z6031,Z2697,Z2697⟩,⟨Z3672,(R (R Z7450 u28 28) u80 80),Z3672,Z3672⟩⟩,⟨⟨(R Z783 u12 12),(R Z5208 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1992 7),Z5650,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u40 Z2884 40),Z6460,(R u40 Z2884 40),(R u40 Z2884 40)⟩,⟨Z3868,(R (R Z7753 u28 28) u99 99),Z3868,Z3868⟩⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5285 u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2274,(R Z5728 u109 109),Z2274,Z2274⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6920,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4932,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5294,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2279,Z5735,Z2279,Z2279⟩,⟨(R u62 Z3183 62),(R Z6937 u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z315 7),Z5018,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1459,(R Z5481 u109 109),Z1459,Z1459⟩,⟨(R u121 Z2535 121),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,(R Z7255 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z582 76),(R Z5117 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1754,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1754,Z1754⟩,⟨Z2706,Z6052,Z2706,Z2706⟩,⟨Z3691,(R Z7459 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z827 1),(R Z5214 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z2032 40),(R (R Z5655 u36 36) u109 109),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z2900 u64 64),(R Z6493 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨Z3877,(R Z7765 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4967 u36 36) u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5419 u36 36) u93 93),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2320,Z5757,Z2320,Z2320⟩,⟨(R u126 Z3304 126),Z7007,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z396 1),Z5039,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R Z5509 u36 36) u93 93),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R Z2582 u18 18),Z5847,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3521,Z7292,Z3521,Z3521⟩⟩,⟨⟨Z621,(R Z5139 u84 84),Z621,Z621⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5596 u36 36),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2744,(R Z6176 u80 80),Z2744,Z2744⟩,⟨Z3738,(R Z7594 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R Z938 u23 23),(R Z5233 u93 93),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u121 Z2123 121),(R Z5676 u36 36),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2943 57),Z6588,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4327,Z7814,Z4327,Z4327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4984,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1359,Z5438,Z1359,Z1359⟩,⟨(R u126 Z2393 126),Z5777,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3352,Z7116,Z3352,Z3352⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5063 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5530 u36 36) u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2635,(R (R Z5868 u63 63) u127 127),Z2635,Z2635⟩,⟨Z3593,Z7349,Z3593,Z3593⟩⟩,⟨⟨Z664,(R (R (R Z5156 u63 63) u84 84) u127 127),Z664,Z664⟩,⟨(R (R Z1922 u69 69) u109 109),Z5614,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u62 Z2790 62),Z6260,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3789,(R Z7689 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5253 u36 36),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2187 u122 122),(R Z5696 u36 36),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6760,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5001 u36 36) u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1389,Z5457,Z1389,Z1389⟩,⟨Z2461,Z5799,Z2461,Z2461⟩,⟨Z3412,(R Z7198 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z486 90),(R Z5098 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1729,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1729,Z1729⟩,⟨Z2670,Z5988,Z2670,Z2670⟩,⟨Z3637,Z7394,Z3637,Z3637⟩⟩,⟨⟨(R u7 Z716 7),(R Z5181 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1971 u104 104),Z5635,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2847 u23 23) u63 63),Z6408,(R (R Z2847 u23 23) u63 63),(R (R Z2847 u23 23) u63 63)⟩,⟨Z3835,(R (R Z7734 u28 28) u99 99),Z3835,Z3835⟩⟩,⟨⟨(R Z1101 u18 18),(R Z5269 u109 109),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2243,Z5713,Z2243,Z2243⟩,⟨(R (R Z3093 u28 28) u64 64),Z6889,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4913 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4936 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1195,Z5300,Z1195,Z1195⟩,⟨Z2285,Z5741,Z2285,Z2285⟩,⟨(R u62 Z3193 62),(R Z6961 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z337 7),Z5023,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1472,Z5489,Z1472,Z1472⟩,⟨(R u121 Z2544 121),(R Z5833 u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3475,Z7263,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z592 76),(R Z5122 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1760,(R Z5581 u93 93),Z1760,Z1760⟩,⟨(R Z2716 u84 84),Z6059,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3708,(R (R Z7473 u80 80) u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5219,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u40 Z2054 40),(R Z5660 u36 36),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2917,Z6500,Z2917,Z2917⟩,⟨(R (R Z4119 u63 63) u127 127),Z7775,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4971 u93 93) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5424 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2356 62),(R Z5763 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3317,Z7024,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5046 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5513 u93 93) u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u82 Z2599 82),Z5854,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3530,(R (R Z7300 u80 80) u99 99),Z3530,Z3530⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5144 u84 84),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1870 u104 104),Z5601,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2767,(R Z6196 u28 28),Z2767,Z2767⟩,⟨Z3756,(R Z7633 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z958,Z5237,Z958,Z958⟩,⟨Z2141,(R (R Z5680 u36 36) u109 109),Z2141,Z2141⟩,⟨(R u121 Z2954 121),(R Z6604 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4411 u93 93),(R Z7828 u99 99),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4988,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5443 u36 36),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,(R (R Z5782 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3359,(R Z7128 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z470 76),(R Z5070 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1666 1),(R Z5535 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2648,Z5890,Z2648,Z2648⟩,⟨Z3610,(R Z7358 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z677,(R Z5161 u84 84),Z677,Z677⟩,⟨(R u40 Z1926 40),Z5621,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u126 Z2803 126),Z6284,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3808,(R Z7695 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z1056,(R (R (R Z5257 u36 36) u63 63) u127 127),Z1056,Z1056⟩,⟨Z2194,(R (R (R Z5701 u36 36) u63 63) u127 127),Z2194,Z2194⟩,⟨(R u57 Z3021 57),(R (R Z6841 u28 28) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4689 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,Z5005,Z269,Z269⟩,⟨Z1393,(R (R Z5463 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u40 Z2472 40),(R (R Z5806 u63 63) u127 127),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3422,Z7229,Z3422,Z3422⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5102 u84 84) u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1736 u36 36),(R Z5556 u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2677,(R Z6004 u99 99),Z2677,Z2677⟩,⟨Z3645,(R (R Z7437 u80 80) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R Z5185 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1975,Z5640,Z1975,Z1975⟩,⟨(R (R Z2851 u23 23) u63 63),Z6416,(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,⟨Z3859,(R Z7739 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u82 Z1108 82),Z5274,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5718,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3118 u122 122),Z6893,(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4918 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4955,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1203 u23 23),Z5304,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2289,(R (R Z5746 u63 63) u127 127),Z2289,Z2289⟩,⟨(R u126 Z3198 126),Z6976,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5029 u109 109),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u62 Z1515 62),Z5496,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2551 121),Z5838,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3503,(R Z7276 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1787 u36 36),(R Z5587 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2723,Z6108,Z2723,Z2723⟩,⟨Z3722,(R Z7568 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5224 u93 93),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u57 Z2086 57),(R (R Z5664 u36 36) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2928 u104 104),Z6527,(R Z2928 u104 104),(R Z2928 u104 104)⟩,⟨(R Z4167 u84 84),(R Z7781 u99 99),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4976 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5428 u93 93),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u62 Z2364 62),Z5768,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3324,Z7049,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z424 65),Z5051,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5517 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2613,(R (R Z5859 u63 63) u127 127),Z2613,Z2613⟩,⟨Z3546,(R Z7322 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z652,(R Z5148 u84 84),Z652,Z652⟩,⟨Z1888,Z5605,Z1888,Z1888⟩,⟨(R u62 Z2774 62),Z6220,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3763,(R Z7650 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z977,Z5241,Z977,Z977⟩,⟨Z2159,(R (R Z5685 u36 36) u109 109),Z2159,Z2159⟩,⟨(R u121 Z2958 121),(R Z6644 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4471 u36 36),Z7837,(R Z4471 u36 36),(R Z4471 u36 36)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4992 u36 36),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1375,(R Z5447 u36 36),Z1375,Z1375⟩,⟨(R Z2426 u63 63),(R (R Z5787 u63 63) u127 127),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3376,(R Z7173 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5090 u36 36) u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u65 Z1692 65),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z5942,Z2661,Z2661⟩,⟨Z3615,Z7367,Z3615,Z3615⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5172 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u40 Z1937 40),(R Z5625 u109 109),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z2812 126),(R Z6304 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3823,(R Z7714 u99 99),Z3823,Z3823⟩⟩,⟨⟨Z1079,Z5261,Z1079,Z1079⟩,⟨Z2212,(R Z5705 u36 36),Z2212,Z2212⟩,⟨(R u121 Z3046 121),(R Z6846 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z5009,Z293,Z293⟩,⟨(R u76 Z1426 76),Z5467,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2502 u80 80) u104 104),(R (R Z5813 u63 63) u127 127),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3430,Z7240,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5106 u84 84) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1743,(R (R Z5563 u93 93) u109 109),Z1743,Z1743⟩,⟨Z2693,Z6024,Z2693,Z2693⟩,⟨Z3663,(R (R Z7444 u28 28) u80 80),Z3663,Z3663⟩⟩,⟨⟨Z778,(R Z5190 u84 84),Z778,Z778⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5646 u63 63) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u87 Z2864 87),Z6443,(R u87 Z2864 87),(R u87 Z2864 87)⟩,⟨Z3863,(R Z7746 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5281,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2270,(R (R Z5724 u63 63) u127 127),Z2270,Z2270⟩,⟨(R Z3123 u122 122),Z6898,(R Z3123 u122 122),(R Z3123 u122 122)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4959,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1210 87),Z5310,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2310,(R (R Z5751 u63 63) u127 127),Z2310,Z2310⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6995 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z387,(R (R (R Z5035 u63 63) u109 109) u127 127),Z387,Z387⟩,⟨Z1554,Z5503,Z1554,Z1554⟩,⟨Z2563,(R (R Z5842 u63 63) u127 127),Z2563,Z2563⟩,⟨Z3512,Z7287,Z3512,Z3512⟩⟩,⟨⟨Z605,(R (R Z5135 u36 36) u84 84),Z605,Z605⟩,⟨Z1858,(R Z5591 u36 36),Z1858,Z1858⟩,⟨Z2735,Z6128,Z2735,Z2735⟩,⟨Z3732,(R Z7589 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5229 u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u57 Z2099 57),(R Z5669 u36 36),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),(R Z6564 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4243,Z7793,Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4980,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,Z5433,Z1341,Z1341⟩,⟨(R u126 Z2386 126),(R (R Z5773 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3335,(R (R Z7072 u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),(R Z5058 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1641,(R (R Z5521 u36 36) u93 93),Z1641,Z1641⟩,⟨Z2625,Z5863,Z2625,Z2625⟩,⟨Z3575,Z7341,Z3575,Z3575⟩⟩,⟨⟨Z656,(R Z5152 u84 84),Z656,Z656⟩,⟨(R (R Z1918 u103 103) u109 109),Z5610,(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨(R u62 Z2783 62),Z6244,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3780,Z7674,Z3780,Z3780⟩⟩,⟨⟨(R (R Z994 u18 18) u28 28),Z5245,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z2177,(R (R (R Z5692 u36 36) u63 63) u127 127),Z2177,Z2177⟩,⟨(R u121 Z2962 121),Z6672,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4603,Z7851,Z4603,Z4603⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4996 u36 36),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1385,(R Z5452 u36 36),Z1385,Z1385⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3385,Z7186,Z3385,Z3385⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5094 u84 84) u109 109),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u65 Z1704 65),(R Z5545 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),Z5968,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3620,(R Z7381 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1957,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1957,Z1957⟩,⟨(R u126 Z2818 126),(R Z6336 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3828,Z7727,Z3828,Z3828⟩⟩,⟨⟨(R Z1097 u18 18),Z5265,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R Z2236 u99 99),(R Z5709 u109 109),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z3059 121),Z6884,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5014,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u90 Z1433 90),Z5474,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2507,(R Z5817 u109 109),Z2507,Z2507⟩,⟨Z3452,Z7246,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5112 u84 84) u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1750,(R Z5569 u93 93),Z1750,Z1750⟩,⟨Z2698,Z6032,Z2698,Z2698⟩,⟨Z3675,(R (R Z7451 u28 28) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R Z784 u12 12),Z5209,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u7 Z1993 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2885,(R Z6468 u99 99),Z2885,Z2885⟩,⟨Z3873,(R Z7756 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5288 u109 109),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u76 Z2275 76),(R Z5729 u109 109),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4928⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33581 ok33581)
